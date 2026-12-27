import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s31822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144014369970962486) (lf 90117) (lf 90117)) (node (lf 56627600613411) (lf 1144019866925072448) (lf 56627600613411) (lf 56627600613411)) (node (lf 1053962173196812426) (lf 891813890684928012) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2089087) (lf 8191246189211708604484) (lf 2089087) (lf 2089087))) (node (node (lf 79174032212100) (lf 8053391384) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 9371999954911015813216) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 972886381095862292) (lf 121510599237781) (lf 121510599237781)) (lf 3211559)) (node (node (lf 14027071633) (lf 1144019866924613672) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 8191020976244990836744) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862815) (lf 7231871362397781671968) (lf 140202833862815) (lf 140202833862815)) (lf 3391829)) (node (node (lf 156132798840852) (lf 1008900882584829996) (lf 156132798840852) (lf 156132798840852)) (node (lf 106115691421881) (lf 1071975467697684488) (lf 106115691421881) (lf 106115691421881)) (node (lf 893035) (lf 8191237165519779430438) (lf 893035) (lf 893035)) (lf 3506559))) (node (node (node (lf 1204359) (lf 128649974579211) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1053965465221333064) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 5903633724897170210836) (lf 6376005711) (lf 6376005711)) (lf 3195139)) (node (node (lf 368653) (lf 1053947873035026456) (lf 368653) (lf 368653)) (node (lf 16040452263) (lf 101164466003980) (lf 16040452263) (lf 16040452263)) (node (lf 15034163412) (lf 7674566193072293806102) (lf 15034163412) (lf 15034163412)) (lf 3178801)) (node (node (lf 14161207443) (lf 119854821228584) (lf 14161207443) (lf 14161207443)) (node (lf 12819341483) (lf 6125039683181291503624) (lf 12819341483) (lf 12819341483)) (node (lf 123710025212121) (lf 7305766425083811184672) (lf 123710025212121) (lf 123710025212121)) (lf 3318163)) (node (node (lf 10805829783) (lf 100063611781174) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 8781316788803793485836) (lf 5033746499) (lf 5033746499)) (node (lf 140203773485231) (lf 882806693846089776) (lf 140203773485231) (lf 140203773485231)) (lf 9060286488))) (node (node (node (lf 4630618117) (lf 9060679766) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8634085149367948017748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 828750302298767380) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 1302673) (lf 8053768216) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 122058139721822) (lf 12953460881) (lf 12953460881)) (node (lf 121510733373595) (lf 891813891356016662) (lf 121510733373595) (lf 121510733373595)) (lf 3277119)) (node (node (lf 47830433718291) (lf 864785691287486508) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738356211759) (lf 7231871349203642138632) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 7674638258362913259556) (lf 7181492323) (lf 7181492323)) (lf 3211631)) (node (node (lf 87046201075363972919787536) (lf 1008906380142968886) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295802051) (lf 7305604284502109274124) (lf 14295802051) (lf 14295802051)) (node (lf 13651140118577370775602) (lf 999917876343980080) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 116557292929064))) (node (node (node (lf 319495) (lf 128649974824971) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8053899350) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 7231916391796985692180) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 3288473613) (lf 94562832187432) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 7674476113383164837896) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 6125039693076896153626) (lf 53332690034767) (lf 53332690034767)) (lf 3424585)) (node (node (lf 13745439023113) (lf 8634031084182186917932) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117023) (lf 118759604944904) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400238163494748198) (lf 828755801064947750) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506553)) (node (node (lf 11476967587) (lf 9371900858127027437632) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 972867688861040652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798679) (lf 1071965575314260038) (lf 7986798679) (lf 7986798679)) (lf 94567329103916)))) (node (node (node (node (lf 155659) (lf 105559961894923) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1144030862041055304) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730061) (lf 999900281742016524) (lf 5033730061) (lf 5033730061)) (node (lf 14093884496544902398014) (lf 1071975471724216388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9664798854) (lf 94562832187416) (lf 9664798854) (lf 9664798854)) (node (lf 7449468971) (lf 139646433427558) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217428) (lf 972891878654083092) (lf 990910679573217428) (lf 990910679573217428)) (lf 3326247)) (node (node (lf 1543675923) (lf 8053653544) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 6124994647185017716744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 8191102054232423186464) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539285)) (node (node (lf 1302559) (lf 1144008871808647212) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 6051198665889813790732) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438324327) (lf 7674755353052736733222) (lf 69826438324327) (lf 69826438324327)) (lf 100064618266635))) (node (node (node (lf 1335435) (lf 139647037456456) (lf 1335435) (lf 1335435)) (node (lf 1333091880732491784) (lf 8053899336) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 7674521155976508391444) (lf 7449731147) (lf 7449731147)) (lf 3350935)) (node (node (lf 774698310208405636) (lf 5771952152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 1071933685383413772) (lf 35737416622121) (lf 35737416622121)) (node (lf 1835225) (lf 6493992586751244533782) (lf 1835225) (lf 1835225)) (lf 3309873)) (node (node (lf 1220629) (lf 123153356161064) (lf 1220629) (lf 1220629)) (node (lf 12819259547) (lf 7231844327605877866504) (lf 12819259547) (lf 12819259547)) (node (lf 123710025179297) (lf 7674737335355692335136) (lf 123710025179297) (lf 123710025179297)) (lf 3490145)) (node (node (lf 12819095707) (lf 8634031089679745056822) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 6493929530858903093260) (lf 13624713411) (lf 13624713411)) (node (lf 16040730801) (lf 118759605272624) (lf 16040730801) (lf 16040730801)) (lf 119855827861528))) (node (node (node (lf 10000343173) (lf 139646433148939) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 116556286443604) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465225) (lf 972865490374623252) (lf 5436465225) (lf 5436465225)) (lf 3293455)) (node (node (lf 1433739) (lf 119854821228568) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 5460866824533992112136) (lf 1499315) (lf 1499315)) (node (lf 120410684874907) (lf 1071957876451164182) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 47832447049751) (lf 8633941012189639344172) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823350956063) (lf 6494019600652427411464) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442819) (lf 909828290805055524) (lf 15772442819) (lf 15772442819)) (lf 3309935)) (node (node (lf 123156108132496) (lf 1053942376416755766) (lf 123156108132496) (lf 123156108132496)) (node (lf 47833655337027) (lf 8781343810401557757964) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 909831590682116158) (lf 1859795) (lf 1859795)) (lf 9060532264))) (node (node (node (lf 1368199) (lf 9329115238) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 139646433427542) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 891813891221798932) (lf 14295916691) (lf 14295916691)) (lf 3375389)) (node (node (lf 5435957257) (lf 1008900880973791272) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 5682263782215928414216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 7674566195271317061658) (lf 53332690001951) (lf 53332690001951)) (lf 3260747)) (node (node (lf 1261025489527685128) (lf 1008900880974135340) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 17114325167) (lf 7305793433487435923464) (lf 17114325167) (lf 17114325167)) (node (lf 109412288176133265261609002) (lf 855785095410728998) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375485)) (node (node (lf 12013854883) (lf 1144019866924793920) (lf 12013854883) (lf 12013854883)) (node (lf 1477224663142154308) (lf 972868788372684812) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 17047675062) (lf 118761215950928) (lf 17047675062) (lf 17047675062)) (lf 954863185621057590)))) (node (node (node (node (lf 548883) (lf 1144019867529101376) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 128649974693960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495254455284219972) (lf 7305793435686459179020) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 140204310257855) (lf 972891882009526342) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 221195) (lf 94566053412888) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 720650715424620552) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 5903651740395191353366) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 3422740499) (lf 1144030862041055272) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 7305586267904576503816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144036915530023070) (lf 7305703374689027883040) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490135)) (node (node (lf 6375612447) (lf 864791188845625398) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 828743704692031500) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584176538181550126) (lf 828759099868315690) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123154362793995))) (node (node (node (lf 1597603) (lf 116555078336523) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 139646433427528) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448523) (lf 6125012668180596998164) (lf 14027448523) (lf 14027448523)) (lf 3547567)) (node (node (lf 647185) (lf 8053653528) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 118757323137046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 7674593214670058078230) (lf 50033349713947) (lf 50033349713947)) (lf 3473717)) (node (node (lf 5704458261) (lf 819749695013699628) (lf 5704458261) (lf 5704458261)) (node (lf 104466222563482) (lf 972865489569316872) (lf 104466222563482) (lf 104466222563482)) (node (lf 123709890896033) (lf 999917875270238240) (lf 123709890896033) (lf 123709890896033)) (lf 3424615)) (node (node (lf 14966841503) (lf 100062403936310) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 7453160222693544607756) (lf 14161600707) (lf 14161600707)) (node (lf 974947) (lf 7674728336952530599984) (lf 974947) (lf 974947)) (lf 8053260299))) (node (node (node (lf 11074117765) (lf 119856096542810) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 1144030862041350228) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 7305649324896429572116) (lf 53331750363153) (lf 53331750363153)) (lf 3227927)) (node (node (lf 1695879) (lf 123153356161048) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 6051162634893771505672) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 7674728322658879438870) (lf 990912328639266970) (lf 990912328639266970)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 94563771940908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070564040734) (lf 7305703361494888349704) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1613989) (lf 1071957877390688292) (lf 1613989) (lf 1613989)) (lf 3424627)) (node (node (lf 123158188531856) (lf 105558888218688) (lf 123158188531856) (lf 123158188531856)) (node (lf 98530627489893313900199942) (lf 7231844329804901122060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023543) (lf 909834889216999492) (lf 2023543) (lf 2023543)) (lf 9329115176))) (node (node (node (lf 40133852209157) (lf 128652189565034) (lf 40133852209157) (lf 40133852209157)) (node (lf 846773498580123812) (lf 119854821326938) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 186922681647172) (lf 7305766418486741418004) (lf 186922681647172) (lf 186922681647172)) (lf 3490077)) (node (node (lf 9731940489) (lf 100060390408232) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 6493920521460625080328) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 118759605092378) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457357)) (node (node (lf 10671579283) (lf 1144008871808516140) (lf 10671579283) (lf 10671579283)) (node (lf 9371810785588483047582) (lf 8191237149027105013768) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407411962059) (lf 936849888703545382) (lf 131407411962059) (lf 131407411962059)) (lf 3473789)) (node (node (lf 8338730055520019054755) (lf 981890279936835648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 972870987395973132) (lf 1663051) (lf 1663051)) (node (lf 3080313) (lf 130856380727406) (lf 3080313) (lf 3080313)) (lf 981884780365135883)))) (node (node (node (node (lf 1138821) (lf 119856096297032) (lf 1138821) (lf 1138821)) (node (lf 100067236438150) (lf 119853613269064) (lf 100067236438150) (lf 100067236438150)) (node (lf 1495254455284170764) (lf 8191264172823892541452) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 140204243140798) (lf 8191291228506517274698) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269899) (lf 1053942375476805656) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 720652914447876108) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 6493974572352735019030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326251)) (node (node (lf 12013707411) (lf 8053768232) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 5903651732698609958920) (lf 12886417590) (lf 12886417590)) (node (lf 193520556818464) (lf 909828290536620064) (lf 193520556818464) (lf 193520556818464)) (lf 3473755)) (node (node (lf 4228112407) (lf 981884780365283382) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305052832) (lf 7453151215494289850380) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040943791) (lf 891813892698193962) (lf 16040943791) (lf 16040943791)) (lf 9328459800))) (node (node (node (lf 1409359877) (lf 119855827861590) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 116556286312532) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 7674539170375017906196) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 647215) (lf 116556286296088) (lf 647215) (lf 647215)) (node (lf 12953460911) (lf 118758396878886) (lf 12953460911) (lf 12953460911)) (node (lf 12765696388194831515674) (lf 828759098526138390) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424567)) (node (node (lf 14228299922) (lf 819749697026965548) (lf 14228299922) (lf 14228299922)) (node (lf 1581245) (lf 828752500516749320) (lf 1581245) (lf 1581245)) (node (lf 1013431976714698912) (lf 828755800930730020) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3441003)) (node (node (lf 6509830169) (lf 8634058111277509328950) (lf 6509830169) (lf 6509830169)) (node (lf 8338874188302428700867) (lf 6125012663782550487052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007667) (lf 972886382974910512) (lf 1007667) (lf 1007667)) (lf 100059182333963))) (node (node (node (lf 13221798021) (lf 1053965465221333003) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 119854821228630) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159329751184) (lf 7305658332095684329492) (lf 123159329751184) (lf 123159329751184)) (lf 3490073)) (node (node (lf 7600842271574581133446) (lf 1144042956669141016) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669825044) (lf 828739306377019400) (lf 20669825044) (lf 20669825044)) (node (lf 15101305045) (lf 7674755344256643710998) (lf 15101305045) (lf 15101305045)) (lf 3260743)) (node (node (lf 100065692762246) (lf 1053936877918814252) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114341567) (lf 882806691161735176) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 7674755351953225105444) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 2886000675) (lf 1144019866924679232) (lf 2886000675) (lf 2886000675)) (node (lf 113263053914246) (lf 6125057699778824273932) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147447) (lf 909835988728627270) (lf 8121147447) (lf 8121147447)) (lf 94567060389932))) (node (node (node (lf 79791760533807327459983364) (lf 100059182333976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846773498580074636) (lf 1144034160576233562) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237843) (lf 7674728321559367811092) (lf 121510599237843) (lf 121510599237843)) (lf 3277089)) (node (node (lf 10805715081) (lf 1053942375476805672) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 7305577260705321746440) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195727) (lf 6493992592248802672672) (lf 123710025195727) (lf 123710025195727)) (lf 3260753)) (node (node (lf 2214813717) (lf 981879284820557868) (lf 2214813717) (lf 2214813717)) (node (lf 175926223028256) (lf 7674755336560062316552) (lf 175926223028256) (lf 175926223028256)) (node (lf 130857656139946) (lf 7305766428382346068006) (lf 130857656139946) (lf 130857656139946)) (lf 3383707)) (node (node (lf 11611185315) (lf 1053947873035337792) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 972874285930905612) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007725) (lf 972886383914434622) (lf 1007725) (lf 1007725)) (lf 1053942377423388726))))) (node (node (node (node (node (lf 155653) (lf 105562176553024) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 116555078336584) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 909828289194442764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438225983) (lf 972891881875308612) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 79174032212100) (lf 139646432772120) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1144037459111116896) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 8191246162823429537812) (lf 119311307415701) (lf 119311307415701)) (lf 3227943)) (node (node (lf 14027202705) (lf 5771952168) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 8781316786604770230280) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202699612367) (lf 7305658338692754096160) (lf 140202699612367) (lf 140202699612367)) (lf 3424597)) (node (node (lf 156132798840844) (lf 9371954890327439704108) (lf 156132798840844) (lf 156132798840844)) (node (lf 106115691421873) (lf 5534689831825006821388) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742765) (lf 7674737338654227218470) (lf 7315742765) (lf 7315742765)) (lf 3539327))) (node (node (node (lf 1335431) (lf 9060679752) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 123153356161096) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 828744804740546580) (lf 7449747535) (lf 7449747535)) (lf 3227907)) (node (node (lf 95117487743109) (lf 105561169854488) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 855760903269236748) (lf 16040583343) (lf 16040583343)) (node (lf 15034163412) (lf 972865490508840982) (lf 15034163412) (lf 15034163412)) (lf 3211569)) (node (node (lf 12013756563) (lf 1144034160575987752) (lf 12013756563) (lf 12013756563)) (node (lf 12819341467) (lf 6493974564656153624584) (lf 12819341467) (lf 12819341467)) (node (lf 123710025212113) (lf 7305793446681575456800) (lf 123710025212113) (lf 123710025212113)) (lf 3342687)) (node (node (lf 12819112095) (lf 1144014369366540342) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 5903633720499123699724) (lf 5570617411) (lf 5570617411)) (node (lf 1144045712696787118) (lf 891813893100847152) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 4832034827))) (node (node (node (lf 2483200005) (lf 8053768203) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1008922872817385556) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7231844334202947633172) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 1433745) (lf 139646433148952) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 118760544362566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 936849887629803542) (lf 122610245066955) (lf 122610245066955)) (lf 3309887)) (node (node (lf 30238650343447) (lf 7822284272944942678060) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356211743) (lf 7305658325498614562824) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925347) (lf 972874287541518372) (lf 1925347) (lf 1925347)) (lf 3244399)) (node (node (lf 123708011454623) (lf 1053942375477198902) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295801989) (lf 7453178237092054122508) (lf 14295801989) (lf 14295801989)) (node (lf 2023651) (lf 1071975470382039088) (lf 2023651) (lf 2023651)) (lf 9060401192))) (node (node (node (lf 581639) (lf 8053899271) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 139646433280086) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151123) (lf 7305703368091958116372) (lf 5839151123) (lf 5839151123)) (lf 3277083)) (node (node (lf 5435957261) (lf 954857684640038952) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 972854494452875272) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701915) (lf 828750302701420570) (lf 69825498701915) (lf 69825498701915)) (lf 3457353)) (node (node (lf 18143619768329) (lf 954857687056285740) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292335) (lf 999900281473581064) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 828759099599880230) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 12013838499) (lf 981890277923536960) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 828753600296828940) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 936859785516154954) (lf 7986798647) (lf 7986798647)) (lf 864791193073483830)))) (node (node (node (node (lf 286731) (lf 1053947873035026443) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 119852807929928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529797) (lf 1071957875780075532) (lf 7315529797) (lf 7315529797)) (node (lf 14093884496544365527102) (lf 7674755370644922777670) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9664798852) (lf 954857684640038936) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 1144042956669255786) (lf 4228243495) (lf 4228243495)) (node (lf 972894631594852500) (lf 8191291198819703324692) (lf 972894631594852500) (lf 972894631594852500)) (lf 3375401)) (node (node (lf 3422724115) (lf 139646433034280) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 6493929528659879837704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144037465621479582) (lf 7305676353091263610912) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3359063)) (node (node (lf 2214846491) (lf 1053936878858616876) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 6124985642184786214924) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438291535) (lf 972891879862042662) (lf 69826438291535) (lf 69826438291535)) (lf 116557292929035))) (node (node (node (lf 1597579) (lf 139646433034251) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 139646433280072) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 972859992816402452) (lf 6375989319) (lf 6375989319)) (lf 3416479)) (node (node (lf 94567664820362) (lf 123151745351704) (lf 94567664820362) (lf 94567664820362)) (node (lf 35737416605737) (lf 936830094608564244) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034163412) (lf 828752501456273430) (lf 15034163412) (lf 15034163412)) (lf 3375413)) (node (node (lf 1677893637) (lf 8053899304) (lf 1677893637) (lf 1677893637)) (node (lf 12819194011) (lf 7305631303900850290696) (lf 12819194011) (lf 12819194011)) (node (lf 123710025113761) (lf 972886381901168672) (lf 123710025113761) (lf 123710025113761)) (lf 3514795)) (node (node (lf 14966579355) (lf 954863184614424630) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 828744804203675660) (lf 14161584323) (lf 14161584323)) (node (lf 1712305) (lf 1071957878195994672) (lf 1712305) (lf 1712305)) (lf 123154362794008))) (node (node (node (lf 11074084997) (lf 119855827959898) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1144030862041202772) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 8191075026037589147668) (lf 6510223439) (lf 6510223439)) (lf 3326223)) (node (node (lf 1695883) (lf 1144034160575987736) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 5534653800828964536328) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 7305766419586253045782) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440961)) (node (node (lf 84022336846697872777953286) (lf 864785694508711980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 828755799051681800) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442787) (lf 936849888569327652) (lf 15772442787) (lf 15772442787)) (lf 3342703)) (node (node (lf 123158188531870) (lf 9371999931821271629878) (lf 123158188531870) (lf 123158188531870)) (node (lf 47834058006599) (lf 6051252709085342334988) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859763) (lf 936853188446388286) (lf 1859763) (lf 1859763)) (lf 9328967720))) (node (node (node (lf 1630343) (lf 139647037456486) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1008926170144309338) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 909828289731313684) (lf 14698569923) (lf 14698569923)) (lf 3391773)) (node (node (lf 3288604689) (lf 1053936877918584872) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 5903624711100845686792) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 972865490777276442) (lf 52232909938767) (lf 52232909938767)) (lf 3342667)) (node (node (lf 1261025489527668744) (lf 94564845797420) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17114325151) (lf 7453367386077380771848) (lf 17114325151) (lf 17114325151)) (node (lf 109412288176133265261412394) (lf 882806693175001126) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391869)) (node (node (lf 15235080355) (lf 8265123235300205346880) (lf 15235080355) (lf 15235080355)) (node (lf 1477220814650114056) (lf 8191102043237306908684) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 25233924214) (lf 999913478834339920) (lf 25233924214) (lf 25233924214)) (lf 954863182198259723)))) (node (node (node (node (lf 548899) (lf 116557292929096) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 8053768264) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061718728716) (lf 7674737324360576057356) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 140203773386943) (lf 8191291226307494019142) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 352267) (lf 1144008871808172056) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 118756383612936) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 7305604289999667413014) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 5570224147) (lf 119852807929896) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 7674521149379438624776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 972874287273082912) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 2080595991) (lf 8633941017687197483062) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 7010429357724455305228) (lf 106115288670369) (lf 106115288670369)) (node (lf 110621361574202983892762670) (lf 7305703380186586021930) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060532235))) (node (node (node (lf 7158066364012550996100) (lf 116556286296075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 981901273039814740) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 828747003763834900) (lf 14027448519) (lf 14027448519)) (lf 3383707)) (node (node (lf 385035) (lf 139646433034264) (lf 385035) (lf 385035)) (node (lf 11215908654132681310224) (lf 101165808181280) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12765696389844703002698) (lf 972868789043773462) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3506485)) (node (node (lf 696341) (lf 7822239236948668891180) (lf 696341) (lf 696341)) (node (lf 104466222497946) (lf 8191075019440519381000) (lf 104466222497946) (lf 104466222497946)) (node (lf 123709622460577) (lf 828753601907441700) (lf 123709622460577) (lf 123709622460577)) (lf 3457383)) (node (node (lf 1318945) (lf 1053942375477067830) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 7674521151578461880332) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 972885283463266352) (lf 974931) (lf 974931)) (lf 9329115160))) (node (node (node (lf 13221601413) (lf 1144034161180262490) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1008926169741606998) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 7674584206371291693076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277079)) (node (node (lf 1433759) (lf 1144037459110920216) (lf 1433759) (lf 1433759)) (node (lf 20669939748) (lf 6124949611188743929864) (lf 20669939748) (lf 20669939748)) (node (lf 999919527894007962) (lf 972885281718435862) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 100615985488019) (lf 981879282807144492) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 7674638242969750470664) (lf 12953575607) (lf 12953575607)) (node (lf 15168209060) (lf 7453376408669798318116) (lf 15168209060) (lf 15168209060)) (lf 3506547)) (node (node (lf 1335331) (lf 981890277923422272) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523817079) (lf 936856486981271620) (lf 8523817079) (lf 8523817079)) (lf 864785690750451723))) (node (node (node (lf 40134925950981) (lf 1144042956669141003) (lf 40134925950981) (lf 40134925950981)) (node (lf 792728653582860428) (lf 1144034160576086106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 7674701299961603538964) (lf 186922681647124) (lf 186922681647124)) (lf 3522845)) (node (node (lf 10805715085) (lf 954863182198259752) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 828743704423596040) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664121374) (lf 7674737332057157451802) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490125)) (node (node (lf 14698143899) (lf 8265123224305089069100) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 7453376393276635529224) (lf 1581121) (lf 1581121)) (node (lf 131407411962027) (lf 118759605190694) (lf 131407411962027) (lf 131407411962027)) (lf 3506557)) (node (node (lf 1351717) (lf 8634085138372831739968) (lf 1351717) (lf 1351717)) (node (lf 7181393995) (lf 828759097855049740) (lf 7181393995) (lf 7181393995)) (node (lf 1040507) (lf 1071978769453793374) (lf 1040507) (lf 1040507)) (lf 1008906381149601846)))) (node (node (node (node (lf 1204357) (lf 123154362794056) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 1053962166686400584) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 972891878117212172) (lf 1695823) (lf 1695823)) (node (lf 140203706269886) (lf 999917878088810570) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1400971) (lf 100063611633688) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 738667312957390860) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 828750302432985110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391789)) (node (node (lf 14161191059) (lf 1008926169741606952) (lf 14161191059) (lf 14161191059)) (node (lf 1515702) (lf 828747002958528520) (lf 1515702) (lf 1515702)) (node (lf 1585320401457250336) (lf 936849888300892192) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490139)) (node (node (lf 6375596055) (lf 1008906378532159542) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 7674512144379207122956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114718415) (lf 936849888971980842) (lf 17114718415) (lf 17114718415)) (lf 94567060045848))) (node (node (node (lf 2483101701) (lf 123154362794070) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 8634058127770183745620) (lf 15772000427) (lf 15772000427)) (node (lf 14966972619) (lf 972862191839690772) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 81605370723245044590002182) (lf 1144030862041055256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 101166479269930) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825607806998102042) (lf 7305703369191469744150) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522871)) (node (node (lf 116558232961156) (lf 8633895976193365557292) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 7305649318299359805448) (lf 1548461) (lf 1548461)) (node (lf 1013431976446263456) (lf 972870989006585892) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457387)) (node (node (lf 6509830161) (lf 981884782378696758) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 8191246178216592326704) (lf 811091) (lf 811091)) (lf 9060286504))) (node (node (node (lf 1105927) (lf 123154362990688) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 1053965465221333078) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 7674593213570546450452) (lf 1728595) (lf 1728595)) (lf 3522841)) (node (node (lf 1187857) (lf 139646433427480) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7231754255613330292744) (lf 1499191) (lf 1499191)) (node (lf 123160135155924) (lf 972891878788300822) (lf 123160135155924) (lf 123160135155924)) (lf 3293511)) (node (node (lf 100066162565254) (lf 94566053642284) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691372703) (lf 891813890416492552) (lf 106115691372703) (lf 106115691372703)) (node (lf 65427854647335) (lf 972891879727824932) (lf 65427854647335) (lf 65427854647335)) (lf 3424633)) (node (node (lf 3422871587) (lf 954868680964603968) (lf 3422871587) (lf 3422871587)) (node (lf 113263053914246) (lf 6493992581253686394892) (lf 113263053914246) (lf 113263053914246)) (node (lf 8523800679) (lf 936857586492899398) (lf 8523800679) (lf 8523800679)) (lf 981879282806915083))) (node (node (node (lf 79791760605864921497911300) (lf 105557411561496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1053965465221382240) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 972885281584218132) (lf 119311307530437) (lf 119311307530437)) (lf 3195173)) (node (node (lf 11879456905) (lf 100063611633704) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 7453151213295266594824) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862875) (lf 7305649331493499338784) (lf 140202833862875) (lf 140202833862875)) (lf 3293521)) (node (node (lf 2214813709) (lf 9371927868729675431980) (lf 2214813709) (lf 2214813709)) (node (lf 1441187619047604256) (lf 972891877848776712) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857655943338) (lf 7305793449980110340134) (lf 130857655943338) (lf 130857655943338)) (lf 3408255)) (node (node (lf 11611185285) (lf 105561170165824) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 8191147079233580695564) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25502367852) (lf 972891881472655422) (lf 25502367852) (lf 25502367852)) (lf 1053942377691824182))))) (node (node (node (node (node (lf 286725) (lf 105562176667712) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 1053958868151468104) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432453) (lf 936849886958714892) (lf 5436432453) (lf 5436432453)) (node (lf 14093884496544902529118) (lf 8191291225207982391364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 79174032212100) (lf 819749693805658136) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 128650914381926) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 8781541973183208931348) (lf 121510330671253) (lf 121510330671253)) (lf 3260711)) (node (node (lf 7674638256168252833928) (lf 119852807815208) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 5903633718300100444168) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612319) (lf 7674593220167616217120) (lf 140202699612319) (lf 140202699612319)) (lf 3473749)) (node (node (lf 156132396138508) (lf 1053936877919060012) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115691421857) (lf 5682263784414951669772) (lf 106115691421857) (lf 106115691421857)) (node (lf 892973) (lf 972886382303821862) (lf 892973) (lf 892973)) (lf 9059893259))) (node (node (node (lf 1597575) (lf 9329115208) (lf 1597575) (lf 1597575)) (node (lf 1333091880732508196) (lf 1144037459110920264) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 7231799298206673846292) (lf 5302214727) (lf 5302214727)) (lf 3252619)) (node (node (lf 774698310208405636) (lf 1144019866924613656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 891789700288266252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034163412) (lf 8191075027137100775446) (lf 15034163412) (lf 15034163412)) (lf 3244337)) (node (node (lf 14161240211) (lf 123152148201512) (lf 14161240211) (lf 14161240211)) (node (lf 12684976283) (lf 828750301493461000) (lf 12684976283) (lf 12684976283)) (node (lf 123710025212065) (lf 7674728328156437577760) (lf 123710025212065) (lf 123710025212065)) (lf 3408225)) (node (node (lf 14966595743) (lf 8265096208204882935862) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 6051207673089068548108) (lf 6644359235) (lf 6644359235)) (node (lf 1958097) (lf 909828291610361904) (lf 1958097) (lf 1958097)) (lf 116557292929048))) (node (node (node (lf 4630683653) (lf 9329115222) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 9371954912317672259668) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 7305631310497920057364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244303)) (node (node (lf 1695889) (lf 1008926169741606936) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 118761215451216) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 118759605059606) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 47830836387863) (lf 864785692227010604) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 7674593206973476683784) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859779) (lf 855785095276511268) (lf 1859779) (lf 1859779)) (lf 3260783)) (node (node (lf 123708011454609) (lf 100063612026934) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561454579844) (lf 7674539165976971395084) (lf 116561454579844) (lf 116561454579844)) (node (lf 2023635) (lf 882809992917844030) (lf 2023635) (lf 2023635)) (lf 119855827861544))) (node (node (node (lf 1122439) (lf 9060679782) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 128650914381910) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 972874286467776532) (lf 14698586323) (lf 14698586323)) (lf 3293467)) (node (node (lf 2214731785) (lf 94563771711528) (lf 2214731785) (lf 2214731785)) (node (lf 65424633159703) (lf 8190984947447971807240) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690001999) (lf 7231844337501482516506) (lf 53332690001999) (lf 53332690001999)) (lf 3490121)) (node (node (lf 18143619751945) (lf 9371900847131911159852) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 1071957875511640072) (lf 12819292319) (lf 12819292319)) (node (lf 61030076604459) (lf 7305703377987562766374) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 15235063971) (lf 1053947873035206720) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 7305658327697637818380) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 118760813297738) (lf 7986667575) (lf 7986667575)) (lf 864791188308672523)))) (node (node (node (node (lf 548875) (lf 105562176946240) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 123151745466440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 7305766414088694906892) (lf 5436383245) (lf 5436383245)) (node (lf 140204310388959) (lf 972888583474593862) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1138699) (lf 94563771711512) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 666607519896076296) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 8781587009179482718228) (lf 990909030104334484) (lf 990909030104334484)) (lf 3424553)) (node (node (lf 5570207763) (lf 1053958868151468072) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 828744803935240200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371954918371161129118) (lf 828759099197227040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424599)) (node (node (lf 2214846487) (lf 9371999926323713490988) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 6272559594774731063308) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503516619794991923246) (lf 8191291208715307974694) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060401163))) (node (node (node (lf 1335443) (lf 139647305891912) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 128650914381896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 8191029990041315360788) (lf 7449731143) (lf 7449731143)) (lf 3449251)) (node (node (lf 94567463469188) (lf 6845693976) (lf 94567463469188) (lf 94567463469188)) (node (lf 91880723694654925561987088) (lf 118757188919316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 828753600967917590) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 204821) (lf 128650914381864) (lf 204821) (lf 204821)) (node (lf 12013887643) (lf 7453205256490795139080) (lf 12013887643) (lf 12013887643)) (node (lf 123709890961617) (lf 8191246169420499304480) (lf 123709890961617) (lf 123709890961617)) (lf 3359079)) (node (node (lf 12819095703) (lf 981884780365398070) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 7231799293808627335180) (lf 15235326147) (lf 15235326147)) (node (lf 15973613744) (lf 7305766433879904206896) (lf 15973613744) (lf 15973613744)) (lf 9060532248))) (node (node (node (lf 13221568645) (lf 119853613269003) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 1053958869091172436) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 6493992585651732906004) (lf 53331750412361) (lf 53331750412361)) (lf 3162391)) (node (node (lf 1302663) (lf 123152148201496) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 5682227753418909384712) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 8191210135125922136086) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506497)) (node (node (lf 84023517438318590189256710) (lf 9371810775139363586092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719620923834398) (lf 828759097586614280) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859781) (lf 118759605174308) (lf 1859781) (lf 1859781)) (lf 3482023)) (node (node (lf 1008911880453079184) (lf 1144014369366933558) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 6125039685380314759180) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 118760007991358) (lf 1728691) (lf 1728691)) (lf 128652189450280))) (node (node (node (lf 1122313) (lf 139646433280011) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 8634085152666482901082) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 936849887495585812) (lf 14698569875) (lf 14698569875)) (lf 3440925)) (node (node (lf 5436088337) (lf 94566053412904) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 6051198663690790535176) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451415) (lf 828753601236353050) (lf 69825364451415) (lf 69825364451415)) (lf 3391821)) (node (node (lf 1269787) (lf 1053936877918928940) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 7674728314962298044424) (lf 140200551833775) (lf 140200551833775)) (node (lf 109412288167125515646877738) (lf 891813892429758502) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3416479)) (node (node (lf 12013887651) (lf 981890278728876096) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142154248) (lf 828755799320117260) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 25233924214) (lf 1071971072872398928) (lf 25233924214) (lf 25233924214)) (lf 100064618528822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 139646433149000) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495254455284219916) (lf 972886380558991372) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 140204243271902) (lf 999917877820375110) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 614411) (lf 100060390408216) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 666609718919331852) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 8191048005539336503318) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 10134659219) (lf 123151745466408) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 972859992011096072) (lf 12886417590) (lf 12886417590)) (node (lf 53332689952801) (lf 882806692772347936) (lf 53332689952801) (lf 53332689952801)) (lf 3391835)) (node (node (lf 4228112411) (lf 864791192066850870) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118384) (lf 7231790286609372577804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114718443) (lf 972874287944171562) (lf 17114718443) (lf 17114718443)) (lf 139647037456395))) (node (node (node (lf 1089541) (lf 116557561659476) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 116555078352980) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 7231817312605183361044) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 385031) (lf 116555078336536) (lf 385031) (lf 385031)) (node (lf 106114751783085) (lf 118757994225696) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844703002650) (lf 6494019608349008805910) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522869)) (node (node (lf 10000416900) (lf 8043600165833586163756) (lf 10000416900) (lf 10000416900)) (node (lf 103366039781530) (lf 6272631650169745866760) (lf 103366039781530) (lf 103366039781530)) (node (lf 1013431976714764496) (lf 7305658340891777351716) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359083)) (node (node (lf 6509830175) (lf 100063611895862) (lf 6509830175) (lf 6509830175)) (node (lf 14161633475) (lf 972859992279531532) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 7453376415266868084784) (lf 974899) (lf 974899)) (lf 139647037456408))) (node (node (node (lf 11074183301) (lf 123154362843232) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 119853613269078) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206735) (lf 828753600833699860) (lf 15101206735) (lf 15101206735)) (lf 3293463)) (node (node (lf 1695903) (lf 8053899288) (lf 1695903) (lf 1695903)) (node (lf 20669939732) (lf 6272523563778688778248) (lf 20669939732) (lf 20669939732)) (node (lf 15101305051) (lf 7674737329858134196246) (lf 15101305051) (lf 15101305051)) (lf 3211591)) (node (node (lf 819742003734659206) (lf 1008900880974020652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 972874285662470152) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 7674737337554715590692) (lf 61029808365639) (lf 61029808365639)) (lf 3252619)) (node (node (lf 2617548835) (lf 1053947873035092032) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 7674566187574735667212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 118760410644548) (lf 8121147495) (lf 8121147495)) (lf 94567060275244))) (node (node (node (lf 40134926082057) (lf 139647037456504) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580123788) (lf 1053962167626055770) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 7305793440084505690132) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178785)) (node (node (lf 11879456909) (lf 1008906378532012072) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 7010429355525432049672) (lf 135802505339063) (lf 135802505339063)) (node (lf 105785658228184424395685918) (lf 972886381498515482) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178833)) (node (node (lf 14698111123) (lf 981879283612598316) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 972886380290555912) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411765419) (lf 999900283486847014) (lf 131407411765419) (lf 131407411765419)) (lf 3539325)) (node (node (lf 3020234789) (lf 1008911877701107776) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385788735498) (lf 7231916387398939181068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007723) (lf 972885284402790462) (lf 1007723) (lf 1007723)) (lf 100064618659894)))) (node (node (node (node (lf 1335429) (lf 9060532296) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 119854821228616) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 999917873928060940) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 999917878491463760) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 105557948629016) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 747674512212148236) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 7010483406417541988374) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440941)) (node (node (lf 10403111059) (lf 119853613269032) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 7674539163777948139528) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457250336) (lf 118759605141536) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244383)) (node (node (lf 6375858207) (lf 100062403821622) (lf 6375858207) (lf 6375858207)) (node (lf 869298094524989600) (lf 972858892767887372) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 17114718383) (lf 7674737340853250474026) (lf 17114718383) (lf 17114718383)) (lf 100064618266648))) (node (node (node (lf 4630585349) (lf 9060532310) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 981901275053113428) (lf 15772016811) (lf 15772016811)) (node (lf 16040714443) (lf 6051252713483388846100) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 1187979) (lf 119852807929880) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 104465953677374) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350219) (lf 7674638250666331865110) (lf 122610379350219) (lf 122610379350219)) (lf 3162431)) (node (node (lf 116558232961156) (lf 819749698234925100) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 972867688592605192) (lf 12953559213) (lf 12953559213)) (node (lf 1013430876934635680) (lf 828759099465662500) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3539307)) (node (node (lf 6510092321) (lf 1008906378935009334) (lf 6510092321) (lf 6510092321)) (node (lf 4899512387) (lf 828747003226963980) (lf 4899512387) (lf 4899512387)) (node (lf 811059) (lf 7674755358550294872112) (lf 811059) (lf 811059)) (lf 4832165899))) (node (node (node (lf 73735) (lf 123153356161035) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 123153356161110) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 972868788909555732) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 1140957193) (lf 819749693805658152) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 7305541231908302716936) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 999917874599149590) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 819742003734659206) (lf 1144008871808401452) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 909828288926007304) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219142) (lf 8191291207615796346916) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3449251)) (node (node (lf 6644097059) (lf 8634031095177303195712) (lf 6644097059) (lf 6644097059)) (node (lf 13356253318) (lf 7305649320498383061004) (lf 13356253318) (lf 13356253318)) (node (lf 8523800663) (lf 118760544862278) (lf 8523800663) (lf 8523800663)) (lf 94564845453323))) (node (node (node (lf 79791760605869319544422404) (lf 123151745089560) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719403) (lf 123153356210272) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 7453376399873705295892) (lf 119311307530389) (lf 119311307530389)) (lf 3309861)) (node (node (lf 14026940553) (lf 1008911876090232872) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 7674512142180183867400) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 6494001599448057430048) (lf 123710025195679) (lf 123710025195679)) (lf 3342673)) (node (node (lf 1812111373) (lf 1008900881376870444) (lf 1812111373) (lf 1812111373)) (node (lf 1441187619047604256) (lf 8191291192222633558024) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129207784521898) (lf 7674728331454972461094) (lf 129207784521898) (lf 129207784521898)) (lf 3441023)) (node (node (lf 94569074278532) (lf 1053947873974894656) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053955576127045770) (lf 855785093665898508) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1810621) (lf 7453376426261984362564) (lf 1810621) (lf 1810621)) (lf 100064618807350))))) (node (node (node (node (node (lf 548869) (lf 1008911878707740736) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 116556286296136) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436432397) (lf 118759604977676) (lf 5436432397) (lf 5436432397)) (node (lf 14093884496544902529086) (lf 999917877686157380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9195012228) (lf 864785690750451736) (lf 9195012228) (lf 9195012228)) (node (lf 4228243499) (lf 1144042956669141094) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573217476) (lf 7674755343157132083220) (lf 990910679573217476) (lf 990910679573217476)) (lf 3309863)) (node (node (lf 1204243) (lf 128649974579240) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 6051207670890045292552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144037465621479630) (lf 972868789714862112) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3490133)) (node (node (lf 156132798791692) (lf 94566053888044) (lf 156132798791692) (lf 156132798791692)) (node (lf 106115691389105) (lf 5903624713299868942348) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 8191246172719034187814) (lf 1957999) (lf 1957999)) (lf 9060024331))) (node (node (node (lf 1204363) (lf 139646433034247) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508168) (lf 128649974825032) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989323) (lf 7305586274501646270484) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 79174300680324) (lf 116553870278680) (lf 79174300680324) (lf 79174300680324)) (node (lf 1450033) (lf 999876091345354764) (lf 1450033) (lf 1450033)) (node (lf 1777876) (lf 6272631657866327261206) (lf 1777876) (lf 1777876)) (lf 3260721)) (node (node (lf 7748434236364146507923) (lf 1053965465221333032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259563) (lf 7010483398720960593928) (lf 12819259563) (lf 12819259563)) (node (lf 123710025179345) (lf 8191237162221244547104) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 10671579287) (lf 954863183406465078) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 6272568601973985820684) (lf 13356277955) (lf 13356277955)) (node (lf 1958065) (lf 936849889374634032) (lf 1958065) (lf 1958065)) (lf 9060401176))) (node (node (node (lf 9463472261) (lf 139647037456470) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1053958868151615572) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7674566191972782178324) (lf 1712209) (lf 1712209)) (lf 3260687)) (node (node (lf 1302667) (lf 1053962166686400536) (lf 1302667) (lf 1302667)) (node (lf 450611) (lf 130856380227694) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 999900282413105174) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 47832447000599) (lf 864785693300752428) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956079) (lf 972868788104249352) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859747) (lf 891813892295540772) (lf 1859747) (lf 1859747)) (lf 3285391)) (node (node (lf 105563922088080) (lf 1144014369366786102) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630279) (lf 972862191302819852) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 891817192172601406) (lf 2023603) (lf 2023603)) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 8053899275) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 1144042956669141078) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 882806691967041556) (lf 14295916739) (lf 14295916739)) (lf 3326235)) (node (node (lf 3288473609) (lf 981879282806915112) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 5534689829625983565832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 7305631313796454940698) (lf 69825498701911) (lf 69825498701911)) (lf 3195211)) (node (node (lf 1261025489527685140) (lf 981879282807259180) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114325175) (lf 972881982243979272) (lf 17114325175) (lf 17114325175)) (node (lf 109412288176133265261609034) (lf 972874287675736102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3219847)) (node (node (lf 11476983971) (lf 105561170034752) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 7674593209172499939340) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114783927) (lf 1071967774337515594) (lf 17114783927) (lf 17114783927)) (lf 100064618414134)))) (node (node (node (node (lf 286739) (lf 105561169854475) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 6845808712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7315529741) (lf 972881982512414732) (lf 7315529741) (lf 7315529741)) (node (lf 140204310388927) (lf 8191264204709729747014) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 106507) (lf 1053936877918584856) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 675614719150833672) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573102740) (lf 999917874464931860) (lf 990910679573102740) (lf 990910679573102740)) (lf 3457321)) (node (node (lf 1812127763) (lf 116556286296104) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 7231799291609604079624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621381278) (lf 7231916398394055458848) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473751)) (node (node (lf 4228128799) (lf 1144008871808794668) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 6493920523659648335884) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584176538449985582) (lf 999917875672891430) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 119855827861515))) (node (node (node (lf 1597587) (lf 116557293076564) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1144042956669141064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 6051225691885624573972) (lf 7449862223) (lf 7449862223)) (lf 3514795)) (node (node (lf 253969) (lf 128649974579224) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 101165137092630) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 7305658333195195957270) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 5704458261) (lf 139646433427496) (lf 5704458261) (lf 5704458261)) (node (lf 104466222563498) (lf 7674566185375712411656) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709890961569) (lf 972891879459389472) (lf 123709890961569) (lf 123709890961569)) (lf 3408231)) (node (node (lf 14966579351) (lf 1008906378532274230) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 7305586270103599759372) (lf 13624729795) (lf 13624729795)) (node (lf 1007735) (lf 7305793455477668479024) (lf 1007735) (lf 1007735)) (lf 9060679704))) (node (node (node (lf 10000375941) (lf 119854821228555) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 9371999948313946046548) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 828752501322055700) (lf 6510223433) (lf 6510223433)) (lf 3211543)) (node (node (lf 1433735) (lf 1053965465221333016) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 5903588682303826657288) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 7453367393773962166294) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522881)) (node (node (lf 84023517546408279848181766) (lf 954857684640268332) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251527134608588390430) (lf 7231916385199915925512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859749) (lf 999900283352629284) (lf 1859749) (lf 1859749)) (lf 3359091)) (node (node (lf 1008911880453079184) (lf 954868679756546112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687883331) (lf 828750301761896460) (lf 56630687883331) (lf 56630687883331)) (node (lf 135255098540210) (lf 891820490707484740) (lf 135255098540210) (lf 135255098540210)) (lf 9060679720))) (node (node (node (lf 22541666164741) (lf 128650914381835) (lf 22541666164741) (lf 22541666164741)) (node (lf 103915460010125) (lf 1008926171352268890) (lf 103915460010125) (lf 103915460010125)) (node (lf 981901281160872082) (lf 118759605043220) (lf 981901281160872082) (lf 981901281160872082)) (lf 3473693)) (node (node (lf 5436219409) (lf 1144008871808172072) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 6124985639985762959368) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418639) (lf 891813891624452122) (lf 69825364418639) (lf 69825364418639)) (lf 3440973)) (node (node (lf 10404368998033136959498) (lf 94566053756972) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833759) (lf 972885280778911752) (lf 140200551833759) (lf 140200551833759)) (node (lf 109412288176132714901618730) (lf 909828290939273254) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441021)) (node (node (lf 15235113123) (lf 8634058116775067467840) (lf 15235113123) (lf 15235113123)) (node (lf 1477224663142137864) (lf 7453250294686092181516) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 25233924214) (lf 122060287705182) (lf 25233924214) (lf 25233924214)) (lf 981884783385329718)))) (node (node (node (node (lf 1106053) (lf 9060401224) (lf 1106053) (lf 1106053)) (node (lf 100066766635142) (lf 1008926169741606984) (lf 100066766635142) (lf 100066766635142)) (node (lf 1495254454881517580) (lf 8191246158425383026700) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 140204243271870) (lf 1071975471858434118) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1155211) (lf 1008906378532012056) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 693631316683603980) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 6125039690877872898070) (lf 65426780905495) (lf 65426780905495)) (lf 3309867)) (node (node (lf 10403094675) (lf 6845808680) (lf 10403094675) (lf 10403094675)) (node (lf 12886417590) (lf 8191029983444245594120) (lf 12886417590) (lf 12886417590)) (node (lf 193520556818512) (lf 891813892027105312) (lf 193520556818512) (lf 193520556818512)) (lf 3440987)) (node (node (lf 6375596059) (lf 100061330079798) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118368) (lf 7305577262904345001996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943823) (lf 882806693443436586) (lf 16040943823) (lf 16040943823)) (lf 9060024344))) (node (node (node (lf 872488965) (lf 1144030862645379156) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 1053958868151484500) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 7305604288900155785236) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 647199) (lf 1053958868151468056) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 101166210834470) (lf 11879702701) (lf 11879702701)) (node (lf 12765696389844702937114) (lf 828755799991205910) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359031)) (node (node (lf 116558232961156) (lf 8264961094718503436332) (lf 116558232961156) (lf 116558232961156)) (node (lf 104465551409306) (lf 6493992579054663139336) (lf 104465551409306) (lf 104465551409306)) (node (lf 1013431976714764448) (lf 972868789983297572) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391851)) (node (node (lf 4362346521) (lf 981884781170737206) (lf 4362346521) (lf 4362346521)) (node (lf 15235375299) (lf 6051225687487578062860) (lf 15235375299) (lf 15235375299)) (node (lf 1007699) (lf 7674737344151785357360) (lf 1007699) (lf 1007699)) (lf 100064618266664))) (node (node (node (lf 13221666949) (lf 123152148201483) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 1053962166686400598) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206673) (lf 7231871355800711905300) (lf 15101206673) (lf 15101206673)) (lf 3326231)) (node (node (lf 1695919) (lf 128650914381848) (lf 1695919) (lf 1695919)) (node (lf 169328146415636) (lf 6493884492663606050824) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853205) (lf 972886381230080022) (lf 14832853205) (lf 14832853205)) (lf 3227975)) (node (node (lf 86871553228934) (lf 94564845682732) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575583) (lf 855785093397463048) (lf 12953575583) (lf 12953575583)) (node (lf 56631493189671) (lf 972886382169604132) (lf 56631493189671) (lf 56631493189671)) (lf 3375481)) (node (node (lf 2885984291) (lf 105561169920064) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 972865489837752332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 1071964475802632260) (lf 8121147479) (lf 8121147479)) (lf 954857684640038923))) (node (node (node (lf 79790579942186610048679940) (lf 94560953106456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846771849111306380) (lf 9371999951612480929882) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 186922681532436) (lf 7453367392674450538516) (lf 186922681532436) (lf 186922681532436)) (lf 3244321)) (node (node (lf 14026940557) (lf 100062403674152) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 7231790284410349322248) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658223678075989245982) (lf 6125057710773940551712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244369)) (node (node (lf 981871590588432522) (lf 8634058105779951190060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 8191246156226359771144) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857656139978) (lf 1071957877524906022) (lf 130857656139978) (lf 130857656139978)) (lf 3359103)) (node (node (lf 10773096719422698307588) (lf 9371954901322555981888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 7305703363693911605260) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007707) (lf 7674737351848366751806) (lf 1007707) (lf 1007707)) (lf 100062403674123)))) (node (node (node (node (lf 1597573) (lf 6845693963) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 1144034160575987784) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 8781650055176219508748) (lf 5436465223) (lf 5436465223)) (lf 3187075)) (node (node (lf 1155085) (lf 105558888153112) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 765688910721662988) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248573974) (lf 7305631311597431685142) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3457325)) (node (node (lf 12013723795) (lf 1053962166686400552) (lf 12013723795) (lf 12013723795)) (node (lf 1573049) (lf 6051252706886319079432) (lf 1573049) (lf 1573049)) (node (lf 193520556703776) (lf 999900283084193824) (lf 193520556703776) (lf 193520556703776)) (lf 3277151)) (node (node (lf 10805829787) (lf 1053942375476953142) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8191020978444014092300) (lf 4765294659) (lf 4765294659)) (node (lf 140203773485263) (lf 855785096081817648) (lf 140203773485263) (lf 140203773485263)) (lf 105562176487448))) (node (node (node (lf 1409392645) (lf 6845808651) (lf 1409392645) (lf 1409392645)) (node (lf 15771984035) (lf 1008922871609426004) (lf 15771984035) (lf 15771984035)) (node (lf 14966972615) (lf 6125039689778361270292) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 1187975) (lf 123151745466392) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 108864000188486) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350171) (lf 972874286601994262) (lf 122610379350171) (lf 122610379350171)) (lf 3244351)) (node (node (lf 14228299908) (lf 9371765739143089799212) (lf 14228299908) (lf 14228299908)) (node (lf 1564735) (lf 828753600028393480) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7305703376888051138596) (lf 1859683) (lf 1859683)) (lf 3162479)) (node (node (lf 53330676293657) (lf 8634085132875273601078) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704851525) (lf 7231817308207136849932) (lf 5704851525) (lf 5704851525)) (node (lf 679987) (lf 972891880533131312) (lf 679987) (lf 679987)) (lf 9328721960))) (node (node (node (lf 188423) (lf 1144037459715145824) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 1144037459110920278) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 828759098391920660) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 2214731789) (lf 864785690750451752) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 7453115184498247565320) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 6051252716781923729434) (lf 53332690034775) (lf 53332690034775)) (lf 3408201)) (node (node (lf 18143619768341) (lf 954857685848326188) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117039) (lf 936849886690279432) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400242012121219110) (lf 999917875538673700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473785)) (node (node (lf 11208532131) (lf 954868682172563520) (lf 11208532131) (lf 11208532131)) (node (lf 13826056326) (lf 7453223273088327909388) (lf 13826056326) (lf 13826056326)) (node (lf 8523800631) (lf 999907981276201030) (lf 8523800631) (lf 8523800631)) (lf 94566053412875))) (node (node (node (lf 79791760605869320014209030) (lf 128649974317080) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 1053965466160939104) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 7674737328758622568468) (lf 121510599237829) (lf 121510599237829)) (lf 3162407)) (node (node (lf 11879587985) (lf 105561169854504) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 972858892499451912) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862863) (lf 828753601639006240) (lf 140202833862863) (lf 140202833862863)) (lf 3375445)) (node (node (lf 2214764557) (lf 8634085127377715462188) (lf 2214764557) (lf 2214764557)) (node (lf 175926222913568) (lf 999917873659625480) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071985919098699946) (lf 972885282792177702) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473791)) (node (node (lf 1368103) (lf 9371999937318829768768) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 882806691430170636) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1802428) (lf 972886384317087812) (lf 1802428) (lf 1802428)) (lf 100064887242806))))))
set_option maxRecDepth 524288 in
private def p31822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4e0818f91886a0362045c04d01153e3e06c802702ad3e3612182ae9f17024c78b4f898da618d2313c05d012a189c7b44f878cbe1b521ffc09d07fd3e1603483de9ebf0e847af4f8394ee29b42738a568cff19fc05d4ed7850a3b5a7c0c1031ef93dfe36a86e78ece1b9a7bec09b052203627bdc2bf01b13bf605d8efd0299100e04e84029ef301a414980d89ee706540488f729eef10d4288468785c21a1a7bac4430a213dce0878f7185c23c5a1ffc43107fd192605d86491edf1c843a485909edb18e434a4f69883a01741d08f689ed701747b4c3e507a5191632280ba9dbf3b7c05d4f67813a10f41ff46458c8a18e403d4f658a661162325c64b01753d8e24184aa9ec301740b1814c9ebf15941fa4e518a2a3942312c05d0c49190632080ba9ebb3b641064f5b8a26114a7acc3a709060f127abc05502693d5602e821f007601da7a9c2bd07313d4631c86a49e9f058c072822104fe1a1a7a6c37505653b9628a84528d0f017478387210d0e082c00780051dc93c1e02e863d0caa3c1a33fc67f041d1b063a386c09dd302ec77481c09e97090c16146978e421a5a7a4c1151e8d056603381589e8f019c0d781569e8b0e2418f4f4180ce04547a04f4380ce3d060d081568dbb1b1436e4f3f80a2099479ec1e103f9190e32180ba9e770e4c18f4e518176114c728864082ab019c0d681549e73118426f84b4845b024c1164f3785560dfa052c09701ea09ac0524f358eb61b2a799c12d026622da798c5ed1e5f17ec3ac876d0ed51a3e3a6868e9e5b019c08a81589e57117c3174f299d0e1462793c5d30bd91c563b687149e4b194434a4f239d7614623adc75d0eb53c8632480ba8e031db438046098bba139c304462b8c5617ea767c0f31d9d1dde3bc87771d7d3bae21b80d88d2702ec77586928d231d943484f1f8096021a78ec06501fa022278dc1d90ab20842341c7550d0518e63aa863882b7019c0ad4f0b80c208847854f1986e60aca78bc05f01763bf40a84f15820214cc0e74f13813a0ffa788cebd0bd902a604b80a89e071a4c78182ae9e1700e403b4ed39da60aba71ec5c10bf638f43a74efb8c661822052c05101493bd63b386928cff3bec341462980c23c2a313c6dd017618a4325461f8cfe1a1c30f86270c6a1b6c77a46d78c8a02ea312c0bb0c82191430f86250c6a1b5c77acef500f53c3e3aa86d69e1b1a1c39086da9e1707641064f09874212541eb4f0780ee000c0a54f058096394a781c7670d453c0604e843101b13bfe77e80ba9df33be405d46518eaa194277ec6511df71d543224ef98c8e39a40a54ef78176192415886a98c4e1aa277ac00707a53b3e04b8ece8c9b1d943264ef380be00ec07281631da301dc05d8ed10c69198e3a386629de3025c0534ee19dc219fa777c19302953bb63b2867e8cbf1d9c32f46d38eca1b4a775c7670c853b7e76f86489dd33b4433a4ee781820b0a040c0f101011a1608a81548ca7194c3a386849dcb052c03b8ee38c9a3b863b286349cc302747304edf84163b7631386869db71dec39bc76d0e6d3b6634380bb0c4e192276bc1d904153b561568ed381761a84768c7650c813b3e02780a49d9b01a414f81df042938ce71985ea9d9701ac1d383dc9d93007c01881fc9d8f01347244e358c0e18ce3bb86330ed31da42fd46bb8ba638d2318c6310d753b160f481eb0b9d18be23987070bde18bc3b04ec383721462760c5d50bd53afe2e98ea89d7b1d64356c76d0d593aee393862d8c5a1d6c2f54eb98eb618b436583769d6f04040e64eb58bc20f3424c4ead8bf6146c756876a9d6707940194eb18bbe1822757c1bf06f11ade3bc86b69d5b1db43924eab837a0de2754c5f30c111abe35783790c5a1b2a753c7770ef21aaa752c2d51ccb17ec73286ae9d47113c28b4ea1828e0ba23a8c7510b813a7e33687038eba1c0a389c7130ef219a232cc62f0cb13a763bc87129d3703fc161470b8ef21c2a74cc33106660b3c1204e978eba1aba74ac3991d270b0415c80d89d2307bc14e82409d1f17940a3849a9d1b0a641204e8b8bd63a2628b8e878eb61d743934e858bbe0d141734e8388ba11c2740c01b005e0f120f1c1e303c20cd273fc331066a39f604d81e10536090273dc3590661021e03280869cf3046409a4e4f875e393a73bc2af1ceb19fc3b286a09ce70cec19a4e718182031428446bd8eca1af2737c33d0bfd39b606280d503910f6603583d89cd71b64734c7470ca5399e06580d1006539963ae876e83cb078c0f285ce9cc701ac21c83d89cc310ec201408380ca04040414e5f8886036272ec1a50a11396e19d896e9cb306840e44e5781f2394a0e8c0bf019a07320e5c1d10182072a72ac06501f60212729c065010939463b286f49c9f027421c83fa9c9b14c42ff4e4b8a4617fa723c09d0752391a285c43307b701ac1d383da8a0f142c06a85069c93019407e80829c8f10c41fd4e4588660f62713c5fb06ee1dac3b686c88c571dbc31686af0ed618ac3ac8e269c8717dc1f985811c8312cc71fc5fb0e2638f63bc87689c7717dc2c083f30ad538e62fd869f0e9a1dc271bc5f707e612e271ac5ed0c0e38ce3ab8e318ef21dda717c5d70bdd38b609281769c5717642f74e2988ce11a40194e278bde16d41694e2583ce0a6410d4e238bee137c23084b29c43113c70fc3cd07d1) (ReplayFast.packedGroup 6 0x40dc30d906920ba417c37750698a7216b40d1838520cf03fc0e350658ad6215c81a85ff0b0a418e19d87dca0c3219c2f387f70e72417e3ad8e2aa0bb02540478447082912ee048809509ba13ec426883f08c212ea82dc1330309416604880950972118441f50358122025426a84d9206915ae2b585810b0a21843ee85430b2a414a81ac84d206a20c2829c23b0af140ee2c287dc8ad7414c43085f52076025404985fb0ed219cc39a856b0b0e185c1ac90431011415e2fd85af0bdd415611d832ea0a7414c40490430cde1bc404a808f082a113c40f5053a07641461ac904aa09f1bc438c504d857a16b2825c5950c2d412614e904783c20902822c1b3073140ee43385e70fee0244047903b101238ac3ac866b2081410e048808f208306f40c1503b907e219c2e880912076213481fcf39207b18b438b503b907e0ce42ff84d7106211742f787590e0204cc2395039886a115c06c5037812a024c2c385950ad6218281ac45f097140ce03086db1e1e3b74818c6d700160832817c09508521902816c09701e60362815c01b03f940a60298ef09f130f4c7c4807aa04f06940808f909cd7017c24a875d1cd60542812c28106ea0d2a811c28106ea3c84361834aa04300f41f183d3203f3e2403c501d9b72406e1f18db2a033026427f84fb01b2405e0108176a02b1314716501381f6022a808c19905c2052a807c63500f540360d681569f7f152c7df500b895a142270cc4350a1d382e70c84210856382a70cce19083e383a1d9c3b30762173a804c093050e1a4a803c3910bfd40162cd8614a00707547aa8ee19dc2082a800c4210c813ffe03381ad01b13ff61c685fe9ff70b6c0ad4ff98c7e1bf42294ff78b3e18527fac5950af53fce06981c69fe30a2436b4fef81ae11627f6c0171de13fae0278ef09fd30dc416483349fcf0d5c06c4fe5852a06c47c94e5f8362397a7f1c39f07a13f862cb80d89cbf0a8c72f4fdf887e0f7a7eec5430af93f6e0d68eb09fb30e9c7ebc43f07b13d6602b8f589fab194c1084fd388661162137c26f0bfd3f46320864b0c6a1b7403d8fcf800e0f427e6c49502a13f2e01181fc9f4f01447784f9788820f6a18ac2db06293dce1cf83d29ed70e2418a4f6180a203cc13780a89e07184c15183708e2309f478145c18e2217027afc1ad02b53d760288f4f81ee3bc27a6c04f01593c6e08081c8875b17ec367837887570eb41d585ce9e13065c3204eef80ee3b8c77740a780a2029a781cf03045d3bee0248e529de71dbc39485169dcb040422c4eb1822a055a188c3bf08e10c2618485c706211de60308f5c8cff018433f47758be63bea313c4250c4d187e031861e8ee70634779477188423b923b6c2811e991dae04a8f5e8ecf0a2c7b9476580c63c6a3aec4271e111d560c68fa6810b01ac042475180d63e5a3a6c18d1ec11d2e0c68f4e8e93107c7b546bb8be61aea3a3c5f31d6101ee02e807a80ef017403b407d80ba01f203cc05d00f101fe02e807e8adf17d42b7456b8bea15aa2b6c5f50ad915a62fa85688acf17d42b344bb8bee12ea25bc5f7096d12ce2fb84b284170184105422f812608ba0b7c09102dd0f4e03183d287a3018c1e843d780c60f5a1eac06307a908460308210841b0184106420f80c2083a0a8c05f02a1053602f814c829f017c0a7414b80be052a118c09304610fd604a83f48c0b17cc30244b98bee12e225ac5f70969181e2f986068c1717cc305473f8eba1d42398c75d0e611c363ae870c8dc31d7437046b98eba1ae2346c75d0d191cae3b6876a8ddb1db4376469b8eda1a6a335c76d0cd500563aa80148c831d94320461d8eca1872368c7650e7d1b3e36886ce8d6b1b4435a46738da219ca32dc6d10cb51ca639587288e371cac38d47118e561c42383c72b0e0d1bce39586f28dcb1cac37246718e5619c239dc74d0e751cce3a687328de31d3437846e38e9a1b8a311c7790c451cd63bc87348e5b1de439646c58d8a1d2a391c6c50e451bf636286fc8e431c843a4467d8e4219f238fc7470e3d19e63a386788c431d9c310467b8ece19ea2fdc7750bf51dbe3b985fa8ed71dac2fd47538ee217ea3a7c76f0bf517063a985c08c471d3c2e040158c460052310c6210029187630e80149f930654143834a9daf018476b4eef821e017c7774f8588663e1279cc5f71e7118262f986089d23026c7484e8d81363a327e3c0551cf139160358e4487f702741fd40ad812e02b21fec09d07f9100604e8400843701a410d421780d2085a10cc0690431090604d824082bb019c0ae408980ca0222055c0970155055e03381569c5b02647164177813205da1eec06b07b90f7e03583de9cc70ebc7314fc581fa3c127e1c04d1cad38960348e249f8315141dc468580ce1a127dfc54900653ef6358869f8e9a1a7a7ddc2211e993c2e0738f0a9f730cf41384fb7850203ac1ba82ac9f6b087415740a7812e03cc0534fb38a52072a7d8c1a50a213ebe29481a50a1d3eb6736850e9f57165430d46c38e421b0a7d4c5fd0729259e27389668dd71b14375465d8eca19727d3c10902be052a7d2c09903563e4a7d1c1df1f430a8410ac06904293e7e06080c50a211a4e34982309f3b0a742d1464781a61442258c4b11c7902ee32380ba8103011c03280809f37012c72b4f99809639527cbc103086603627cac4611c85)) (q (ReplayFast.packedGroup 6 0x8443298150a2c7008400b813aa2c3058c68f515f819a02fc0e44c4b82c2058c6254b1780ce019458b8b3302be2c023c1c3770d9e1e0a8aec16302ca30a28adc25d058545661ac915786720e62886c12d22194556034806706ce0b24189515380d6019c0328cc116b6058c68b51518f5a1e841e687a6a29f01a40328b3f1ac6088c6994d3d8442087c69e514d84421e5a8a5c6e30e1d45262f085c11d69451e0689145817e11628a1c1312075450631d86d907ca0f440038078a04b063c812513f84fe1de230fc61f041944f6120913b859244e619d8330a26f069c0ab513583aa44ce146820ca2630134043512f9cce0f62896c44107b144ae06a80c5039d44a606280c30c26168a893c3a907f544962f38616a2470a0c07086d6a24312bc0b7410f8326043c0a8511f80be066c790511d876e173a88dc4c71c9d44661428210a22f08bc34c86c50b19436e86d858ca22b0f0c02a8552a0bb41742f85113887a15c41db83fca2231cec38c47358e6a1aaa887c339066141be19c906ea21b04cc3d24f8f80ce3e3a885c069042a00a406c4713896a1c4c0c150fd814243f2884c3390bfd441e0248086a19b16cc2da90cca20b179c1ae8618a207159c76d8604846b150c11a8578a203161405090ff8ea61bc420c50fd830e3a7c23a50fb868a0de287cc0530159375e6eb8b6507c6378287bcb3f1ad60f8c6b650f59ac235bc2b28d76a1e7137428d50f1880a35aa71ec5e30a8238f2877c24f17d92eb68778bb3080a2eb2877c40708123342876c029043543ae1df90c0a1d3420c28c50e78a12186a619cc41186605ec5c850d389aa434a872c1b30301438e78882d4a1c30cf404b809b057a09d286fc2c7025a0b5286ec2c705a92f7e05083f317bd436e3908f20a1b330f40bd8b8890cf219c2fd50d78b0a3cc286ac4d50391434e04e809909f6133a2b5c76f0e9e1c1c2b550d187e612ca867c45f08e5432604e809909ae4322750c5e51d41433623982d521971ad438450c988ca1342863c019005207f2862c5d905d2430e2f786310ec52f160bf817917891fde3fb874ea18320c423850bf8bfa0e7285ec5950b5942ee0be8bd6a1730a6485bc1e704293b8e771814aa16b0a4c85650b38b6216ec24c50b183da07bc2e750af8e2a1c9428c50ad83be08527bfc42507420f5c7bf83f4a15701840ea861ca15303fc1c982c2a14f10a41d0855907ad42962ac83d4a147043c77e50a1812a109c320509f81c203ac567509d81ea0984054509b8ac6090284cc5db0c0d425e07f81a301b1425607f9093834a0362633cc6d07ce319a848c44107bd423e1c983891b591dde3bb8756a11b41fc06c80990669422e2038405172942267978e2aa03f407c1e8457f87f615fa843c10101e62e6a842c0550275420e394876ea10315942c7507f81360a6c06c507d8212043c5c24efd80be3bf27b6cf6d045941ee123907983b208b283bc059006541d613e81d7048a08ba77fc1a7023a05720a7c18d1dfe053a839c569067e08ac19750719d2e1b2a837c35305920cba836c2051ad140ee22e8472a06b117481a47818e521e0281ac60908e61c0c3be413f89b217fa09cc13f003604e27bdc66b0e4938fe232848690db0ebc1ec48678ce6061242bc5f30ea5213616386b505a520c6383876e84af095c433481f89ae119424446ef88ca123212bc6ef0eb2095c38a881f10ae40d42ff425784ae21b42f9833b20761caa40fc6ef0eb21c543768f7b109a20c471f83bf103d38fe37787590dda0254047906c90c307cc169484d84ae21b40488095011e218471f884d09ae12341dd906d903e113c209506b8ea61cec2b650698b7e0b52832c23b1ce5418e2a18576a0c30cfc19850598e02139c39285169d77174c75d851e9ef7095c43685d30bd61d643358f7aa06f0b1416a4f7b8252024404781849c7f138c25b48618122025422d8465097221323fbc70308e51bbe12b8f2710d915ae3ad84730b6617ba25dc5470a8a00ca1c2c4650995095e1c288610ad6215c12b884d09aa13ec25d9037099a1bbc30d43858ad6215c12b884d09aa13ec25d8fab0b2a133430a85c3065615e212bc3850e321cec83082568fbb0adc7bd42578ad6215c82c8501070a17dc3c9808d0fee095c2e185ff1c7e16042c288610fba15e411a825f207216b212bc6170ad6215c27f8501070a1c6434f8793011a023c0498369207203642d682bf054e095a3fbc56b10ae13fc28083850e321a7c38b875b0f26023404780930a4616b415387f70c2e0a5406c82bf04af1f742c28256a0b30e1438c873b0e2e4164830c0930b0e165471d8860a0b31d6c30a87f78bce1fdc7158866a06f0e1438c873b206e160c3ee84c9867617fa25dc3850e321cec2e285ff0c2a165481b88610b06418a1c2c56b10ae024425d838508b6171430a859510c2132471b884c899315ac42b84bb070a171430a85950b3640d43c9808d012a023c049846b09920ff426744c98b8a18542cd859d0c3213240d480d908ae0cac29c902d17dd20fe22b85389013167406c46ef864617fa1c2c56b10ae12ec81a86ef0c320cfc2ff90590a7206cc1c28809107e219c82fc5d70bde417679a8378a0b315ac42b84bb0dde18542cd859d0c3240d43c9808d08ae03640d484cd20b22132377c8670bce1fdc2b58857097640d42ff906120ca) (ReplayFast.packedGroup 6 0x2bd46364c819902019416f83e515ea2bca640c2df00d62bd4634478d804a005c23f83c485bf1e340128021002e0b7c26c83c5027a320216fd14705bd3206035806510772bfc64083e318f51e460de851e85bf1e34088806b236e1e448af883b235e07747088d2b07ce145416f8dfe90771e448af806900ce20ec1f183e51c06362c66d8551092a356c10f87c28f23008400b84d9026d1e3608884dd00d2019c03291b9236a34943c891af08562d545bd8b15168e03bc13f83e1092a2dbc3c68551223e2cf476e81d5043a082c1708b670a6a033405f864910751e46697806b03ba13740338e111b72335c1f38421044209fc6ff85511aae14d48af8d2b0a2a1e443b94d2f89ba01a403383e51b16336c6df91c10a6a34ba8dac067236a466c61551b58222470c24a91b9236a47148cd91bd18c94716034919b18b9470e035919b19014706215805b033612543c691bf81ce088413f86411dfa18d40018076a37b08843e151b5a3360444035806700ca2be45738495160701940348aef00d62be42d291b5160546ee2ff838f0a6d46e68cd85ab236f01ac8db8c8107ca32228dbc06515fd46d62ac883c9a4b01ac6928ddd23670f946f4483b80ce01945988b7b162a145424a883aa35f01ac0328b74a33f07643bc5171850a18a2801c21f2005458e153822122f945568b88e1c8eef1ddc7934d2580ca2d82646c6830419322e10e913e99073c4486e4c5b98b62de2639c2c90661316e2048ae098a730b43fe4c4ba1661572616c5e722a930a602d87850f5e1e9c3da85d71e4e1d5c718870b1d52181424c828b05c2108c2318ef88223466c0884b019a460f946924afb9c0a14cc6934af58906458a574c025002e0f12555c21f1a952a3642a83cd1075147635690dc85bf154416f8d5683bb01ac0348d8482231474035806900ca044462c8af903ba31fc57b8a8d0aa20b7c6284a8d822201ac0328af903ba31fc6408c8300ce309c2948c4502c60b96035806515f22bdc0348c590aa2428c62841dd80d6044464181dd0a4e32020eec51d022201940358af900d231642d5855b18c50446088851d03ba451c172455b84421f1a172c3e307ca31e4172855118a50b960348c5b05bf087c3e341dd82220f9428e806705be0b946448529188e03948ae8aab00d2316c63680671852016c3d387850f5e0f342498497079617ac3ab811303ba0a341458c8d18e61aec8cf42e580ce149c2958c2b1892058c8a842df80ce323c6458c2d0a66312c8a8411180ca2c0428e811109522bfa088c06500d22bbc0338ae715e6034402d91af15d6063457f852715fa2bdc20f80ed02220f3416f82e503ba02540488afb15d20e8e263912685cb01940348aef051a09fc58185a715e107760c680bb1e4219e476e81dc85bf01940348aef03aa154457641dd831a084416d8147063a0dcc0e0411383ba076c311411180ca2a340348aef00ce2b9c02d878d10820b7c172828b05c21b5c78b8f0f0022044408983d70ab6155c8d842e580ca2bd458142df8ab20a3436b8f0f07ae00441d283a31e2e0b9416f91b18bd6188c3ab51af8a522bfa57acaf50d76184c423451d81a202fc0328513089e14748cd845915f946b610287cea35717c43d751a98be20fbc3728760a34f06f44064e898bfe0e3418f451d8952113c28e8e890be146963738680a3430a2c3434d2f80ce336c06680bf02c60724697451d8a3a0f8c227806910ca46848d385512349469e70185a51c1146963e791a3a346087c1118d8b0b56359a8d1cd371ab608842d58d42a343034405f80690ab211646c5451d889e01ac0348e111b0a16ac6dc82210f9e01ac0348d851c2216ac6dc806719ae17c43ac87610d5a1ca428e874b05be0b528cfc6130f69467635682d8a333376c8c3c3e31ba5453e69e914e9fdb02fc7f64ce7a30e339c0be8bd2a30f05fc0bc8bc0a30716fc2da8498a2f301ac0338c9f02c231128bac5d30c09428e10f87969dbf12a45ba46498712073a226c3e107ca019422684a916dd11368ce84a1089911460c990a2889b15441f2844d08a201948c18b3d0c9245d23c9c0cf019a4662324c06500d22d1c0338b150c02461c76f861322f21e4c43286490be206347944edf80d201945a381d500ce2c5402d8b670c2e0664170828b0b4e2d5410e87871dbd467606880cd0952460c284919b103d19260348065168e016c5c09179051a19228cdc021002e04d28c3c06900ca2d1c0338b150bce18343089179230e2d9a8ccc38106e1465e3ac91958d5a0b4a8c9cacd15d62b240bd8ae8959b2b34567817d16312b360bf81791599464606680bf039e45a28c7c78d1df94636146827f16ca169c5a6518ba3122d6a7c4c013000a3e228b9c33d057a0e7257bc06b15ee0f941f38c7495ef01ac0328af907c22bda8b4c06700ca45a23e0d1730f8146261f283e71b9d461e17087f4a30b0f946ef47b785c21eda8c1c06b00ca46065bf83e51c2945fe7aa863504121902810c39f204145f6035806900ca2d0c69acd35044635928bdc21d043e2d528bcc06b00ca2e042ac8b74a2ef3d44157517581a203342875173905e08143f447c9879a1f228b8c5ab1b8145be0328b7ea2db20f43f682050f8545a68b3916915e6019c032916b82be2c328b4c06722ce01945925167a2ce058c0b28c22a2cf31040b08c9aa2cb))) (q (q (ReplayFast.packedGroup 6 0x93c0fb468780d6019c66b444981be04b42244315862a082a224c7d901be0ef479d806b09d61544595803900ce1a1c07480770c6a1934224914d19760424808908f1b5a07447b5852905b636ec0cd814a889301ac2a88f3b007201a40338caf1aca0424033806b00d232bc074878500b62cac03b86350c9a1a546bc828103321124320469580ce01ac0348caf07123dac0e882db0a52052c0cd8d868d0f1f641de806b236a3cec0348d83229a36da275c3bd0fb2037c03584eb0d0e12a43ec806b01be0ef42758687019a02fc297865da37217fa275d1470a5614c48da91bb1e7601ac034806700b61a5480e80e719ae36140b081091e1609fc31a864d0cba40446fc91471c9a14ac1918e1519ea065c0488641029a13ac0b746958a660742343cdff07ce384233bc0cd017e071a1dec7d901be01ac33b8d17175e34447f6806b17a603740338c9f021201a4681812922f200e406780bf19ce1a54690819905160b8480886870caa087c3618cfb06960dcc161824304ba0ef46854695819e02fc03583870656342c7a583bd80d201ac68181d9050a0374047805b045a1a5431c80151eaa33ec1de85511a452ebe06f806b00ce19dc64f810900d2340c09487d922f23c2c13f86350d2219348088d21175e2f4c673832b20f6342a5d7c0df0fb219dc035812922f201a46818f0b0c7a1aa413f822101ce02fc00b8f8d015119de33b87d901be059407280bf00d601a4033801702fe05e45d78d8319aa304c679818d0152090c5ee80a504c235546ce8f5503aa0a147b64bdd80ce01ac66a80691b0636dc5ee8f0b04421a1c31a8df70d220cac83c8d9c975f037c3ec83e702fe2ebc0358fed182230545f2c78d0bfd2f76035827f05160a146d6832b1b252ebe33b87d901be0594072806b017e005c2fe8bdd0a722c445f28baf1de2339a5f2c06b15de304a5d7c4dd00d601a4033901715de13ec5f28baf031a30a25eec677181a1f64035806915de2c446098be5089e2f742ad8bf697bb01a40358be50bfa033c05f8ffd0f8e0b0c10f826917b9303633b87d901be05940358ddb089e1eaa588c17f01bd19de03580670cee06340c5818f1926332c1918b11228d19de06880bf0cee1162595d16300d645f4594c21f1a7d19de5948fed0fb2037c0b286770c7205fc5954b69802e3f2a595c06b00d22f9478585ab17ed2ca628987d901be059407280cf017e01ac0e0817f06e63fb46738b1106760c8c606837505862fda588c0cd004201ac06f8fed19ce05dc587c4d50bfd2bf630083708fb3019403587d916e92bde40f83c495bb009400b84d907891f66032806b0fb2037c0338b1116b62b740af8b2b0a5e2bb256ec7d915ba14bc035806516b62bb62ff838f063d2b763ec8aed09b2037c032806b165617fc035806502fe2b74577c0bf002e0cec0544aed8f4a01ac0328025002e0f141df8b6895c3172424647d980ca01ac76f479b80d6019416fcb29165e0f8459540df85be037c25442e595c20f8456d40df8f360b9416f80df00ca1f64299919b15d51f668cd8aec8223023c13f80e10c95037e577879b05ca0444035806503221f645ad8b5908560f841cf8b5f15ee037c7f68ad881bf019402d808f01be46343254af986562c6a57bc06500d62d6c0338b0d092a10ac36e83d70ab216945b247d98f3601ac03287d923362be23ecc2df05ca1e6c3ec8021002e14b426c813715d92bc60338065161e0f8458947d98f3604443ec85fe95db019457b8afc95cf14b42ff47d980ce01943ec919b15cd1f663ec85fd002e008c0fe8e6f063d1f6624a84dd017e005c77881b30bfa14e43ec85ab00ca466c57847d995da0cec3ec4aed80ca466c576824f15912bbe3cd806900ca008400b813515dd1e6e03580690f36309c8cd8c58984f1e6c16f811118c231f42998c7f032214b48cd85ff067601ac05f801701522e5c0338c2702c6321407285ab18c60884343817b18e20c8c61b4c7f80d6008400b8135188931f6068914518c331841f3879b00d6466c63f4c7585c21d2a630c79b05ca01ac8cd8c74984b12543d3479b87ca0f8c17282df0222466c0338c25092a1e6a581c5ab1b411e6e215806900ce016c63c8c2518ae451c0cd85330b563fb46218c61172a058c04791be85cb0b943cd87c9a2a201d43e487c28f370b7c2548017004a01941e2848308fe0b9408884dd00ce2b9c24a8b030f3614e257ac5f110811e6e0d987a7108205ac32d87630be10b96640811100d61e6c57a8c7f05ca144c28a915f1889314623f85fe85cb01ac0328af9190a019c613819b084203a40348c5900b60b9463e86d70d061544628821f03aa1dcc1058c4505b60b8418c838918e10b96256806b00ca2be46428067184e066c21080e900b646dc36b864b0d061c8c17284f0a3730e3c0e342e580d6019457c8067184e01a462c82e50aa201d40a38c5103aa082a8dbc0bf00d6005c0478ef1172d3216034806b18b209fc1468c630b4e321263ec0d100d602548938c7c95eb2bd416f479b85be451c57a852d00d601942ff8533017e019c00b8af9184e31140b18ef1172e028419d879aa02f033480b4c81804a005c64083c4a35f1ad416c4c8199020b7c088806b00ce120c6348c23092a46bc62091b58a66451a8d7c0671846019457981630f4d34be5798c6907ca31b2640c2df1902) (ReplayFast.packedGroup 6 0xf8c1f28111089a01a46be80df02c2016c1e584f51b6238142908e8889d712a40a4444d829246d40a484a901be00940b0878503ba0f8c088814900d2016c293844d09ea36041e58fed09d513d606f802502c230940ee444d80d2016c6938d01033610ac24a85ab237e343a012c1110292037c0ee8129089a057c01284a885cb0f845be4025894e1364246846509ea1e6c36683e101a202fc0328025002e0fec5b584071de20b92366c52901a20334032802500422df424a883907f62de42578177163913d60688065004a14cc2938b33092a20e480b8b19095e0fec596411181be0eec366811102be1ebc8d487c903b904460a480df03ba080c36684f50222454227ac1490d9a077406f91b50aa21e4c0b087ab09ea3a1c8d547ab82c201a429487a7092a36348518d5c8f2705248da86cd0776077403283ef0dc61d7c8af852916fa125457a44f58a3e1eaa088c1090252034405f806502c22cbc7f685ab159e2c8c84f845900ca01a4590827f011e016c2898ae70a4e2c5c0cd842b092a044478b872305b60b8427a8b270c021e4a3c6ce330c091b360ee80df0d9a057c8a8478983aa322a366c14909521b340ee878915ba1974101478987ca02fc03280171de22b3a366c1dd07ca0524101806515d21b343c4840716591e2623f8aec8d9b1b340a4820315d211fc3c4865d819a02fc32e478982922ba401280d108fe0fec0ee83e500ca037c04f84470a72131c5664755a106147a368c52720151b360ee844f15191a5626381768d0f06340758efc8cf707f42a946298b220e1c57e44eb82fe16ac5fa43cb831a03940848f0b044209fc31a86390c9a3bb43a683cd079640c2103c46f0b9d052627581dd040e0f941f181491c062b7403480df02c2080c067853d0c5236fc2ff8797215209a48d1462980d2362c0b0914c8293037c10381610f4e07741e583cd01be081c0b086290f0a01a402d8fed0cf62f5c68380dd0b56344c785822104fe18d477686410292083a33dc1290c6e405c40f910c8c6f05fc0bc8bc68c5313ac0ee820701be058408481290a5618dc33d8fed0f4e1254314463789d614ac06f820702c207741f180691afe381c2d591c1203518a60ee83e501be00e40348d8f183a386c8aa808f07423c2c31a90ab0aa2357a275c4eb040e037c2adc1610f5d13ae06880bf08b2077410383e507c6380c0348d8b09d6125424b85eb0ec21ca42a88d5b043e145c3e344eb81be081c0b087a6840f081c226d15103b90ef61bf851f0e521b32103c06503ba037c0af8b31040e2dbc1f08b7b0252451c298848f2219081e03280df02be2cc406680bf040e07221bec5c50b9a0c4a103c0df040601940af8b3115ba081c1c785fe840f019406f815f0cee2cc2101c203025a037a101c065040e037c0338b0d02120df46928b5f03ba107c1f08b59077a066c24a844d169a080c06680bf004a005c1e2847f200e071a226c06500ce2c340348b3f04fe03bc8c743bd8406081c03281dd06fa2d7c6928069167e019c5b18529089a216c27587f306120cfc1de44eb90b601945b18067161a01a459f82e116ae0ef63bb885f0c262d942ac88548407081c032837d16be077420f80df00ce2c340848069167e033c06680bf00b62c943c2818d01da113c3d583bd0ca240443aa814d16ae0b6c24a8b63040602ec33c81c106e605e41b890191635080e0328069167e080c3cb43bd80ca019c586818d00d22cfc02d86d705160a140bc8b5715f22d2a1bec0d1017e11640328067040e2c340ee87a716c212542938b62840f081c07380dd06fa3fb45f9437d8b56081c06e81dd07ca02fc03580171a4a4664602878d0bfe09b4054420783ba0f940358069040e0df48cc8d711eaa15446a5437d81be081c0ee83e300d20df46b58f0b16050df606f8039040e01dc2d58551229d081e31a864d03ba0f9406f806706fa081c1de8d25198604242758529089237aa275cd25004a005c1e2847f221207421dec37d040e034405f8067077a3d9466243bd81a202fc7b281dd228e14ac6128dee840f18d4326863701be00e40ee812900d2019c02d878509d60ef468e8cc51ae619ec3aa818d0212379421283a1040d13ae06f80670f0a18d4326863703ba0f9401c806900b6346c6618d710eaa0634084814d07920f2c103c2070c410ef606880bf08b2037c033852d0a4e17fc1de8c9b02fe2bbc5d543bd81be1e1431a864d03ba04241de8d1f0893066c24a814c877b037c08486350c9a18dc01c81dd00d2016c3a68755031a0f2424a83cb0c4235d4103c2070c810df60ee83e300d235ac1f28dd30c7a1aa431a86d11dda033c0358065004616942d58dd71b4210b42ac828304420abc314858d0486426c6cb41dd83ba1f6406f806700d633040b08109077a11248da8ddb01d20df42948ddf03361084275852f017e005c2ff8323067633bc054817d180113ae033806b198201a46b6805b0612371c14582e10f123be21bec1dd00d60ef40338cc1089246d46ed80691ada113c42d84eb06fa0cfc17083090fe50df60358da30366371c1c5880706fa3cd42f844eb8fb201ac0ee83bd089246d46ed844f00d2156c6b6444980d637740eec3bd00d63cec2248db9089213ac06f87d91fda077233dc025002e2bdc72341dd8d0e058401c806b03ba088478586370cf615446ab8c1503aa)) (q (ReplayFast.packedGroup 6 0x16c60f982708a3b08ac19d83f11b0e16c46b284c90982320419f851d182624343c98c9113b51e4e3c98eaa921b324451f47938bea344c364451d990232ec28e8a7f0266327228ecd3519020cfc65d81330f260a9c60681331b2e0ddc4df851d0d911e4e69a8c7107fa00bc00f813d09420c5c63745b19b0e08dc119833b0f26132426085b1149e29345208a470ba62ecc4ee82bd19322cac4d481b3058e17b46c9890c9767293c2e981bd16560a9c3164b2b9656293a2d8c22b07e216c46488a488b6317d41f885810b622eca3c9cd87046e08cc65d8c9f026613242608a850f2627f415e8c9918e2272471283fd005e007c1d4892d145a04f410283bf18ad1e4e53f8a8b19961e4a64fccbb1b0e13242608c9e9b270e643ab8205067e1adc1734c9f993e0af46c94c9f8266364c1538c9f13fe36762e98b26993f04cc6cb8a810ba617b43ac87630d5a1b3c64f833f06ed365e09990cd1b01364e63883fd076e0ea42a981f31b1b04cc8668cf2965731c459584471d7532ee1f8822b0b0204cc5d985bb1975361e26a84c89b0306f43164c71886231c26bcc46d02ea13326b2c3590bfe18642608d5d8b8e2bd26aac6b30d6a1c1c2fd85b708e934d61b38d278bce1862692d06908e932462c08c90906320c423b47f788ba1fda691c5811e61348627390e89a2716043954d1182ee3fa2566cacd0c31343e1648365065d342e739832f035205da40dc0251035341e7938d03858e465a680c5a50c2933ee048808f04ae42e42ac8bb899eb3a7c81d4cf3991617ba64ec9fd037a3272677c7810a2d33ae08b8134904700944114803804a200a66dc5d71e6132ee2fa874f17663a5c381853f197533567118a608b6316c47984cd38b7e0b4a668c5df068a181a666d1110971332e19f8345227a2722661c1a7023a05da593c5ef0eb21ab43808b26997b16fc2394cbb8b7a0b5c23a8cb183e60eec2a94ca1a32e17c264fd0372271327619f836713921abe35790dc99330d4c89e4c9789da296a64ac1bd030d324e418847498cf319c5794c918a822eca645d19d0eb132160998c84981b27cc4f2845d181932160de90dd20e20dfa640c6190b8e44e2316c62d06fd309e22e8c2698ff3a5c38b4c7d825e3caa638c43d0b59318e2fa82c71c7931861e6855c98b307842a94c29826640ea067c0cf0065309e0998c258bae18ba609ca4113ba293451b8eab0bae18b631686ca982304cc5e34c0d826611cc38486cf0d6a3aac86e899297ef1c2435a90dc8f271e4c5324bf583f6154a5f2ce9705a92f760cf80d8978f1d3c74b90dc829f017c0a74bb38bea41aa409c02510252ebe0998ba31d3e11da5d1c1bd03012de609981bd0a3e3dec0c04b2f826606f46244b2d822e04f2595cf9d0b592ca60cf81cc964f41a42394b1d8266219a58dc5f30ba63cc258ccf2f0be11d560de8754962f06548044b1381d24502588c08f22452c2e07782b29613066c7354351850e0d42313c0e90c4d0f260cf83c8960f065c8904b05885a4292581c295212d2bf6143822c8ee303b43b8476d81d61db23b5c4250ed51d9614487648ebb018c3ae47d983d21f621e5c1ab07952bee0d5869495f3047489b4af783623c0a57ac3391cf52bc60d5901495df15cc7484aed803a007c574c24101ae0ff2573c5590c3d2b7606180c5048200c41fe4acf88860a7406c4acd8b8e0cba565c48d02520b62546c1df0435216e164830a90ab40f4711480786ba44923f9c29304311f6617782168f9f077c10b47c981ee02aa3e3c2451f6d187e7c4861e8f57076488c46378c6e42ec675479b8bc2175c2ee8a888f2f0cd412e8e7e8f2704cc81a478d83aa0a2c105478589aa1b3623284cc8cef174c3c6465d86e20ce419a44f583ce3a32275cd3504422ca2226c0f901110f2e21d84c70a190f2686a817685ff0274033830705fe3b142e783b70065080e11d827083bb170c2e48ec502930a4c10a41119cde071a06fc0fb0111010e2ac9132804b034405f806703ba0094021811107ca336c22c8067008601a401281dd01be080c0888cb307ca336c2d58cbf0442052466e852b194605943cb414980ce04441f18cd315ba137429b811100ce0f8c6698add09ba46ec33b411180ce019458a4043804a052402181dd228e2f9408841498086457c0338065004a077406f8149160a0194012806716222bbc5654149a2be019c1f291471942019c0bf8aef1765010e01281dd01be010c0a48ae70a4e14cc03383c90796062c0c78191192a0c8c66643cb80ce32940cb819d19220c8c64e43c98072149c299806700d2016c1e48c97194a3fb42d5842b1746326404780dd044209fc3208635025a01da1e4c16522a105260338065004a3fb4565806700ca0094021853316222c12021c0250292019c03281dd0222010c2a88b068087019c012806502922c4c10181dd02222b7406f8e89161603bc20f80691612016c02181d5043a1e5c3e787870f8609fc1e683c90bae44fc10685eb0d021d5c3b086210e16196408681690322126a0a4c1dd004a044456e80670406037c09483e5029232848ae802503ba019c1f2820307963a2465e43cb804a019c0ee83e500d24534658414995ba1972088c06715e20f8c1f28cd0804b07740358149022200941f183e5089a13ac1e58b010a5213d457d43cb89d6052410181dd004a) (ReplayFast.packedGroup 6 0x11c420890838de21c1283dc5850b0224ea83cc5850b022582839c45f1c6d41c600e8031078941ae2cd85088b673cc42d990c0a0d3263458c4edb8bea3b6a804d00b0d6a402416950618b0216144bf50578bee17d451d49a78bb217544d35045858e1764173503d85560dda3d0c0250f4140de016846f1f1940d680b832ea06333146b98b611b52347463a8dcc938f174c2ec85d5138d40760ab8308a0370cc4199809b202d406604c809b0665405e16782d100653fa619983310136171c7f44d5d9aba3f2a80ac5f70bea29d2808c5f70bea26e2805c76320ad40262dc85b51e613fb614882409fd30d6474c8333053a185a577c32f15de173a7e5c3590c313ede1d483fc9f1b0b3c2a385ce931b16042c2898c9f1338bc5334f7b8a82162483990989edb16042c2898a9ecf139c4f1478387e62ba2303c7830c0d3d960fa82d29eab13b48ba4f2b8252438a785c4e70ced3c0e0f281fc9dbf0b1c30391950ef53b6e2f985f714ed3afe164836706613aee1648367065d3ae60fa84169d3f1cac364837e9c4f0cfc7134e13825a0b62702c4e71d851c5e24c870d0e2d2f965f285af0b72438a5bece051c260f8c5be4e91825239ee64585f0993319b43398e970bf616e416a4bd3836e2f4a357c12d036e1aba0f7c1ef1e26326480285c708023c4c1d483b7005e10f421880d502ee16c473d8e72993307bc789843d0862326482680d5080200bc06b833b18ae0ea41db8e7a993307bc64c4e8d937627c41a28a789d1303d42d64e7f89da138c52e4e7b8aa609742d64c618592318408b83349cd70cd4198829b0481298e2ea85d714c5399e06a81769c37172c19741ef9c3607bc71ec4d72211386e70d81ee97cb3cc43a785b517c938ce050894c9c37375c4af4df785920d8c1974dd789ae13226ddc1bd21f536b626b846500b201542464da19d7e05b48304c5998b209026cecf13080210c421e904d0b61365e1538d939d7217b26c6c5871acb0a9c2d64d11854e31c265dc2c9066d32462308a3895d3277c76d8c9e83df324465d81ef15d20cec789840101aa4014638802f076e0ea42e381770f2e154a687c5fd02ee0cd2681c45f1997117452c4cbb83de0d647b3861a98b3151c62c4c9f8b12176c3024c9d858e46c2523cc711e2504c60988a46992307bc6488c998b621002648c1ef06763c4c20080d701aa10c421e802f076e0ea48268c570aa609746384c8181e602a2630c2c9066a343c0bb4c5782ee315a574c5b115d2100a62bcd11066530965cb8495173d304e115906e981b139c3024bb3879a2eca5fbc17306d613342e28618976717bc3af87330ab92ebe16385e30c452de62a0858918c12c9e5fb903a949703fc7f982c28de7340c715437b9d2641120f7c37b03de1bcc4afc5b1164d1bce19c8d6483df07bc1bd86f312c2293c2c28b1b14991bce0f7837b07e217d452586f30b061cac3a987590e76277c7938a488de717d4379895e949717d45288a4b0b0217547988a509657014405646f38b0224fa20bc2c705a507be1bd83f103de2c744c58a8b0b0a02842f9876f0de6105c1df8a2c933b0ed488e4939a35e17ea0f7c1ef06f616c449c83fc927f1d4c39d89de927304cc2fa83f11272160c2fd876f0ea61ad4379873b21ba028420b83bf15d241bc4d189df133924e609985f507e224fc2c085fb0ea61ad439d90dd13be2ba48378938927f04cc2fa85810bf61ad486e893f20de2ba2593cae907f92bb62fa8b268b6300c400f85b095d3035c06289be93bf15042c485668f27028420b41ef86f61e4c0f7484d909a17ea4edc33905920d4c19849bf858631c24d2ce3904b11e4e016802f15d119ee050876f0de6105a0f7caed03de00c42d8c3b7075219ea0f7c3fd1cce07bc2b5c1e10a3b0f142a9437b8ad60cec28e85b1159a34d46b2833f161e304c2fa879313be290c2c0837b0bf51e4e3c985f513b621862c085d51e611e4e2fa833b0b0217ec71386b506f60a9c4d28271058e21821d6c1bd075916c62b5833b0a3a1e4c2d88a4f149a27742e985ef0ec60dec6c38a408b6317d42b5833b0a3a1e4c2d889df0b0217ec1bd8d87148516c62fa85b10b021cac3ac8f2713c116c66c385f5137e16042fd872b0eb20dec71589a486f71ad4367833b037a0dec1bf82c5054e16c416949bf8bea0b242c085fb0e560dec3ac8f27148915ae19d851d0ad62b346b28b0f137e04cc5238c9d14fd26fe28e89be921b16042fd456b8ad624346c38b1d14fd2c9e2e98d22963b04cc523490d9b0e2432523d0cd164d24362fa856b07e204cc4868a830b0217ec3a986b50e760b542de85670b1229f2486c1331b3a243251fc581178d243609985f50b0217ec35a82d50b7e309452f456b8a3a15ac19d8793121a27f44ff81331b3924360de890d151617cc09986af13920b24739837b02da17ec5d7840b16f115ae19d851d0ad61e4e15e8c7104e209d40288ef1018603dc2d1904c8ad717d428e87930ad61604099876f0e0e40ec4f346af868a1aba1bdc6730d9e06f419d8e73065e05b419f904106f6027c1538274937f16042fa833b0bf604cc35a82d905aa07cc16282771ce6027c0b68b1c8f2716042fa833b037a17ec09986cf0ce62e8c0c3816d013e0ccc13a833f0f2515ae2fa81330ad5243619d8d97054e16c46c64793854e0dea2b5c5810ad5)))) (q (q (q (ReplayFast.packedGroup 6 0x17fc26b8c290fd1124640d84df0bce01ac034806708ba124465787c51c7a1f023e2c06b00ce01a465785e70fde08143e2485f8ab219da41cc81b10be139c2718838a00b1ed427387a6984304d40e481b9025a3082786c87509ce210277ccf291d813aa66b684951ae938fe59f855916b5386e01d90ab201d382e2ca90629a570cec82a4ae195c2154a66bd0530476386a585c28316150d460ca835098fb137470542038676080a589c4d71c7d270e030917e896317dc25849b980be3be24d9c18f20451fee2ac90a71e1a083a3fcc3e7007a01e23a6c16316260f94734874d0022000c80f478180963aca15dc5170f023aa215ac2bb056a0362296c7f909b226a444c89c9200a14b438789b9243a31f23fcd0050a5a1c3c80889c9113226cc2eb85ff06720cec4c9893b036e3cc40968cf304a218b2387c4d5242d04de02b8e81026d14b62d289b308aa1fec3fc845713921c3c293852d0c360cfc1b089931c5e13243b1893b0d9e40f447c470f9366401444c89c90bae1c3c280853709aa13644dc8c7d13511c3e4cf9005113211544d989c90bae111c0ad92250c36137427d89c307be26e41e684611a56335c24c81630e1e1b8c1f6522588ae226422a87fb0ff20cfc1b089931c5e1d8c36781b706f1488e1e68ddca43b175c4d9507b80ae0f12775c1011dd5401691181b30ff61fe44d9907b0c32401419f921d1326417c4e4507ba0f6272290ec1c506c141ee90e89b30bae13ec8088f31099241ea911d223132648744e189c9099224ec0d98ec10ec61b3c79b88f8a4470d640e181c50ff61fe491184ff0a56183406c82b90b59488e0e181c50ff61fe4404861aa44304b487148098b36202290fc59b01b1487626c8899136626a4097903b0e0e1d8471789c8a43713fc8025219852e42521b0c36106be036290bc4fb0a7148560de8518a42731bc5b08161198948462c48df09bdf37bc24a8ddca41f0bd42e7520d94ce2a0426f8a76a41703c405440cf8192033a3cdc5d30f35482622f84749bcb379460384091ba9481e2a38c2aa40b0afc8e24ef389ce3bca901c2fb0b9d45ae2cc91fb0b593c462ea8f10a2cf459c592916b15e50fae03a83eaa4030f3453451ff8782119c2464d41889e35026a2c6031a8947be2c2874ea1df026404d83349c0f47cc2d64dc19c0e37d26cacd9121de34e269dc09d23dd2fc60d8833097c32f846ca8bf90496350a5f0cbe1048a093c5f84be197c2091c69d4d5f9abe30741278dc0a347468c1f74e09817a03241614e079c0e180c70451fd8b620ff28f9c0d723e547ee14882970af144660609118a3f33534603824f1b512ff66cf8bfd049e3512773c0d31dcd47de2c28b1aa3eb169c83151f3818a0b0a8dac0c301ae46d2815c02d205547c652c83f314c947be1d48032a3db0ea463883faa3d710042a283a90aa530ae00e80310a392c5658a8c4915fe058c6154ca38b620fea598c2bd04f12c565988b1502ca328a598c15f02c22cc28f4c3272339382e2138e0aa3cf276c18d51e5863645ca117c565045d478e1da83faa3c312342e285cd08d238a40ef900d861e403418551df9cfe29642738a6ea3bb0aac49051db8efa24228c6cb611b5208846b9479b8f3646328ecc4a70a79475e14f8214a3ab0a8c2d14451892a11426dbc0f5238936c61fc906296a72d4c6d883e31b6d474e6e68def0c0637c2665d0a309a132466488ccb14791eee012877d0f7547466628b611b5235cc3a58d1ca39f156449551cd9212113c4944d3d8b02293a59cc58504b51df63be8b391a7a34ca8e5c1f50449472618791c78242173a8e2d1b10b59470e4e38f30a3830b2c8e051b1818603142d14983930625ec26f89708efb46c43be51c1859a00ca8dfc43508b146f601287baa37701848df51b9889e147a8dbcd731a9a087c5b051b588b216b2847c581211d46c6111821d167d217e42f885309be211a462c46109da3ad245fcdcd1b520dd468e48bd917a231427688be969b232c26f88c28efb358c69e8b4c8d731ae43be51ab8232046c2e751a9859a0c2a753cea719a13a161028e84a33b17a42e7519983b22c5a8cbc929040a29f28cac31f2039463e2f68f2714c53f9e1aa8fe6932327444c88147113946362ed8a60a2fb0c7c1845179818603041b851759a7235442b28d48a11b115422b908ca2c70d9c892515f8be617d4527515d868a0dda8aac5dd1c6945461b4859d0c2d444627f861a9923117c64845698a8215a287dd0fb1c5d12de2b39111096d453e27689689b4313b43ac87570e2a38c46d084b4a1f71d643ab87610e021c2c39490faa29b06fc0a38c9aa28f182452c514581de0a0c7694c9d8bb23272827d0cb08e910468278410a15f02ec38f84f08e7f0b1c2f2873e9d4b42bc7114cbd8e9e3a943818cbc997f058465f496789c6259a753cea7082d22f627184e711793d9e2718f66a28317dc2fa8976a26f08142af513388761422891d1110acd44862278ef2a23b0ecc1ec503f8bae40fa88cc0d508b144360908158a1f740ec24d815f0a31435621d8f12a19b05b48395059a0b23a0a6a0c1f505563502860c2f1065d42ee2ed8a0ea06f00c481b477b8e561dec3024fe986b23fa2852c5f30bea2a2a851c43b07f9427e1df8e82a13707847f6509989ba1862174c2c705d1425e2e38616a11f117c1f983bf089e) (ReplayFast.packedGroup 6 0x20be5e781791779206e0be8ce2902343b406c47e380761f8a406c03b00f120165b081631989200610c821505f23b121d1c43b07451ff62eb85eb1d7a3d923fac43b224d1fbe25681768fdb3d4415647e985023ba23f1c22300ed1f5626c91088f8b00dc03c47c388623eda3e0c3f109951ede05088908f6b06bc0ad47af812602445dd415f82be2e423d6c09304fa091476a47a99ada0b846e3400d801a004c3bc47a78f4e27dc0dc88a48f4f06f40db88d28f4b077485a85528f3f0ea4851479d885e164a3cac4d509f613323c7c2a104311e2e073917700f5146626f85188dbf172426684d1076e428a36cc43b07f51b3663885970aed1916399877e8c470cf47a9460980b234ea2adc06720360474019455780ba1912272cec5042d124e3ec83d9223a00c417c8216892303f403281b11f21118e04d829901b1112e21283a107a10d3608e8afa83a3066c7e641bf8a4e46fa0dac0f708623bc400f83fa8277150c2bc40cd8b2a15e202dc4d70d9900fe38086de802f124409d803f1036005c0a384a905b6033405f81cf06321e7c0de8d1c807f005c09d84a9007e01a41ac805b1ae60b846e6413b8952005c16d806706363312068c33f213101f6073807a802f005c26e807c802f00fc00b8fcb007e034440d813b037e30b43f1413b80fa02fc06681cf01a204ec24a831f22a504ee05f80cd039e019c18f8c9a81a3034401f407d807e01f4068cc2d0f3901f601f8c530aae206a01fc4a9007d016e16d831a807f466c06880cd0a1e206c035806900ce00fc2f9805b0ba63c9c3ab8e3100fa139c304916f1c2a363c66e8c8f069a0a2c249885f021206640b0814b02263f5203ed19b019a02fc03380650f4e072458a405b807e466c06880cd0a1e210440d806709ce45bc66e855b191d00fe8cd88471036019c03287b5162a06cc43a8e2f0eb21d843808729228620dc40f88390a31005e03e8017101a04ec01f85e70ffa206c06680bf00ce016a01fc07d002e00fc06880cd0a1e203440d80bf0f5e073c0df831f1a3d04ee00b8840807f005c01f884080b71ebc0e78319229900fe00b881b1e1a179c03e8865062e1ff440d806b007e469c0e88d16807f01a40338495235a32b200bc07d002e201403e80170f3e04ec40d85d109ce20442f387e306320b1c7959190802f04ec40d8017007e1ea426f87a6807f04ec00b803f0ba2206c2f787630d9e01f406680bf00d2019c03281bf1d5e073c1bf8319164a33fc64d82210f6d00fe2f38838802f01f403380650042005c01f84d7027a074402d84a51629016e58e87a4807f00fc0de881a807f04ec03e85d1103617bc3b186cf06fe1d84394851f01de016c1bc8281033a10842e284dd0eb219ac82186410c6a13340b6802500ca07448208ba3025a00fc207807915223cc20a0c10908c6126a09dc07d028204ec30080bf019a073c068806700ca143c0da8319198e45845b141b58276033403e806900421ddc19f91948283206c03e85d10f3e17bc3b08729242904ee03e813b02820c640da91910f4d06d609d81410ba204a464187ec8283179c423413b80fa02fc06681cf10361744068806b00d2019c032813b0bce21ac408850f0f2a1ed40df8025194a34246968b330c5a05041e781610442039c70d8e7a8277174440d807d0bde1d8439480bf019a073c09d92150f3d04ee18c8021002e04d48b4407d9036208c03e81b50276112c42388530f6a1184717903f0eae05b43858e8f13b62002225c13b01a203340da850f00fa206c41184e50952112a272c4e50aaf38bc3b087291d8513962e387a90eee40fc19f816d221d112e03580691b1e385442f883c869b01a40338d8f05c23372104c57507f904ee71e80d1019a06d4287807d1036208c104806b00d2019c0328021002e04ec2528d8f19ba2dfc70a8c8f02c2217c3d642098ba2211c41b845d21f61ed20dac07d1046206c0da860d0ba2179c2f787610e52145c22382090de6413401287d503ea46f2104c44f0fcd06d606680211aba05dc6ae85e700fa206c41185d1095a442426b84c10bde1d643b086ad0e021ca42ab8517036a0d3427487ec836b14640da8208869b005c05f8ef11d0610342028c188413145c28c80ed002e02fc778806900ca13943f48ec321ba05fc22586f317d6270c572407d904601f41a682088aaf179c3fa910909ae20bc274c13321b913963c78e3d0f1512460128816869b179c2e885ef0eb21c041a684910f82051c3d044918fda1e9c1d2c2c724410d362e380cd004205dc57a42098412208c2e8881b019a02fc03480650042005c3e19005026a072409681b915d633cc10f8c3e8413208c40d8e2f0eb21c042738839041240ec71e883680fb01f440d90051036033405f80670042005c6104209825a401203ec8230ba2179c03e87ed058e45b486182ea80fb179c300881b1046174427484df09ca01f43fa884b058e38bc86287590eae1ab435b82eb0412117471e882e84130dcc104828b0e16009424e8623074a0f4c36c86c106990826145806700ca2a3c169834d043e075464686be80fb206c27488230c020dcc2e8806700ca12442f787570ec21adc3858729093a0f343e282c705d643142ab82050412327454790e3069a00e435f863900fa01ec0b280e90a3d1f162e885e70bde1d5c385849d079a1f9a3e0c5e70672)) (q (ReplayFast.packedGroup 6 0x48d60498e02a467034c85652318fc62e22917ce2501262e322d4c5a9171d48b607485568ee7394c564402383ce2e340ef8b89006200a4011912d172e12545cf8b9d0886397c30981b10ee63ebc8b6810486030a041478b8f1742040c21b8f7883bb077420f829301d20c04916803b007a2e242a88b948603018c31c90b9042a08645c681e906020c1c2e78b9322de06740ca8b9f15e22e12916c3e5245641020acc21b005a0562915c293216a086489b8b88a45314a408252279ca6489600e8214a44316945cd521d8b4e2e3a007c19900be0b848b286d71e2e1a0c0078210a2cb002400591649ceb03bc13d829f05362e2c5c68f911faa2e248b88e751c75043e1088653021d486613982450446238290bd1ad0381482e79086c305b640928e3c18d031e3d6e5c1830117253af608f91c68ee7040c5cd916101b603ec5648103173603fc5c387731716030c7ad8b971d7a08527adc0ff170e03ec5648163031a024c02e81031736036c06280c107ca1d3424a880d173e18d431f86390c821bf48b7828917262e843098f5b0a1d47267318b968ee7024c0b1818d050a087c801877323420b6c210842317222e4c5cf8ba1237b0e1c57b51ad82c642625bdc27d16f5469e24a90989ca310847284ce38362184c2ba8ce30a21467e00c80bd1ca5466e03280fb01b146461f28b9b0a4e2e728bfc18f050219028b7c093050e1b5a7c0c27f050a2e3c7c08b8ca2db10dc30985270a1d45a68439161883e10748a6cee9172d44de10f8b9105ee2e2a83bc3ab20ed448e03487e300ee2e2401a81df007a00cc1d58b94a22f2e4417b8b82a21f04740ab50fb8b4e2e82877c18d031643b65c190d995f22e12868d131211542de13d827d04fe2e3485b8b8aa1430f848988b949dab031421e8b990116422a469d02300c62e3c0778223007601ec31a8eed11a62e2c13f81d51ea6082c5d082db088610f45cf8b99214232a60cd819719522e0a469d023171e03bc111803b00f618f435486350da6106c8628ba1088610f45cf8b99012a112c24a8b8311a62be41808b851726065476a50c5971e088c077828321720abc861c245171942ee07c90871592408c111803b208142ae1c38b90a13305745c14ebd818a3af2248c42b09222e7a840c32b171941560d19066a08303a403d503f81de114a811c3e507c22b247e18b949f6b0a7421e857507fa3c4c01884c10992090271dc2451f691a6617b8b908563159413e809320ea091434c8ef50d8a1a8c3218e3b06920ac280fc289222d40461788b90a01f024c8cf5005971a0cac5c24c3380b206240c8818f031a062c5cf8b9317062e1421a852700ce026408e850f0a123bfc30884c505fa07946194fd5843a08845c48ac91f9b3e447e28b9a9f233d4c7c3cf1f15913d4e077828d04423cae1f288648923109420f8b99173602742484f0d8ac61632774ce631731380e85c8b8c99533bfc5c24c33875600ca5d4c18902b52e962ac839f085a0f5a5bdc24504592dbe5bd8b6f07ca380a5bdc3e107c62dea40dc81b186523f619d88fc848f091c12582451751091e5d28247195122ee09988ba911704b4099888a98f3422c63c4c879dd2321c2048b9a9dd310342028b989dab0a042ab4c2b83d630aa761c4411f423af601883d89a27024c6894eaf885e190274fc04f02793a3e16d87649d17015c09e4e77a17242d413b4e3b85124202008c01107a123f673981a9065d21ee47e887a9c37172c2b9865c91fb06e40db88fc90f721f40de887a9b9b161412c449988c212626d9c5dd2175363e25e87f49a5b028409981869083027404d809906660cdc2fe85cd09a118de31b88409a3f04b45f244b387e6160489184b29a270a1c4dc4c4d8496091c6264cdf867243ba61ec0a1083130be86c8c2e97972f2c66f817d187934260de8e9e99cf0b248774ce5813602641648e72979b05f45e6483999ce20e259bc0970136339256acad5166e2b441228ad6966f091c1258b3699cb0cec13a4ce38a1e13542684cdd813602641b38cba999b027404d857c966b026c04c8b349693026c04c833b06652cd619c83328ebb1d747c38b0695ab2b5459a824f1691322e6458f268e7f16042fa846107e61cfc39c8566998f17d46894caf8676329411b9034994b00cc0ba901a993b150c017823b05a2414c7ee8e73087a05d41fd4c9b813602747ee4bf587862fd2646c23b0676080c629c277187f03d47784c3ba17207742bc4c37898e3972618cf510565076e0ea81db05a530a611d906e984318d403b4c1981d21fe25a6c1e10c11234e0ae88bd805a086a2ddc8bd169a234a25bc4b707e638ec2dd8ccc896f16041f984b697e3178c89b4aef865a2bc4577455f858e178c1028f650abe1cb435543b5876a130c2014bd186160c3c0d691c902ad2efe1ac8394977b0f9c6d94bb9888648625d1c1ab17e12cce02e80e704fa02ea3f6c7e304461fb2575c4d70bfd2b9e2eb84df1d152a4626a8176951f17f413a49f7808e482a43ac057090d20be23090d0903721d440d882e914b093c0708e7690eb05fc417486b82fe05e45dc4865885a2b9a42fc18f01da192a429c43307bd212e29a81010a6d211e423817d02f22f42423cbbf02fe339241cc839172d20de41b8b8a90832e7461d817b189120f661a817b188520e6622817b186d20de618817b187d) (ReplayFast.packedGroup 6 0x453479087211dba00bc17d8b9f0f6a15648a247b58c060cfc34c8b8b023e047400a802d00461e742b188bd171a3fec3d542fba29a00bc7eb8b9717221ed434c8b8b0ab2018408e8b85012200540ca8f211dba0cfc090811f005a0b6c17d87ab0b9e2e342a1913c917b44e412046998d3222f2919c02302b542865838b989f030f948508ac8802b005413d8ce3805a085205ad13909ea0cda00ac27b0042009c0168023171609fc1428b8f171a005405a87dd048102d65c58285171a0a2c5c9832b002a0a345d08023016a1e5e5cf86678c26338c2368510816b2e2c1428b8d051a2e842ba8b990ac60a2c5c9832b170a02e4083802f095e2c1c33386eb07ea0e84059d12d172d00565c5828d174210f45cc8441172e0e842218b9f00423e045cd8285171a09fc5c7828b172602e405a80b3020e00bc00d8027202e0cac1908b85095e2c1c33086670dd60fd42028563172a1e5c5c481d5002a00ec8098ac89f030a345d08023086e3e02918c60f0ae6173a915c19d17520bcc5c950ed8336065c876522582ae2e0a90fc03107b9480e0c88e50a33f15945c6513786e216463008590821f0a3424a8559021d0c063008b87031a0b6c06d80bd171e0a84011806d02c604145c882f117260c041ba834f0d7e18e485692309d87066402f815902c644dc8cf86350c7219340a5800921de2e847618b97083e380e8b78e02a33f05643fc8b95075601e41f2914587ba2e5a89bc03b216a2e22877c423051e1b5a86ccb93215706645c1819521b14086011815690bf15641e9407d844201f20eec39f083e018c0ac902107a6058c36e8b91170607743da8af917160bcc5c2828d1726024442f4e8f859a0484901462582b201842268b8722622e5477183e1173e1ef472843d58546019401180fb070e467c90f837085130a240ce819117262e1c855802320cd0a261f28159085a018c1448093017619043258e690c6a1b741ea8559171642d43f98b8905b600ec03d922b1706125400881d087ab024c144842d00c605647908edd0c961b741f280230c4a0f545c1922b17163a3c0ad422f851208ba771d0d1173210ec04e80231dc62e3c07d8f790b4e2e2c2ac8ba09dc7091478f8b89043a2e2c1dac089010e030c9124245889a2e1c8778ee3216e0a9c2268b8721a22e6420f815900c601940f982451da62e341da8ba10ab242c685c8b8a876b030c21d857523620ed430690b104821eb619d8278848b10ec04e841f02b2018c01180d9048a2e2c2ac8ba11cbe0a745c98b8d06ea1eb2122c02308c60a845c68ba1012609148a24ed3812609147694ee39e3e2e22436cedd0f551e164368b988ecf43ec5c7415981d203b40ac402380462e5c3c28b9b01aa0f6473183a70313422c5cc40238f0a2e6c0118b8b00c206243b38b83035a069c0d781a117262e145cf8b87051602440768ee315920f9472847678f0a2e6c20f8023171606243b38b8701da48cc24a8b9f036206ac5c98b8520fa0a2c17080911372058c89b52338f0a2e6c3b38b87083e03b43a691368ecf1e145cd841f00462e2c226819f034a068c5648b85173e2e4c07484950ecd3abe2158eaf172d1e163c2913795923b8e06080888f0b008c5c5806103121e145c981a3035206c47718b87170a2e7c0728091226e2e5c75785ab0a162e3c5ca827f044200f47684eaf885e109c5d08eaf173144de3c28b9303522e1404881b1173e06b45c18ee300462e2c0c4842b092a46ec91347858f0a489a757c3af22591e163c28b8303422e1c07281a7170a02440d78b9f00462e2c110802317160a2c03081890b4a1db45d08eaf0d411e1689b8785243b16945d0513780462e2c89b8221244d44de0118b8b03124684777c0e7244d3b8e0d181ad170e058c5c147c787b62e52249c0eb01ce05665c3844d1591008e01180d302b22e420a6d0ad1711008e90e80c1003a394c0a68023170505365c381a3033e07a40f3833680472b2424980e502c63b8c5d0921d03be079c5c48b8d007601dc31a863d0c9a1aa401187c71725008e0c481a9004641f40a64ee395924534771803b24662e22771c163092648e407281891dde01dc0048ee29ddf1e1402e84930312039491c8eef1da22e1414781a91725124e06991371592124c3c28ba1215a48ea91ec0eb244f16ac5c751378182034c91344938312034c56490ad217208645c4923b171a0b6c11191371742024c1448b8f17062e4417885ab09262e6c5c3916101d2067c83e89b8a43b034c10a47c78f8e487291dcb89044648723c2cb9d0f0a48ec5c3478581a6058c5c18b910f0a05645c5478581aa45340b18b8301ca062402e81ad17260a3c0d38b85012202ec38f8f210e4206bc5cf8603247a1e742b18b9f170a062406a84a9094e144c3c284f3095e3c4c5cc524189b2123291ec559247d48ee8a681a1033e06940d18b83170a2e7c5c9923b171648f406a8767092a48fe1ef8b9682b30bdc0ac514d885a10a48a6523b82c62e1c02f923b247b039c0749237171d0f5624a83d4a477068c5c9828f034a2e7c301842f033e2e14048818901a602ec360821921720b6c1a88b8ca4730b6c06982188927034c24982db043148de2d58b9a89272b240728b9301aa48cc5c48223171e2e442d38ba1246e124c5cb523783120a3c2169237092a2e7c0d58b8520fa02444dc5237829e))) (q (q (ReplayFast.packedGroup 6 0x1b741148113171e3f5417980431592004c00283d7028e3b42089c085170602ec5c5822917220b845c984b1172e10b40c980150122017c7908721022615640118628845312c45cb842d010a2e0c0c980150122017c32586dd1e423b7405d8b8b0ab2041c4dc867f04223f5400981d5171e0f4c5c48075024f3e64564411389622e5c21680bb17161564042816d1706064c048805f002a041c54a82db059a049c22d86651e42192c4dc8f170cfe3b7436e84971faa084400981d502260f4c3458075045119962588b97010a2e0c0838021004e008c06d815901b22e6c21a8431173e2c245cc40bb805a02ec0a4c49302922e3a05dc16d0cca00b46718299053e0a4c5c68b93171e02ec34c466589622e5c0428b830042009c0168023083610b4215841f17422e7c5cd82a11dd63e4c10d80d9059a03f40938ac908da0c047cf434b89622e5c0428b830122064c08380151e2e2e7424a8b9f00be3c8436189b30cca0d2a34cc4b1172e02145c180910326041c00a8f17173a12545cf805f1e421b0c7e489b30ccb0dcc7d98b868cc70a5414d8b8f171a124c110900e8cc302145c18021004e008c7f2810317263de41708b8a8ca7101488d8b98896300bc1ee407b896201ea2b9c22100fa12c6002820a86a3194c3d541bb9e2e02ee16d82168167199436186970cc21a0c0ec82e115fa082c1558fc8810b00bc0428ba1016602ec0428ba105422e2c0dd829d171a006c0618297171e0b7476b82db2465073e0e78b8685bb08843b941bb817602145d082a11716018408e8b85053a2e340ec8297171e124c0dd80d701220054083802f0d021a0c77a865f0dae08c40b784250ac60b72042c0bb010a2e3c08e82950522047c19b42dd895a100c5cc4085810a2e2c5c882f72465021605d80c300360b741108fd5159202145cb42f3892615643c48fcd17110b7601782dd084610b45cd8e45172d0b7624981bb023a2e1404880150176035c017802307b22e5c2ac8ffb0cfd06ee05d80d7018604745c28015005e008401380af032e062c0ca8b9f170e2e4c72f844d16060a7c5d08ac9171e2e2c11083d9172e21947a99191237e2e6a05dc02f05ba0bcc1a88ba10176009c010802305ba036406d81bb17261a645c5811d170a00542ac842d0ae62e1c0c584b08ae7036c226908707eb408c4328ac886a302ec01181bb17261a645c5811d0242047c00a83510cc6158c1fa85cf0ae6386c5c682db03b23b5c3408ef504610fd61a882dd0046047408f812103762e4c33186a7173202ec013802101b2036c5c28015020e0c141fa837106e63a4c5c782b30d46197c58387968d4f15c42ba83f50b9d198e1a882dd037647545c944b1812219fc16d8f5e86a3009c010802305ba036406d81bb17261a645c58061023a2e140488121023e0054083802f0c1e184c2e78b9f032e1a9c5cc842706a102ee16e802f01760bce1ec8b968177009c010802305ba036406d81bb17261a645c58061023a2e140488015020e00bc2588ba10ab23f542168b8f23362c0c0818ac9170e2e6c0c58b9101763c8431382f3070e198c3908b9922f205bc30084ad0b26158c20144b1804e1a645c582dd0042008c06c81bb172612c45c686c10b46169c2d28575171e2e6c5cc822121a22b22360c11f024200b430792310b9e090419082bf0a9e09e2258c02f023a047c09082dd004e008401180d90d322e2c37480db03762e4c0308b8501220054083822b07ea173c2588613173e065c05d8663160e2e64353c57107f912c6011865d05e62e421fac60f060a19721a8c0bb0cc62c1a171c43b17310b7616e815917360b8c7778ac885c705645cd844d247a2e1a16ec1bb17260b745c882f317510b7620d86991716018408e8b850122005405d8f210cc61c8416e8ba105c610e421d8b970ab23c340f742e3823a2e14048801508361a645c580610176198c16e8ba10dae3c3c062810700362e645838b9f087e10d45cb8b9b0ab23da43b942dd820e0b8a0ddc11d170a041c0dd86a70cc60b74171c443087a42845cf42dd804e008401180d90d4e198c0dd82fb023a2e140ca86991716041c01786e90f3a0b745cc87451cc212b40b742dd805e06ec3ce912d172e0bec08e8b85012200540ca86991716018408f8121004e008401180d90dd2192c3758f210d2e1a9c3608663067e041c01683a107ea22f42d18b8d0c0218340ec835115fa173c58b816f05c60b7429f858309610fd603080230ac60fd425687b50b9e15cc38f47b58c1a14423cec1bb05f604745c28699171600bc01380210046036437486a70cc6041c5cf90a1170a0ff43a2c0610ac615d438fd19917191ba638f86e9173d1c7e011912d172e107c5cd871f084a2e6238fc4572146165428746a783760bec08e8b85032a1a645c580610122005405d9161005e06ec08e8b85032a024400a86991716018417d80bb004e0084011841b01b21ba45cf86a71736421c7c980fd170e2e3c7dd8ac88dd310ac05942fb8042009c01180db02b2036421b8b9a837704745c28195067e1a645c5811f002a0084013802d00462e8417d80db02b203645cd8433086a10c45cb8b9f1732156430184af03761d14374879d0ed6158c45e8b8c837705645cd8435173e10c45cc84af01621c7c2798513037639b45c342fb974204745c28091002a065434c8b8b00c2) (ReplayFast.packedGroup 6 0x2e2c2588b9704022e4c009829505360a8c5c78b8d1742024c0ec85591faa44fa009c01301760b745d04013810a2e0c0dd8b8b00262e440a382db04022e4c2588b97173a02cc5cf805f002a008c36b864b0c721b14037812703a22e3c8de8387226e2e820e8c78904420742093c1bb1716010c5c28015201e4202037c2db0046156410283cd174201fc8b691bd15922e6c1228b8e802708045c984b1172e02145c18b9d03762e2c0598b9f00be00540838021004e008c0938ba1017645b41148e5f0c8626e40098b9b0b4e0f3c082806f0c4908062588b97010a2e0c0dd8b8b00be005408382e1024e2e8405d86d70c8626e431c868300260f341e7806f0f1a01ec0e8cf87171101be0dd8b8b010a2e0c02f810700360804310806f0225004e0428b83002a041c4dc805f0dae1a0c78781bb171612c45cb867f0422004c0ea83d3171201d47c3412783a206ec5c580b3173e010c5c284b1172e02145c1805f002a00842ac82dd0dae19fc78786831faa08445c7801303aa3e941e98b8917360f9409342dd89622e5c0dd82dd171507460dd8b8b09622e5c0e88093171a0a745d082dd8ab2095a0e8c1d1171e030c0dd8b8b010a2e0c02f801500361b5c34182fb17420a745c682dd1dad0bee2588b97002a15647ea820e83a306ec5c584b1172e02145c1805f002a0a5c1488ba1171a15640498ed90f5506ee0598b9f19c60a645c682a11742024c00a8293171e124c0428b8300be0a7c5c981990c961bac17986410cea3c8436180d7020e00b401181d1170e0dd40dd81990a12144428986010382051c1a742f380862e142588b97095a131c3b58b9883a3338c14c8b8d012600541498b8f092602145c1805f053e2e4c0cc864b0dd60a845d080d701662e7c0218b8509622e5c5ce852903a239745cc84ad0ed508a622186131f5d074621d8c3682bf10ec0a4c4c707f5049601080270046036c0ac80d9086a2e6a059c0b31716049414f8ce2824b02cc5c5802d02922e4c09284b1172e041c0428b8302be074432880b31716066c24a8043170a048c02f8015005a3c5c8b78b8d053202ec10d8ba1061a179c3018848824b12c45cb8107010a2e0c0af81d10ca202cc5c5819b00be380c0218b85024a124c5c782931001057e0598b8b05b600b410b40b3810a2e0c05982e105e62e4a059c0b3171e12c45cb815f1742156411480851706066c24a8015020e19948b28f1685e702cc5c782db17220e1c18e422989622e5c0428b83020e0a4414a8b8d17260b841a881d082bf02cc5c780851706066c2588b97092a00540838023052e0bec05d8f1702be0b845c38b930716419a05dc043170a00bc05d415f81662e3c14b82fb010a2e0c0cd84b1172e125400a81071dfa3c5c0b1815f05b60b8456483d5172502ce00d80b30227021c564410f8ab23f5400640b3892602145c1819b09622e5c24a8043170a00540178221001a15645d080b30177024c04a8b8d173210f42ba8175080502ce0428b83002a066c5c884b1172e12540838efd1e2e058c16d82e1170e3dac5c9400da06600341eb40438166010c5d080bb171602145c18193012212c45cb8015020e00840138023052e0bec08780d9233603fc0818ac9170e2e6c0b1841f172211444dc8b9f05b60b848de8b92821f010c5d080851706064c04884b1172e017c00a841b087a110c21b864b17322e7c5cd86dd021d02ce0218ba1010a2e0c0c9809109622e5c02f8015171e124c114864b0dba02cc21e8443086e2e645cf8b9b021f0e8424a8f8107a102ce5c78493010a2e0c0c980150122017c114864b0e4602ec5c5810f17220b845c982db0166010c5d0816d005e006c010802700460bcc5cf834b022612c45cb8085170612540c9802f0c0213dc25684af07f62e621a5c4b1172e02145c1802302da010c5d08b8f0166043c16d80bb17160b845c98b9105e62e7c24a8027004203642498193002a024402f82290c961c8c321865f020e00bc1a5860109ee12b42578b990aea100a1a5d1b10aea4282179c02700420364017801b22522bdc1c090170cce0cd2114c085170602ec5c5810f05c22e4c16d8b8f0166010c5d0816d09622e5c017801b0042009c011841b0856109406c8b9f1732184c89485750227405c32e410f971e02cc05d8b8b09622e5c0428b830042009c011810f1726044c20d841f092203648438ac90e962e1a089cb8f021e2e4c2498043174202ec5c580851706064c048816d09622e5c02f8015020e008401380231e423c5c76e8495173e2e742218e5f0c2644a48b68faf0cce2e6c0828b8d1dc61eaa087c0b3092602ec5c5834b09622e5c0428b830042009c011841b083e03645cd80fd210e2b2463a8b868167124c0218ba101762e2c0428b83032612c45cb8015020e00bc01180d705460a745c98b8d05c202cc34c816f085610942568b9f1732100c2d08510808702ec5c580851706064c04884b1172e00542ac842d0086043c5c7849305e608a456482e10cc62e4a087c04301ae12c45cb80bb171602145c18193020e008c1488295171a2e4c0ec82e1021e1d941148b9f173a1a040ac865f17361b440b7404389622e5c05d8b8b0ab202145c181070042009c011804301b6056406c8b9b086a10c45cf875d1731010e2588b97085a02ec5c58559010a2e0c0c9809100be0054790864b1dba)) (q (ReplayFast.packedGroup 6 0x4ec85141bb80be2b2414681d1043e2e240a88b8d05122e7c1f281250046363c5ca8b9d0a4207740e741518522456a021cb97024a05442fe80430b4e16ac5d08b9b037639dc5c541bb8486106c02f8ac9051a074410f8b8904ba2e3414481d90375074602f8ac902b23caa037c06f170d010e09285a71742017c56485ab17360f940ac91f308360174006802303a22e2c85a8b8917220e4c1c38b871726010c0c78e25235a2e34406863922dd074602f8ac907ca106c1468b9107260e1c5c38b93031e189c5cc843b173e1dc43018f6f0df505465cb81d102a247ca0e8c243024a106c02f8ac90b4e16ac5d08b9b0bfe097c1348b8d1712075c14481bba03e2e7c2b282e282a33ff45c8414f87ca4102092c125246d05268d68b86824b169c5d08125171615645cb8e63173210147658b94824f087c0ea803b208207dc33e863c824b008c149910b024a47cc19d8e76824b1fcc85c906e81773b1410a40b985061b5a02fc0b91742017c5cb912d003e021a02fc0df171e42dc78e8b9b02b211345c380131706063402f841f22623c7c5ca8b8907c2049436b8f0f076a02ec5c5821d0c49049604987bd171a087485840b981be2e3c0928b971e3a2e6c1da8b8b1faa02e2092cee91e3a43445cd41139e8e2e7a05dc41f07c23dca05ccb97076a2e2c7c88559171244d434186a516160dcc18f8b9080f72e5c0628b8b00f62e2405c8ba11ea60224564407b84fe018c0ac841b018a00340118f91174210f42218b99173e02541d08f8121da3c8432086d71dba18d478783d1234e0b6c03d8f05159102e613f82a7087a2e642218b9f1f0202540ac841b01ae008c76a8ac90076234c2ab8191170d02ce5d08443173e018c0ac841b03be079c5c48b8d04fa3b4c65480b1833606747ad4035a43e085200acb91006a2e3c1498287012602bc8e380e505b601a401182f700862e0c5cd8015029e344c83e80991f4a1d4461240158206008c20d80151ef100d6143822b012602bc8e380e505b601a402e800d054e02c41118b892416077c20d80b9006a01e40598b9500b202ea01ac41b00d2003401a803d172a02ee69d83db173210945cb40b98c6a1af481240b387c63abc5cb8fdf173d02c65c79011172602c404c8cba816302bc8e382db0926003416490250d7e1b0c31c8f0722460c1c5c140af82c6445a042c7f301fe2e1c0818b9b00df2e44021c2db05ee0bc417c82ef17063b0c5c940218a86154a009c00d2041003e5c38ac9001e004c2d4400f802a008c00782971f2500560068029003200ac04e8b99084a44bc5cb401382c602c405b800d004601a45c5874b18ea088401282db172601fc57b863b06e619e490b85130025003e5c38ac9171e003c20d802301b200545c5802100860c0481c841b0046143a021cb9306ea2b240078163016202e45468b890fda38948614021970e2b2420d8023001e184c287802320710056007802318ea2e4c81c80138c26106c287400f85420a8c5c58c751725003601784b1172e010c5c2800d083610ac2128113173d00360218b85010a2e0c00a81070042009c01180b3173e004c037800d174202ec22180d9001e2e6c8438fa501fa2e1c5c78ac902c61a1a007c0af001e2e1a057c0af00de00345d080bb01662e7c092801303762e2c2588b97010a2e0c02f80150042009c2268bb920462b245c78fd1024e1b6c36e8edd0c7e15cc0a1807e824f12c45cb9023001a2e840598b9f0026110c0218b85005e112c089c149173102be0068ba103762e2c0598b9f0042009c0078b87089a2ee45648221171d003e03780b3173e049400984b1172e02145c1801b0e9a044a006c0b3173e01bc092801300862e142588b97010a2e0c00d8021015e2e3c7d28b9b001a2e1c3a68e5515910036006806f01662e7c0108043170a02bc5c78fa51736004c0428b8303762e2c092801509622e5c2ac800f1726009c22690950716408c564843b23e62c1410f8b990db62e24390825d233e1632006c06f01662e7c0108043170a02bc5c78fa5173612c45cb81bb171615640928013010a2e0c00a800d031a2e1c22683f4815f12c45cb81bb171615640598b9f00de049400980851706005401080271faa00340c68b87089a409c5648f53173501be00981bb171612c45cb80851706005403780af024e2e842ac800f17260a5414d8b8f171a3f5473a917117361a2436e90a7174a2e647238b94815f035c00981bb171602cc5cf84b1172e02145c18107015e05642498b9b171e198414b829102a22e845c686550ab221b2093c01303762e2c0428b83002a041c151829d17262e340cc82e11f1501be00981bb171602cc5cf8043170a02145c18015020e131c5cc809500de049c5d082a3172606647b8412780de010c5c280b3173e131c5cc84ad002606ec5c584b1172e02145c180150ab2003c7bf8b930aca0a6c5c6406f81ae004c0598b9f010a2e0c08380af02b2124c5cd8b8f0cc20a5c148815117422e3432786e705e5004e0dd8b8b01662e7c2588b9700462e740098159092604945cd8b8f01ae149c3308297052214245d08b8d0ab21eac8d282f2802712c45cb808517062e740dd8b8b01662e7c0218b850042009c009818d03322e1c5c9844d0a5208a45648ba100de409c5cd8f53171e42541c5912a80df14a406180d71f5e0d7c59440138376) (q (ReplayFast.packedGroup 6 0x1743208635016e01bc03e8b8f172a02c405940b7802a036c02f8ac900ba2e6c8438103170e26cc5c7407d80262e0c0cc805f1592017400a80db0c8218d406280bf017a0034223806f171e04145c882ef05f201f45c480afa176010a03ec1df20ed01be00a805f159203fc037403585b6004c5c18b930332005406d80c500be2b2402e80352342400c1108b89171e040c5cd8009801219044dc8635000601ee3fc807900d72e541f2804387b62e5a004c01502062e6c0098b8301b6017c5648009029615447348b950c761fe201ac2db00262e0c5c98199002a036c062805f1592058c5c3908701fe2e3c1108035172a0f6c5cb83e5022600040058ee100f900d601e80b307ce155c31a800b1dda082a00ac035172e01ec00a843f21da2e7a00ac035172e017c5648043002a2e2c110807b00262e0c0cc8b93004601ac83f8b8d04fe124c057863d0d520abc71d824317123b241ec40af815e2e6c01a8b9700be2b2402180151716088405987c680f702bc5cd807b006a2e5c0218015171609fc02f8ac90442124c05b8b95007a0f9c2ab80951dd102de01a8b97074e00d48a240b3807a0f9c82040af806a214c5cb407ba29a2e8401a9091172d00d60068023006a02dc0574035801a008c09282db2132043c09280351726017c5648043002a2e2c110827f00f62e6c05984930c3e008c0cd818d173e2e1c5c891910c91050e16d800d0046050c84c4125821e01ec5cd805f1592010c2498015171609fc11080b30b4a2e8430f83e3172a083c34486c5024a05143fd8b991e1a1f0a0a2c00d004605149124125802a2e2c03d8b9b0166017c5648043044209fc10786890d8a043c24985a51742187c1f18b95173a00340119003171230cc5c381571706066c5cf84350b223eba087c00d004602be0ab80ae8167156490e40af9706010c00a8b8b04fe017c5648221092601740578ba10ab210b408782570ef219fc3208005028e3082057d22100f70f1c0218015171609fc02f8ac90442124c0118f5300f60f9420f8ba1015e2e3404d829d01b2019c5c180b30f0e044e02e86410dae155c7e886350d06001403f8147041502ce0cc8125172502be00a8b8b00be2b2402182211ea62e841e3807b001a02bc5c982a3016604945c18fff01322e140cb8112824b0034011819303362e145cf83230bfe12fc0bb40b3802a2e2c0ec8093083e017c56483e5008609fc110849300ba003401186410dae3f4431a868300fe082c0a39224815f00545c581d90126107c02f8ac9008609fc110849300ba003401190ab0dae1a0c10582e1244900d60cc81f6802b010c01a82a11aca00547c28b96802b00d414c82a1002a02bc5cc813b0f8502be01a8299171a0a845d08015085a0a7c5c980430926017c564805d0aa20ac45c4401580be2b245ca83e3006a0a645c68043054e00543e792191711005602f8ac9006a0a645c6829f172600545c38b9d0a6612a201ac0690086017c5648023006a2e6c7808b99015e02c6111814c815f00d45cd806900460fc40578b9f086a118c06c8b8d0b4a2e842b285a50af61f32057c0351736010c00680230b4a2e745d080b10506124c02f8ac900ba40bc3508635001a008c8568b890fc602cc5c380af235902ce1418f191e2902c6058819b213100d601a8b9700860a9c02f8ac9004642b45c4803b0446053c31e86a9218a0854059910a80872e3c021812517160a4c01a4125a44e2e6c5c7804300d6008c0dd8125084610745d08b99052e027406c4125971e43ec5c7812502a22e3414292271736056402f8ac900ba073c04986d70d061eac16d81bb008601ac006802303122e6404e80d9052a075c5c94189971e04940a88b8d050a489c5cd815900be2b2402e8189039f06ec0a88b8d03b22e445c7804300d6049401180b721b20a541c380d90b4e0b0c04e8ba104862e642b2901e837705445c6828500be2b245c89227173605645c78043024a017420d843f087211045cf8b9917420624915819b170506262b2809321b5054602f8ac903122e4410f8b89244e2e6c0ac8b8f008601ac02e80231efa05442a8843f087211041c98387172a2e7c5cc8ba1170e2e4c1f38095051a063c7284189a44e2e6c0ac8b8f008601ac0928023172206ec7be8189083610fc21c844117122e7c5cc8ba103aa025489a828d1dba073c3bc41bb9722489c5cd8159171e010c035812500be2b2402e8023171a024c14291710d063b740dd87cb01b2106c21f8f21173e073e915911f170506ee5c6809302b2017c564805d052e0a545d08b9321b243ba0c4d22717362e3c021806b00463df42a884390311010e2d58043172e017c5648023173606ec5cc81cf171a026c7bc8b8b0b4e2e84845828d03a2154410f8b88839f2e5c092805f15922e6c0dd8b991ed21b6c76e81dd03ce2e2c14287ab039e189c0fbc2db17522e0a0f3c1dd0456010c0118069052641bc40841dd83762e645cb8b9b0086008c0ee8b8b0526442a0eec12500be2b247b486d51dea076414286270b4e2e8486c822f052a3d2a0ebc2e12131073e20f805f1592056402e8b91070e2e4c86c82e122de1a0c3d541bb8086008c04e8f7917162e6c5cb805f1592169c5d0828d03a2087c5c481bb057a2da474941bb80be2b242d38ba117360a340e8821f171205445c68289173e06ec2ff82691d92) (ReplayFast.packedGroup 6 0x124e0498b32892303743e24477857a3ee2231c6010f350e1626b838488b7023c3d7445181ee40a2225c4d923c110de03287808837175c5d9441189aa343a201c5d314c50fd619e8b3087af0ce47f443d58a0a2fda1e8ca0b143e139c50b43cf8672406a1dec0f3205102de26380b6876b015475943a7826a04e402b8b1287070e0c2ff407d96de01f46ff4389a316376a1a8c29f04310d3e0dc81bd11410d2e0de83bc8577139c15d43159e5238ba185c4e30575089e102822685130f341444301834a3eb217dc07515fd01f603e8e10815f0cf405742f7826611da129c1330301093612682531a710bce10e88a485e3028471c825a85df161439542478a663b92114c229048e2e9a171d02b21090b8611f81f085bb0c34187829f01750ac667f8cad02c62cfa157c359050b0a147e542a186722efa14cc5890ad10a5e7df857c852336f46ac821d1b110a262f0870b0e5a312a142c397072a2ee430b42778bc242cc2b0424596da101c5b5422f975a333a114c09f048e329c1278cb48437030c7f94211826604b445a420f81e602aa106c595100d080621883fa83ef0174110827f1da1079e19d823b193a342a0eecf9d23aa0cba0ecc33d15d5075e08b817683ab013c7a741d183a229a426c84d703aa074453c83f31506236c26f81b91d49075654581d189ae13640e88a8114ee23640dc81d50e4e1d6c7c441d58a32299a0e8c4d703a213642dd88cb1f2a230a0e8c5811a3d073e3d381cb1a3906ee2c28978831315f421e912682b3477c54141518bae21520a6c14d02a22c8c10f8cfc82a3088c10e8b20829b33e458f822119ed052611d833b04ed05164ed906f06a6047485c8312828716647f0412586ce185a089c5d70baa2952087c02f003e04d205fc09d0876424a05cc4df1d4902de0d5913281673a0454840b19f4215e2057c2bd072902165bf8b810c062d9a03ecb6f07ce2dd203dcaf9061901c62c083f3082220ba037c8051a3901ae2c2867a80bf161405089a4808709547de82d2806b11846d040239cca3ae200ac4a90911004e11d857c801f477c302400d8b96170c185400b86122be465d400981d602e2003c0ed200100160298d3a8007000c0028b8b04fe0a343b34005800600145c982810045000e00a800322d2000c02f800b002a04140038b9900124722003c0131706017c2148427000d002e0018009172e00540628103173610743c2400980262e0c00a805f083e10b42158b9b210e001e5d0800f173d000e004800317160016808801501860862001c05f159200145c481d5002a036c0048003001618d4776820b001a1a440038b8f16f62e341068013170600d419589c303262e12006c00517120754001800b0c6a3bb41058009002a036c02f8ac900ba050c01a8640801700145c4805f159200ec00180131706005406d80c500ee058c5c390870166053c0218b94800b000c0098b83002a02fc02f8ac9001a002c0b18b87210e01ac31a80b3172a001434486831dba1b740378093012a2e345a68b9880df017c564801500262e0c0b18b87210e02cc5ca80db00ba1b5c88f8145173e3f645cb83e51f9e053a002c003002a004c5c1805f1592002c0b18b87210e01ac31a80b3172a0164002800917220e2418a400580be2b240598b95002a02fc05e800d03a60014019814f074e2e5a035c00900be2b240098b830016000c00a80db00ba3bb401a86410286064c76b90048017000c00a80db000e2e3c03783731862000c00a80db00be2b2403b806b0002002a037c007171e000c00480131706005402f8ac9006a002c0c9819b031a2e145cf8b87210e01ac31a8eed00de2e5c7a98ba115ee0b6c76b908080df00540098b83031a2e1c843819b173e064c5c280c507b6194c5ca406b802a004c5c1818d170e421c0cd8b9f01b6017c56487f900fe2e548118fd9172d002e0038b8f0006004c5c1801501b6031402f8ac900ba190436b8ed1237618d4341800500fe08341e6923e800f000c004803500262e0c00a80ff170e06340818b9b01b6031402f8ac900ba19047688635007a01ac03f40038012004c5c1801501b6031402f8ac900ba08845c7810301fe2e6c5c38163031a00d432086d70c6a3c3c3fc800b172a001c00189b9040a1d24021403581260244802400b802a036c062805f00f62b22004c0131706005406d80c500be2b2402e8b930332002c5c7810301fe2e6c5c38163006a2e2c170900300122e2201ac00b00472e3c02f8ac9010a0052005c03500be2b240058223044202c45c481df1715002e00a80db00be2b2402e801317062e4c0cc800b0dae1a0c3208635006a03140378b9500462e2c17091a10ae602dc038814f0085008e01a805f1592008c01d8b8903be0054061821a804700d40098b831726066402f8ac900ba005406d800b0c8218d40378b95018600340118ed1235a2e1c546807d171101be02f8ac9007a02ba005c0351726004c5c18015018602fc0068093012a00040058b8d173201bc5c481e10c122e5405880af0c6a3bb40878a8d1715043e170820a81630054061805f1592088410d8b8a815f005406d805f1592003401180b300ee421c0a4406f806a004c5c18b9300be2b24111806f17160b843dc406fa45e00d65c9803500de2e2a03ec015018a02ba037d23505b6004c5c18199002a036c061805f1592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae00b85f300d217d451785f7143e20b41a184d72212150c23282eb00b6134426483f912ba405c095833702762bdc32a828d0f2d04ae00b85f30bee01a450f85f5145e20b41a184d708ca13441fb83f90a860bac1ec84c912ba08fc2ba812b00660a3408380a1152e2aa45518aa5085a0a3c2c781950e82197c0b7434380d217cc5048b1d14610d0609986a3000504ae26b812a85d70f0c88a848c815b02b487c804f09190a3605690f900a200820b3c5f91d561b3c80540698bea059c0348a0502661e6a0b3c54300d217d42d785f302ce165406690630942398c5638ac3085a42e455c828d0ab2164c5148a0f14061d0c2f58f0f0eb2217c380839f1d05059e2a1816682d3135427d85c90b86132c2b886ca82cf15fc26a84fb0b2a186c066812b864217fa034c57f08ca135c1a7848d078617d41ea8a2d0bea22bc1bd89d5104215fc1a785b90b6e16bc2fc900b0bde196c3188757074e1c2c2f3899f1422289c0a38ea1068606dc0b3849b05d612740b48341025610ac10280690aad0f5600b857f08ca135c1a7848d103e43241bd85f70a8647fc80b85cf1d96179c254851309f61e542ff838507aa2be4192832307ee0c6409d8abb157e2af45578ac10b42024c1438063033a1e1c21580d901b642ba243c54301990e9e00b846509ae123486491ff07863e3480b80330b9e05d436f434f825215fc232837b0bf20e9c731834f09f61e5469a8af906322afc5608aaf092a2f94509434f802e15fc86484d708ca12a42438057074e0ea480b837b0bea072c55a834f0a86173c2f38f2d15621e144c847a1837a22aa1d3c57f09ae11941c284d109f605d425483a68f3b005c7df434f869e28823cdc5f50bf22f94516478795820e1424a8e63157d1e160de81b711551b2e27d86148aff17dc2fa8a1b0f0a15fc50b837b13a61e6c36587270f0e0a9c2d684470f3a0cfc1ba90f31f551e763cd86cb0bee15fc50b837b1d56274a3cdc5f70b5e1d6c2f68a1c8f0f17dc2bf8a1706f6274c0de837e8f0b17dc2fa8595143515fe2fb85f5143616543c385c30b8e17dc2fa8a1b0f0a034c06b8369047a15fc017867e8f0b005c3cd85f710321e1430d850101b21e1c2fa8a1b0b86414c4a98a190bce266406686891c4a03d4482820501422a723c2c0170f3617dc1bd89d3143a20642d787848f3717dc2fa8a1b0f0e170c829837b018a0b0c366479781422a823c3c5f70bea286c3cb878709fe3fda3cbc3690b42185a3c3c5f7143a005c2fb837b13a617d450d88190b5e16548258785867e0dac06c8d970d1115262a486d886f717d42fb83590f0a0dec27d8a1b2096005c3c2837b09f617dc2fa8a1b09fe14041ac8b350672171c332823d01b2071474a437b8bee0dec2fa8a1b0f0a1e1c2e385c30c1a2bd43c4c0b70aed1e1e2fb837b0bea414450d437b8f0a0d6459a83390a0614141bd80171d2616541cc8ee50b590dee00b87850a0a140c26e8359166a0ce42fa85af144228b41bd8f228f0b0d643c287811a6a357477f83590c3617d42ca8a11133e12a4457814715611e162fa85f71f56286a3c0cfcb0b8a0d6430d8339159a357426a8fb509951de627d85368ee717dc720476b871641523b3cebd02ad09161228ada8c5f0f8c6be406589b2129a012c5af0b6e18ba00bc8230f42009400b84d922120192012c813004a205c71787590e02450a3b2c3e31a511bbe26b86ee8e9b32fc632474b895a0fea032c31f00c9175e2fb874e80d30394073862c80cf12545ad40658e96208c3d0874d02520094034806700ca0ac48a988170bae438c16387e7061230b419f881d1052156435d474b9046009440181b30eca1f9c71587630d9e1bcc1bf81f3054e1d2a3b2c06700d20c2419f802520be205a3aec4a724251d36033806522ce1e823a2c7451a8d1d2e03480650f751d261a2906c8e8b15646a8472389b214d2390c223168d1c7e19685ce855f0ce41ac9019055d1bee2ea85d911ed1bae6aa82d50b7216fc64946e986ce412a368c6d1185d1b9e373817d02f6311a373c00302f22f5236dc5651b491b5604c8bdc8da32f2c0bf8179176d11be26a84d908dd03860708c0501de2fca070c0e101c6369a362c0a100051b0e04780951785130e261843b23c51b0619d832e8d7f024c047809517dd1af6714848c8d53173c353c46d08d600ca117cbad045e2ec42068cd88847108c229411b82364212352c53d034a14d2351d0851d16154a34cc013087a414a345c40f1c3d1a2622b85ac8d0f0be42e74683867608ec13a4681826624e233fc177066d19f62088538841310f4104467b81362b3a33ac0911e11199e27184df142919961ac8339065d198e0f783848cc314ac2d6465d989a000a32ad1c1241d194e01c80e502ca01da328c09304fa1b5a1f4c23b027500fe741803f07d1193e06280d5038d192e23084df2291192630c872909ba485231ec3bb004118a621e83fa8c4f09fc0778c19044245da312c3791e6a3c9a310c21521720a4c139461f825a22ea302c02f003e04f22d4c84b038e14da129c1331932094a2c8c12d026622e22c6c72b0e4a0efc22788310a3e05fc87f45738b960b722b4c28b050e35822b0c34f13e606dc46742d7a1960b5a28dc187081e146a28cc11f02a913de2308717105d12be8ef8a78859b406474c4145859a051224bc5dd1819) (ReplayFast.packedGroup 6 0x2bbe6b683e51ae10b965b882e516ed15ee2bc857b013a1e72390c72122f62cf41108d428e43359c3908d3695c32cf46ad83e51aad1d3657082210e992b8662e816119652b7e2a8807c9577393478d48b7977a36fa36dcb471afe0f9c6c546679576346a159c2b3044222da159cd910db636aa073cb471b0a0f946c5407781ce08841598f5100ed18be3178666944b030c06981c892232c6c48847e784ba426a333cadf16890f463f383d10cce289256fcb4107c22d0a317c62f07ce0f946bd462f8c5e360a56dcb4f07c22d420e0c0e503812af648c892f09da24821c4c389157a461c5af4acf892a3782566c14712312b261f98920956b2ad46ea4ac78bba2de2560c8c10372297255ed18907c22d6255dc3e71a292ae68c28dea956b2d841f18ddc9563087c6b8403f877e00fa557cf9f0a752aa6232889907521342553d1b91d0e17c24b0c13312c11de626a8778954b17242454aa381022cfa54fc5410b122fc254ec3bb23452a5e824861a951b17f4570499392ca3ae448848b796ba2d942b28b4a9143020480982788fbb17d43ee489988ca332c02d437f89ce3a8a18eca63063a226447c8a8d13250c7653185d90bd61d6435683a510fe0c7475c888e863b298c1d285d90bd61d64356831d09d222da18ec33b027e17642f587590d5a0c7453183a5114221fc20b81f30ec61b3c2b081cb06fd2a562c18b18951b17c43b186cf0ec219643ac86ad14ef06dc147816b825a0b64111816a94c717d42c08b1886ff0dfc153821d04e2389467f4a3b998e1d62513c7f30f1e16b2510c7f304321e3c8da4a1f83e61bca50dc5f51a45277e11089de825f13642644025825e009439547dd8b061caa0b8c02702e1108e1b287dc81df03bc21146c383be30aa28cc0910d850bf617e851885e709fc1794189831215e250cc05d1da107de07381f6874b17641d2484181d645fa003c191000d1e1e42087868ab740642ad445b99f6116a3cbcb490f2d1e1680c8784942f28dc01a8a3a941b2c6401290569417056c7af81a1072d280e0948cf293bf09fc3c5483182e620c242dc17309a1164e19e885b08ed05c619d802f00361e142c9823302e20362267c1ef099d21ae2a0873e906f20dc4358bcd19c12766280861a93a70c6c1ca49c3837a3cda4dcc5850b0226124d9c0f304e925662c2858112b116ce7cf853888e311c42d949a58272000a2dbc133000511c62db8470933f0cec4ccc85b04e126460fa86f292a744b47eb8614928703d47f5493f82763f742cf83fa920b42e448242b5856a071419e839891770db42ce91248c6718cc24b47c193be13743e042dd8b86172c2e482dd022a055c06981ad1175241610a829304e123de2c288ee9187135446148d3a00e14e2461c4fd0a7122f62c28942816342e405848bb8a8e085400648b58b0228ea452cb1d149d21d60db81bd119921b60de91b890cb428c0f7485fa2323ada42dcfa704e9215627392148f6b179c1b787b4909316041f9893e81a348540688eaa907f08ac02f48318d4e134a416c0c1018a1432415c4650b9d20a664b8f82904f06bc8be482386c60d9406c407b859201ea410c2c910b601ee03d80b4903b0364548883e903321d424448179d3614f2409c433223920460d880d890134414221880685e31614178480585920d9c69a83130a022be40ab8337005a44f2239caf906250c3e08a830e85af117409982d708e5200e0de84e70629200631885ce8ff70cec66b47f999a236348ae47ed87f215da3f3c3d109c613b4506477589c61dd23f1c35920963f2c1bd8e5d0356188c1eb47dd859206bc0d580b506251f3666183128f97137c87447c786b20ce42f391050f8e201a3c4c59520963eac2e385c30f120cc23e3caef20dd1f160b387c389f6198a125cbab1956092c65b47bb8f761ef63de8407080a2ffa3decdd1081a300a122c24518b610142068ade8f7730146f184091ba51ee665c8cab04462c323dac5010c311ebe16082b903861d0488880d886f70d641bd8fca8f57185c2e386648f0313ec3c046bd81ea02aa00bc0170d7919ee00b867a8dab005c36a46a9802e1aa2353c0170d4d0abe00b82ae876b005c1da43cf802e0f3a32ac0170ca90a1600b8284852f005c14b40bf802e02fa0a1c01702851e6e00b8f00800b005c0024609802e18223cbc017195d1e1e00b8ca48977005c25d4785802e40d215ac01705690d8600b83608e87005c7754741802e2022349c0171a75112e00b844a8cbf005c7f3465b802e4232318c017238116be00b90168b27005c80d458f802e3df22bfc017212915c600b907e8aaf005c5814549802e1f7224ec0172059126e00b9038891b005c72f43d5802e3a4a06cc01701b100ce00b8032874f005c714412b8b2a08ec095439f8b2a414c11d85cb0b863fd473980b70c290dee8358616825704ac30a434f9a6a26821a1c4fb1a690a3e0db837e82df137c18a41698f923a2405541678b2a13ec36581691f561714066832b0f2904ae7fa8549019901a600b85f30bee17d40348827105a20ac50f8a2f0a860d0c23284d705d604ac0ba817302de0fdc1fc84c7202e00cc0e9823f07b204ec0a180db02ce1b044ae828d01422a9c54f8aa3154a0674143842b0d25059e2f980690bee287c095834309ae44244ec833f064604fc5128167146105be7ee832515d5)) (q (ReplayFast.packedGroup 6 0x2c6434985f70bea09441dd8ac5089e30f2562c5f71c7a246a561c5ab17cd247e0738aef08fe3ff201dc91f0d26247c56188bd0be21d84394844f1d4613742f8875f0dc6033401d891f15862c644bf8ac5153925fe3319140917b17c43ac89e1019a331c45e8ac512fd2b0e48f85b900751e2619c83590f11255e7888eb8923f00ec2c2891f158625644ab8021160e0a343908be91d8e103c6c54ac38be216143af86e313c22b0c49dc5f10ebe1b8c2c0844f153a24ec2ec8c830252207c4bb8ae712d92a760108b0715392b0e830893712fa0084583828d040a0eec3908be900da103c1f7491f819a247c5628958923f03342c28581123e2b1449d491f8be21d84394803b0ebe1b8c0668585123e46e40d985810eae1adc2ec8c8302522b144c28205208a0cfc1cc896d151a248e1dd8e20923f27840668ac520c122f649b85d91906422409485f7103e25ca2dcc1f5201100ee37d803b16363cc42fb85b90bea438c0948251117a207c48f8923173e42f245ec5f70bea04a41288ac30199094601086ef123d00ee37d85ed0eb203345c48b07174a00ea03bc2ef11c900ee1b9831b117a2d846a68da91ae600ec128827f00ee0e9446e4ba58df617b43ac8b89158a03325c4cb890b0223aa5c4c5f905dd2b160108ac388fe4422550c58511d12a4e0fa8bde93c31f5406649c783ea45d24a3c5ad0a7a1a94488c1c502850d862a186cd1936165485e8689173e0d8427d8faa917b44c4044910701f22a341ce4817a1061e4a3fcc06915262b0c1f28ac48f3b052401040cd863a00840668149991a014c0a4469380d22c62345c5d7124511c62d591fb102d081e2ca8ba0819b0c7418b80210776033490381371d0227844e385eb0eb21d8c38086cf040e1a2c3ce869308e22c6c4a34693862e008464d8b0f09aa1a4c0268aa08f3b11c4488468b840e0c740108317019a481c09b89e1138e17ac3ac87011d020eec5c482f70ff21e7402684a10d151fe618e80210776033418b813713c2271c2f587590e020bdc5c487630d9e1d5c71885a5163a251c45e87f90b0a24ca5c4c207063a008418b80cd240e04dc4f089c70bd61d643808e810776326c58784d50d26013455082f785ee238a550c4a70d15238e2c288e28d270a5c34986a7064a13424bdc5a71741081e18e8021062e033409b89e121f225ec18e8543019a00845d08597224e3f742d38317026e278474090f9160e081c1968aa10efa022c07c881a9543161458e88e293c343e42ca8ba102ce12845c4487b9a3a1a2c43d40cd863a00841e183c1193616bc066497ba3862c6c2fb8aa1014225ea066c31d019a00841e18543193627841d3919c819b0c7401090f90a860c5c06685951742059c575832516f712a45bd4a4588f646723e6c7cd2271278658382e0840f17a410349c3a17243024b2d013238a022a4a3c9e112ca270c5224887815646c40b443eb8b0a25144a3888707d625025d0d063173e16b48f991268d172d846a6821f044635cc6d485a718750fae1e683ea8307060c2c2894d036e224a0c1c1831c663cdc4b8895d0d1626225cfc5a51c8e418a5cec4d509992e6e11c81889733169403e4b9789761aa25c6c5a717192e567ae8a8e9727083c3e4853c97230f3427b4b8f87e623225a8c0a111d92d0e2758b43043a2d425c6c5a5020a1d0254bce7d152d2dee0e58d1d180e05ec678412b84762dec09548fd91fa05da44bc9fd07e627c22d0c205112d167e2d0859f01b117962f289b50bc227122f2c5e30bca29825c5c0a112dd1f2e0de87ca9713072c6038c6f02fe34725a9ca2507312c8e26f877295b72d4c5918ada970f0f344584b85a40228c223acd0308e91f063e08c9e97070f7c1dc4b81947229241e68a068fdb1fb4019493f8bce0c347a38618908f24fc1d48fdc907b02844b1478d908e20f400142f385e61e325bdc5c301992dde680853896e312a440f4ae3991a013c0a447f597ae2fe45718be9176a31d4607414f8076053a103c3ab040d12be1fd87f5095d2d3e0a185788fdb1a9c5a7429780660fe414b479d8af6026c3ce87ed00651cb6396876896df46c43444b018be617dc53c4335866a06a40eb47659696228a16fc2df16020f9c3b24b6d81a609040d44b6b945a0fcc50e4b69865e06a41b8422f964209140b0822e83530cbc0d4833496cf398c7cb8576845308a40b08ad496172c2c5714b598b4616b259ccb391be92cf65928b3d1a292d5608280d8877317142e183b88ef717cc3bd4b4f87f20ee2504ca070d7628225a6cc5304e12d2e0dc81b713e92d262e48ccd074d2d1e46881bd11452d165448a7d09ce29825a0cdfb16ce0f946fc4b3d87c6345a3d0c7a11139199e3338b2496732d9c1f18df8895f167c30d4159a3be056425784df14d10ace15990f496172c2c60d48b7916e2d52599c483026d2cc60508b3892af255c10289308da31b448c94ac9959224b258fc83923260f8c4238003163e05ec61a4b299cc644b48314b2387ce0f946d74b21990e31e463b4b1f98860f8c6224b1796aa36fc1f28db88ea344643a84acd91022b3447d4b0d8a8e154a41bc9091636242a368c6d1043e20da585c3e518292c26731909120c52c1e712878f02752bbe5778b3e960b230446484ed11b52c0e26c8e6e95fb23b447488e51e1623ba57acaf50bd12bde6ee91b316c1) (ReplayFast.packedGroup 6 0xb40588469010e17f43ab8e31051a09340ba8d7909a21374005832106122dec0a98248801738c409d800b0b0e0cfc3058144849300b405885fd047a0c84104849b061216b408a824908e10936010807712f62e843be858711de3d5447342498a52206a116c3630b0a239453b888c830700ec03b80250a86326c01083c1078618c420185eb073a1d8432c87590d5a0a345b38033026a074c170823f0afa04ec2cb85a70b4a449c2328b7110560bfc1818cbb02da05cc57d867d03660924126828d027616942d380e10b0e009401083c3010e100c2f5875f0dc601dc1dd83eb20ba18b414085b90042100c2f587630d9e1d7c37187590cd60eec2b18077012608b4388869703061ee433b84ef223d16e65f6840f1b350fae1f588de84930d8c31685b9049236522dcc8e502d62232126c24d0496300424a8c088b6716144a8886d12d113d601083c3027e12a404384af839621ea1cec077063d0d8e2c28944804b00ec0128363240e22ec10a85e705920cec1b38ebf1a6a132425f87cc86c7100c03b84af0bda1d843948759163a13d41ce83630b6634f42c08855148116ce6638a368ae7330c8be455b8b022792257c025067613d401d84030bd62c3c2578edb163a0b2445a8d3d006a28d45198849146d13d63ce802486c7160458e89dc804b0d8c01284a502622c6409c85f51e662ab2012c363026200ec58d8b19095e17c42fa83430eb2293c01288d8826341e42c085850262223a257ca0d163204cc82b439d9e622c748af436380ee0d8c0e5802122620c7c255887a86c70a341ce803b06c60d941b3833f004241c42a18c9b00ee0c7c0589131095e1b343be80d908ae1a24082858703661aec82e8900895f169c4bd813b07df0c84587439d80ee00ec0108e8120e204dc1468543063e02c4184901d0342069c2538636871b0f34144c4eb16862cea051c5c90ae501de05182bd014600ec1ce80a3051201dc01d84af07de0e3457585ff07260b0404482b920de276c62c8cc31d9611fc2428b150a0e16ac2dd82f723023872257c7d505110fbe19c835320de276c57584f519860c22144c0a3057a0a221cec5a7100d0a260518077007641bc9038fec819b13642d940a3819a01dc01d8289067a09c413c80a306ba201c882880907320a740d2849c81472c0c19e82790146170c2a98451238a40a21b0c55305ba2a32176caa50aa50a2601d807705120bb217bc9590d250bb619c835313b60e643e3819f157628947368b5885131f54066414592e22624144895c819b033401d8145067a09e41a980a30b86154c1de8622828b00ec0a282ec85e746a47a3830885db0ce41a98394828b033403b803b05920ce41a9906f13b6270c57c83130b86154c8388b530481039e7638964814741bc11b81450672339c1a982c9120a1f341898b970146396431140cd81ce00ec2a985c3028a0332073ce810076033619c835322120e6429880cc80ef0d8401d802101ce0f0c17680770b4e30fc61d85a70276008480983c107860834283833906a6442411f855b07de12141848393162a16ec64782279a6205fc60e40778042039c01d82ed07860f042a18c9b00ee0cf413c8b9b073a0ef45a486550c4501de01d8021041a150c20182ed23da15f485c8b6700420bb45cf85ad0b0e00ec10680e707860d8419c835307de0e6472b87f90e4217ac3ac87571c622c6411388f7092e01da176c02101ce0f0401d83c306720d4c837823f0f0d039e01d82ed22120d8426d828d007608342a1802120e202c45b3913109560eec16d835313b6130420190630bd6169c2d287590e421c0417b883701ce2c5c5708b4105e62c2a1b0c7d506c10e7619e8279077a0e72176c54300420fd41de805322e6188c28e82ed05ea0eaa142c35d0bce0a121b0c03b00420ce474085ff161e2e7c066c9db152206ac0cf84a70a7500ee01d8b1d134e03341b08a1b13510d8601d8b1d019a23cc4d38021029243e4499858503ea028454d8f30819b033401d8b1d134e17ac3ac86ad21ba298c79940cd80762c744d385eb0eb203340108149095e1ab458d899306c21e22257c03b163a269c2f587590d5a00840a490dd11c6264444543618a8616541b08577057a16c40b38359095d147e099904f09d1094607d8278807700ec066825107ea11dc15e80811c4a0c6c3be43ef98a20082128c51f019a00ec12883ef0d25147e066803b057a09442c083ef0406241a1f7c6fb0bda1d8439491b903664792128c9e111ea17642f68759198e1e74493422795422b14395403b93c2147c01d893712622a9c0dc88848077147c128803b044e1a4c45e80cd0bb217ac3b08729089e3a8c26e87f30bb217ac3af86e30eb21ab420b908912fe0fbc54e42278bb217ac3ac86ad0a3e094401d89e1019a1fcc11385b921be22222dcc7f3019a17642f587590d5a437420b875f0dc61af42278aa70b0224ec1f78985040a05fc56143ef80420eec23f85ab07de3ff455842278bb217ac3af868f054e25544be9061040a089c2a1802116ce01b42d5891e8a3f0944209c5850b71094601d89e10df617ac3ac87610d5a1bb4394825111c22374474844f21ba147c663817f11d600841dd85a708260fc483142518df617ac3ac86ed13c2094447a88f10b0a113c6638c3d0c7a23e2128c0cd13c21bec2f587590b0a1ab486e81290dda))) (q (q (ReplayFast.packedGroup 6 0x22142a98ec7202616b2442cfc51f3216b243dc1ef087643548fe84bd0991189e5ab8dc51b96367c3138d688dbf188c19e86de855b28a45188589145903ae075824f036e0ab243aca7113760814490485ba0ca172c009484983ea24e2215c5e70a21004632686d3092a10ac0088448902700f403c8c1901ca34121d9c3b312a51e3688e88130f19211e73891be828f23d40a3891484a302041288088906f01a444488ab116622a42c2863290632db40bb8e6a903f030c7f746e7982a355c1278db887cb464c37383e5107120766008ad907c62ffa40bcc0115b20f94602480980ba018c5ad430f821e04d4318830e90033f7c84886148ecb12a43b2810f07ba37723b2c4a9039634743b28ac1036e2e1c43a47f995722d8a27ac5c509e91f2e6b6842b1ae91f1e2ba85a28f23027404d87d1056621c23c6c43f0a710be6495892d0a820be201ac909125624645a880348f0f0bc44ad471190a60f7c8488e0685e30aac17846fb92460082376c78d10720f84373c6e719d21b9c5e28c388dd342e410a87a501862662372d0b923ae0cba172c2e516f91b8e19e838b0dbd0b9617283e507ce38022a3c54703f2154a1d3c5c917ea0e9a36fc9b313311b16372876e8b77179c2a685ba8d87139c31e469989be12ca349c585213e0efc40b468b9dce47cc28842f9923224bc49082f9125919f636182148cf723544648b9111ad1986206818687633f7c73183dd0762132a32cc659112119765148a61213e292232cc1390b2202ac362464b8bee1f2a322c541096518f62ee8c9f0c8a2de2316c585089e12ba305c4651b5a3c0a2ecc1df016116ee1e1847b078220022dcc33b1d7d16ce0998a4c8b2704cc52445618266243a186d00d1d9a42b418680d302ad156e2f98d20859700b4165893e8a5b04b4448450f917206e452144f9a20a056464744f58b9217345e844ef8b121dea257c5f31de511ce1648d2a8817113c82c4171904605c21fbcb8515110fae06980d50b450e7629689ca86ff231c7028a5686c70c6c05743618386244217fc02f02ed0be627681ea85c3186c330839a8577135c44c42b58bea2122145c09910390a1e05e82b4849b03044cf424b8bee192a124c0ed240508de15e85928463031c418422d8f8e276a109c5dd057507c62a081eb88c212ca0edc31b0541066611d8c8d02922b8c00d801f0dde06242e588fd20c90626009869907f5060e5d1850e819b43e43e4820f1e9a02ac37780cc82d707ac2bc415387ee07ba0a5c33907aa197c1ca4145877a40a42288aae814739c433d407b8bce1ba2012c2c908e60cc2005c00b004a01dc03d80a281a3119426b881f162620640ed8134806b0f3460a400b8be21d8c36787610e5219643ac86ad004a00ec00585e700ee00d403dc00b004a00ec03b88bb0bce0d9c402831f00f5009601d800b0bce009464d80210a860f0c1e086310b9e20ac1d3823f108d028e2f88a3b0396158458c831f156500d62c08561014629ec2ea8034814746e406889d4806b15844f988cf0c5a05ac493400b804a002c03b84030bd61d843948035014605141dd815302963cc20a9c20b1db5052e2c0840b13fe1e445404145880617ac3b08729028a1d7c3718a1b150e28bc7108a808147009403b803b027e08b401a800b004a1364264898d0806028c76d8f308147002c01283c110ca0f0c09f84d9099200ec1648035080617ac3b086590eb21ab403b90c908ca22640c4866310b60c9425d803309f207c44158213060e0be488580e70b462dbc74d814b026a459c46c89c7110500d60c181990b96002c0518077080617ac012833b02a6082c01a415381460cec01d8ce5030606642a285470b9601dc00584030bd600941e18152845b0c7c1b041998aa6060c01283c101462fd401d80770016100c2f582c919ca0cec5a6823702a700cc0ed803596361d8439487570e1616040a98199006a28444368a5a833329b47c192148307009409780a282a7156c4fc89d5118a27ba051c03b00ee002c20185eb0ec21ca401281530306028c0cc420b89522c4a0edc4d70311028e2e184d903b61b7c57c80a283b7100c2f587570e162c6c4ac89b90b0216144b688c512ed066617b8b1b20c20dfc2d941838aa63b2c87c83bb00ee002c2018183163506260ba8aa883070c7c2f587630d9e1d8432c875f0dc61d643568959045a26e470f83cd081e30020a9cb1b0b0a16044a440a3863e028a005c79d0015051652f89e910da2852070c5430311002e01280210786100c2f5807700160e7427a808701c2051425484ae81c31d64356875b051a01dc01d854300422d9c16d897b173e2e848f680e10b0e15f485c83250efa146441b868b15de19dc35d80610516076c1058c7d033a3b620a2c02500420f0c043839d051a326c1e0803b0c62150c2b182db1056054c0c1802d03a60b8411f8135060e0c0c09d824b0b4e36545fe865d050e08c40cc8229021205120c1c153004a00841e18087007601dc1ce84f50bfa150c64d83c1051a00cc05881751af213f40c185a70b4a050c91491f88307326c09d823d0642126c18485ad022a3a6c40d415380ee002c20185eb0ec219643ac86ad1636052e449894d11de06dc0b5862c828b3c940a5400b8b0a01dc01d8543004a326c01083c10786100c2f587590d5a1d8432c87630d9e0e7427a822d0306) (ReplayFast.packedGroup 6 0x31ec2068c888db71c8c09c4661863e31ba302c2450b6f1544005444d848a002c2a8853b048a002c7cd844c8a7f1c8c23ac133025a229a226d09117310a4609989aa848b1c8c2c8824507760a440f9853509aa1c8c29d81b3089a281c16c86b30ce2061c04f8f9b173244b47278605164111363918245052207cc29d81b3089a04e416c86b30ce2061c04f840d190e31b47a2806a889b0efc12243cb947a0efc50e4245852214d426a8723048a28f409983cb0e1211d2122c723052214d429d859103e613542fe81b307961c249048a0705b21acc3388181030e05b404f883d03c63e6c48785a70aa21ba444788b7148e1b6c1108244879707cc8d742918e46481c7d085350bfa14ec2d38291077a04dc7e182790e42243c5a885b68523161c29d87230a6a17f426a92071f42169c14885530a8a44b4226807c852306cc4848a07143a04cc22f875f0042154c1e58a2d0a7e16041f9856705221ce439e8e970e0619cc3308d248ebf06cc1dd83bd21fa09e44ad475d8032009c41a813d0e8f04cc59046e58b222c8224bc4e719de125a36cc43510211a6623086988d73024c7f84627895a141a286c13923a6187c637422f841a41bc11e823f0592337c61489db06a60ce42a185ff0c4e15dc37285870b2e16942d38399033e1b541b0849d01f208bc2a983db0d721434254872115fa357c1e88ae11616093c58b46b989ae01dc255868f8e4200d2117c5871d9207f4815805500b244b40bb86ef09562be45cc822f106d189e19c85ff13b61304614906f047e0d4c16486e503ad0f3e0058ac885cf07cc00542258bbe0b9c35c8746840708944e88203079e265c2f382af040608944e883cf132e0d742f3833900490f3e5098255943e002a101ca13040625448fb8a14840708944e88a0f14263b043ac866b0406265c4ed8353115205b4311812d21c9080e50a8a13044a27444818a0f1d821d7c39982bd0de62a7c0f98202844b0f3c12a8225142a179c1b38373063e20821e7c25506e60c745094255844a28542ca8225142a284c50783e912a201ec4cb89571205089650782250b0e1624508813b07d208ac4a88a13120607d476082ab0eb21d8c34d86ad0d9e095416c817f1e6d08961128ea7132e0b241e7833f142636cc2f68759198e2c6c50885851a562542012c2c9138600921e7c6bb142508960f9800b1425080e1018a10843b0cfc239414995a22b5c10e8ad280d70894005806907e20f2c1dd814900d6256a1e5c0210aa6151443241498752052443242258a9e07cc034849f079e242411283cb031216c443285d903ae135488484f98f0e275a1e5c2c900d20f2c4ad878700be304c4eb4225879e127c5148909146207cc4d087cf058e081420b80430d621aac34786b7044a3a1415389d7221213048f38fa8879f153c2a881f300d2127c16187590d5a13e40c485b110ca0b642ec812903ae1bbc3958133079d06262a881f906761ba458781892276010a27cc49f05861d6424f86ad0a9e15440f980690e560b4c16c82c5025204cc1e589590bb2075c37783cf8b0a253a1e5d1391a560f2c0f742c38bda3c9c2ea8a2a844f0c7c1c441d7808616c41fd81d710f60f3a0ebc0430b62080420086d907f6189c21e80d5018a035c24f828d0016008444c83cf03ae05dc740813f02b216b41618ffd215211fc11384f88c4f0c2466183cf913231ca021c49f1cc6027444983cf03e615442a786270eba3b24100840107f6031406a8f05169e08ac44c8331058a0c6c0218389117b24c4683895c80873444021475d8636189c1e780af063a1d747d3888e916b169c12e813a8ebb189c057831d093e030c06080c507f600bc3a4c33b0476315a313c3cf0aa2127c7318749018a0fec78985b1057e0c6c31385a50ff5189e05782430c4e020444746278712268451889d70d5e0d143134749879e153c2a881f3093e224c731809d1e0a3e9c3a48ec9040210041fd80d701aa10f45a7822b1e7a015444c8331058a1d742d682a721520f9445a475d96021d7245ac95b00870284021475d8712017c4ad4749879e3c142a8849f1cc61d7418b88b507122684518890913ae1d2451448b59f4e16ac34183fe8ebb367411b82bd067a188c2ba8c710b5a393477243cfa3d600840a491eb0042127c89380c5011603541d4800b11260f3c00d80570786057418d875d0cb1226606280d7067226fa1e7c0c501ae0f3c4df4893831247ac2a18021224e038406a8e2d0bd21c7a0c4c54f10f60624017817701823e9c4478afb03dd223e19d83e90476169c13a41898312100243dcec92056399c1fd460983f607e4019458f814224da0f2c5cf03ca048c304449f90f6121c7d5843b0b2a150c04e849f03c23cfc2c785ad22d609742bf902b1d9207f457d86d900aa36b427d84a10c6d163e43d8487093e15442a18595110a412c2f38e251f5610ec2d58893062e223c293852b0a02163a449cfab0f12148c27d8e6f1d921b62447d1190a123b9410584a10b1f056c818449f90f6150c2ca88852096121c2f38fab0876398c04e85530016449c6c7850509f6127c1ea858f0b560c5c07f84a915ee056c03788b0911b352c5af8d711bb637b410f91ce893f0eec82585e71c4a3eac26e85d1217a111c24f9109062d127e3be892b121223ec48c83cd1c3e1ea48a5849e8feb1c845a887f4910b)) (q (ReplayFast.packedGroup 6 0x40c06d828301de1bd43208675033608ca003c3af1ada35d40038d6f01d635c46ba84051ad603d407880eb1ae2099c0a7c551167e1df40a78d3284cf18fc37e8266800f03ac6b884210206036c003845284cf040c0758d710842036c229400781e633fc0788b3f00c603ac6b884210206036c37a800701ea358c0628281050609f46b48d771ac215d41fe8add133a099c30781dc875f0f2420c8d6f075e10a45f180f5085d10a66ba83c9083235bc1d78429167e03ec217c42f1ac510a620c8d6f08c6358c07f8cff085212de0bf8c5488c70ebc217c28304fa35dc1048d60885303ac6b884210206036c7fc806d020603042148490883303ac6b884191ac603d4216c40717c510a675882b0883303ac6b882831aee3e5c87843c981d635c46ba842107922f8c07880f501e6358c2148b3f00ba33fc0758d710842040c06d86f5000f000433a84190561000602e86f70dea18e4003800100f110a608180eb207e35c220ccaf919d90f6e2038d6e879303ac6b883ad880e398c6b741039ae6040c06283ad07b635aa1d6c0eb1ae20f9c59f80f106d710345f1434d880a35ba081c0eb1ae22bbc6b680f101f20f845f18cff020635aa14bc5752251045e2a890751a65040e02684071ade0ea40bf83c509063152080c5511a6503f60bd8ced022e1a52075c0eb0b4a35da075c0fd167e03dc5f18037020233fc06d80eb052e35d41a690f7020601e4129c2b102ca3d2462a4103869a35b421682971aea040c6b1828301fa2cfc02e80f717c6023c0808cff01b618d41298641031633b21a6c0eb1ad603dc1a68be2852f040467f819101ee2f8c07e8b3f085e040c6b180eb1ad60174588863901820a5c87b834d9cc60d162048d6e852f2cfc67f828f89220ac40b2828e84a718d40758d6b0206358c14180fd167e017407b8be3011e040467f80db04a619040c68cad08120d346b74253885a10a46b6911b1add03ae2858d6d085a040c6b1828301fa03dc5f1810119fe036c129855101d50a3e7588c5481d7023c59f805d0c821a8401b8d630efa34cc0758a1884a7040467f818b031a08ce6768af91959066667f8b3f056205943428c54830b345c0c68cc0813f07e40fd8b968007000c4fd8185033229240978a7d037a164c1198c9904a632540b6809f049a27146428bc7054e17d43418a84849b0b2489d85b920ca0cfc85283ac846706141e4823b0f3a121c0f981f903f60a3c5444199849a2a242f98185033207cc0fc81fb051e17ec35a823305b10a3e0c2800313f621a42c0873d150a161c11d8c9d1d4e0a5c4e282c903cd066600189fb025e29f40de824d151217cc0c28199150a28a42c0844f168a3ab2097c12f030909360c2833b027e29f41268a710bee06140958a850b020fcc3b48e9d19a909366eb81859256261c00189fb0556061414788d4830b261c0fa800313f60aac364869b166104be00189fb025e0cfc19d813f1492093454485f3068a2714239913b150a05b42c087691d3a41cc0c2424d849a27140c08595150a0cec09f8a49025e0cfc1b586190b8e0cc4587816d14e241cc63f84e886d7298419d813f149211740c08595150a137427d8e4314e109360c08595150a0cec2c3812f067e0d0c89d8d271d7629c40b684dd045612da097c181025e292420c824d0b2a184c69a8a85138a04cc2fa8a3e849b2a2400184190546161c0978a4913f60934153836a849b0cec5878a7108be2a242f98003145243ac2c08a85193a08ec1268748883310640978a48883328a419d8133161e29c422f83bf0a3e48244e286ff08e644ec74e90cd15090dae2318606846704b446a418180060cec09f8a490302031422a85ad054e2c3c538845f04662a24095921b09fe2a142f381ef0b260fcc4e283170a3e378c63583bb1fd61ef2119c5f70e7a000c11989fa83030cec09f8a49000627ec4348181054e15245878a710e7a17dc22f8187151208ce71387fb150a390c2768a60830f0dac4ec4181867604fc52488690b5a1a242238a29077e1cf40c08a890cba1c1438486f10d6a106404f827504f208cc0f980d9082e1ed44e241818be61d3c381865c800721a400182bd0e42165c826818114fa1a2422a865e83031d1c3908003145206044e283591512177c2f9833f0eea16340c38a708e8f000c2cb873d8b020fa454245978e4206044e283591512177c2f9833f0b0e1cf42cb8a850b0238d239ec0030e42161c0c089c506b22a242ef833f057a0cf48ea823b04e207cc76f4721800606041b14693846609d2336c175052d061e0ec8a488007061c00185f30bea2a243c48a84830f261c2c28e65130e060433689c48007261c0c08187150a150c88484d9051a164c05080030d460b4408b8af52355061e4c3858314c21c845388181138a218c12b910909b229242c980a107e61a4c4958eb903ea1ac435586b30d3e1bc474e867104b6096420a882f030e1c8e13e82488e431354884466d9d7224aa1e4c581150906165878a70830308bc1a989db12562a1446a816d067204b40c0866d0cd23a5c74e82d505b216fc1e48e3702ea29c20c0c181030a06cc0508623130d0f260f981f5130e188c1fa85ff01e60f2236dcdf3159e3322302c747139d178e2f185db139914fe16189591e5d11360348de9180e103c58c42458a76091400580a7089a14fc30286db0006) (ReplayFast.packedGroup 6 0x5e467640fb869a35c2077cd7301de03ec7ac8d6a81f703f45f183451cc603be0778d7101f635ac24180fb1ad60014814907b02462f8a077c0ef166635aa077c0ef0a6633fc2938d750322001477d8b3f01ca1f2c6b680630a26001c1f1803d00f218d431d8639002219e465681c1022a3cb40ab8fdb0f461ed46b486d7068e22ca088cd770506358a076c68d0e9d01fe59f80018ee2064407680070dee1be400086390cf2124403f880d03822f8c1548d33014a358a081c00500120a046bb848d1ad103be6b980ef094504062d5820881df35cc2418d6b01de35c407dc005081a3fac5f140ef81de03ec6b78d6b01fa10245f140fd800a3faa07dc00508621162077c4831ae5001e6b9800719fe00140778d710a6644640e440f58a6635ca077c0f5000e33fc00280ef039214bc6b940f5800a001c67f80ef01f6071a077c0ef010203d46b6800719fe068465681a51aea12542238aef040503ee07d80ef000e33fc0e18081167e03f47678c8118aa006c0b08157195903f6002800719fe03ec0e1811081f703bc040800719fe00140e481a1195a068c0e580ef167e058462a80af1d9d03d67658d6b1cc60d32078c005011503be6b9836b1ad603bc6569131167e05845998c5481df2f8c0038cff01d73d0457c808998aa05f467640499e8632b2003c00700922cfa027c08117c501260028088806f10146b8400780da06cc6b9810102ca31541588115000e04e4241805b1ad604d4087804f17c610242068d6f040235c2003c06d03662be41584005817a030400385c701de33fc01b8be301e22cfc002816503323154027830e800b00dc5f180f1167e03d46b180051aea03bc67f80eb1ae2040c07d80491ac103ee02e80930e45012601b8be301e22cfc02e80f51ac600146ba80ef19fe06440758d710a2a108400385cb0b8e173406d871f064e33b46b4809106ea1fa201bc0eb1ae210346b5803701d635c40628407009103be06080c3018a12745f1803701d635c420684071ad601268938d6e806f03ac6b8803719da01245f1817d18aa03bc02b825281df001c01b8ced00922f8c0be8c550232001402d813c80930014003803700b633b40798cff02f2315408c8e9e806f03ac6b880051aea108400380c1065235a419682c9033a358401b8be301e203d40798b3f1ac633fc249851506ea19e40cc81c0806f001c1948d69065a35840028d75033a03ac6b8842101b600dc6b180ff01f633fc59f805d046645ba01bc007065a358404983291ad215a40028d75033a0a9c01b8b3f01f233fc0bf804918a900de0758d71000a35d421080070b96171c2e6810300da00dc91684070efa35bc20681e51ad500160028be301de33fc08b8ced02f231540278e79000d00160028d6b01d603bc67f8d71018203f41a64049809239e208bc0051ad6001c0778cff023e172c2e385cd020603ac6b880db029e2cfc133805d1026103431c8be301ea045c6b1871f223635846b7841d0ca1053e002824f1ad500160778cff000a2cfc078804d17c635cc0bd817f19da31542418b2c8247101c1d48d6e823f063c0c68d6905fa32b207ec17f01f900160778cff023e32b40c6805d000e03ac6b880db1fb235b420f824901ea358c0a786390ca235840f6827d012a02446b78ced0246001213ec00701de33fc7ec8d6d049203d46b1805d023e32b40c680eb1ae2107c06d814f0c7219446b0827d064e35a20a7c06d01d6053c6b8427d80da03bc67f8fd91ada092407a8d6301d635c420f805d108218d40a7411f800e047c7a3426781de001c2e585c701821d9c15840ef800e172c2e380c101f22cfc0778d6b04ce1d9c6568d7302c214a47b18c5484cf03bc6b580bd018a030c2bf8d63018212745f180f9167e001c2e385cd020603ac6b884910c6a1a442038d6f0752057c8518ced0ac605f462a811900ae00cc1da81ed1a6641d46b040ef818a030c060849d01dd001e0038d7281fb03f462a4253881a35aa127c0f101df2f8c075840d1ae1001e00380ef17c603ac6b884071ade10346b5879f017a0314061824919fe15fc85e8fae84932f8c0758d71081a35ac0bd840719da0e8c6b740ef800e03bc07880f30202045c6b580f501e2040c2a8800b23b5045e0788b3f1ada040c06d803d00f218d431f86390dfa03ac6b880f319fe03d46b1841f00c6040c06d840508a635bc28980b719da02440c58841001219446b48d77052e3582080ccff04a62cfa077cfdf000f031400380ef07be35b2077c0c1018603140758d711aea145467f849d17c603e459f803701fe358c08180ef1ade103408b8d6b1aee0a0c080878b041315443be41019ae210346b58d63049e0402077c0eb1ae2145467f80c10186031424e842c800f03ac6b88d75075e35b40038be3049233fc1ed80ef022f03fc6b1808f00c603ac6b8842101b60314060840d041235ac6b083a904fa0ff42b181171dea1a5c321911f032e32b48878cec8493023c03180eb1ae2040c12480ef01d635c41338b3f01f6358c13e8d6107b603ac6b88209881a08241d48d6a84cf0644077858701d635c421080c5156e08cc38e8407081e10346b78d6b0752449c10484ad0ad213cc8aa84f0846701b40d98103018208ca077cd7701de358c07d8b3f01fe33fc08180eb1ae203043b886f7046718e414740ef811e018c0758d710842)))) (q (q (q (ReplayFast.packedGroup 6 0x4240058553077a2ccc23d810d173a132c09e8575063e09cc3fc88171a5e1edc5a8822900ea1ee4033896e821b150c2a9800b0b2a038485c831f0ff21df455e410b89da24ba084c551044d040e2ff80fb0a861b3409d90630b5a040c2ff813b0212098c79e41099b62150c2ff813b0a3a0c9402d40fd81f603f408485310a4a09142d6410981fa03ec2a186cd193617fc085884b0a6a169409d810d0daa04246d884cd00b615ac35341098b4a418c084813a821b042c29a85a5047a04ea085c0fd01f6150c36683df193614ac4a3831f15ed03f607d80fd0a7a169409d90b908ae3d3c29b85430d9a0f7c64d810b09fa036411a810d0aa2002c347410d8a863cf42a9410b8b4a418c09d85ff0213150c081cb9f07f6154c13185b081fb03ec26a80fd0206418c8f6854301f61b341ef8107863e2ad2081c4d50bfa03ec2a186cd07be326c2ca85a5173209142a880e1028a3e7c28881af001609e485c848d0fe903f626a85fd01f6150c36690bf073203f408185950b4a144412241038a861b3409d86890ae103f61ad831a81f747d42a180fb057a16c42d38c3b01fa04ec00d822f06724424587846f03ae0d648f440fda3ea0af42d88543193616ac2d38c3b0206147426c838311a6075c21d84fd07a903ee8fa854323f603f42d585a702764274081855307520f1426c813f04be3a6c8f984710a7203ec241831f098e206a081c5a7027622d479e40fda3ea150c8fd85ab0b4e414c74d91f301f61354238853909860bac25340fb8a860fec89385b1116a154a07ac35722ad03c600d802f20561472077d1f30d9903ae2978525048903a60d882cc81cb000c48c83cd1211038e4118cba81bb425c19b40bb860602ea05fc9090eee242a05bc591134902a62a1801303f207ec64e83f9006502760de905d0be20cfc3248760811308140004085810a0f3445881b713ad021646081b713cd020e48c890911fe2d4444083cd17a501fe59c80851b820f8c70a86031c2d01e671f8b6480c73c7c128405d8e5a2de2027ceb102ae04842454049989e317c1118af2808f17542f14037842231ba002c1ab02be050c8314001802200dc1ec801f008e35ac0008d6f000a10247788be2806f011c6b58011000235bc2198036808f3b2c008c007002233fc0d08005038e056c57c89da8073110c30991d4800f03bc62a8cad021200046b78d6d084a004467f8007000a01246b880391ad610245f1804721ee05840278d74808f004467f8047010500e665680491ae235b4071803917c5013e29591be8073004467f80391ae603740778c55021200046b78425002233fc04a8007000a14cc8df80f51aea066c0318efc809300046b7801119fe101c2028be3077a35aa01ccfc3167d0046002803900222f8c02490291ad501260008d6f006e00e603180ef18aa013c6b58045000235bc01c842703220254003807f17c602240248b3f00ba1b5c31c807910a643da044c0e5154501fe0278d6b00020d12024c04f009235aa031c5ab0b4a0442027c0ef18aa05fc2288be2809300046b78409009d00e66b98d75009200e40318011009e2bba036c76d10821a82031cd75000a06fa01ccd75000a06fc00380ef18aa35d403f8b3f0072039403c86350c7201b40248d6d00222f8c0298063195a063404481ab01f9018e6ba806d00222f8c0298097040601246b680011ade10941d0800701de315403f8b3f0072039403c86350da60f4c2f0863900c602540028ab7035e02240c5811f031e33b46b4811d1dfe12341828d770756155401981d30c3a042c08685c10281022604b80011ade10940318095000a190413d810301b2358c2218d770d7242746b0407f81e201b6002806d086a11646b580011ade149c01b406d9ad6000407d4049800235bc0028fd91ad600dc21f852708b10006731800117c6012467f806d002100060248cff029e35ac0758d71000210e421d8d6d1aea0f8428a808100fd0006000804919fe02740778c55000a045c0bc8ced098e057c2888f13003e0edc2cf9053015100060248cff01d635c40a78d6b1aea14540408b3f07ce0002024cd73023235c40448007029e35ac0b28b3f183218e4074805d02462f8c6b98005009232b47a1813d0342056c00d8ced012202dc0cb81951aea35a421d80bf06da3eba05bc41f013a001436b827b01b210f46bb86b90506358484e8d628093107c6b98049000e053c6b58165167e306431a864d0c7203a402e8005089235d429480b7017e33b413d809103261b5a024c0ef18aa041c084804882cb013c091c14f0245058622484950cae1b747f1414f81c62f8c0758010827b04747a140eb9ae6398c218813c81c7014c0028ef08113398c6b640119ae2094c0788d7101c6001c59f814f092218d431f84070dfa35bc7318d6d083e114c28980111aea02dc0444011800e1dc40088cff01d632b20a7cd71075a2bba09ec06d048e33fa091cd6b081a35c46b981198862091a044c0ef011103d60028fd3237e3aa2036c431000a01b459f845901ea013a036c1191ada10c40778c55000e001403681230c6a05fc5f18ef1036a11443e4801f098e43dc1fe8d75002232b40d38eff0f3608ec19d8df6824703940778c55007201b4003865300f2040487b411981de03f462a40f5823203d467f411981de12da08bc0ef18aa06940d58cff01fb) (ReplayFast.packedGroup 6 0x17b43b186cf020618141bb833f01d5040e630831c81f7001407891f3063a3b9c21581250a2103c60058ec91fae02ec7cc80a5000a435400685ab0aa203c426c852105c601f44ac80fb035e2c5458d88b281f7002c29084d905c640ac0bb863681e3002c2a885ab014a3ff43dd40bb89fe14041ea40358b0e16b429191090069019e2d68523221100d62c385ad08aa1a2400290d5001a00d418b831d025e019c300850110a6126c05d80010ab2368c68b8dd9112e0dd46e385711b3215944968205073902ee14f8e25042e00b40f4867e80cf161c0028035063a0c5c2d68455055a144418e812f0a4e1374069821910a6019c78e8101156900d62c385ad0a4613242c385ad0026115432385870d1216b400980ab0a4e1154006800501b21b640d581af197600d462c904701ce002c3fa404d809a2992033c92d125e18f448c40138a0222ec24d400d80ce0c7c033800d0aa2004c2988005014e135405d40eb8bfa0cbc19982d1152102ee3278f130f75019e00985310a5e149412285ad09b20e2c1c9861b0a19004e88480130b4a16ac295853308ae11540068f9b0aa207cc00284c91d92391405d810700d2019a05dc1870c360d9c7668369062e0c743c880d88027132400680bb0b5a154400280130b3617fc8fe8f6101d5004e05d80130b59019e29f8066817702ec0068551014a03ae18f87ba8177003400285ff04d247cc8fe407f855a1dea02dc03b09de299202cc511099247ca026c541007629a48f885810b12440a01dc5db0bc229a200fc9fd13e228042a085890965003600f8f3b001a007c525833b003e00ec3b580ff001a071c0d2861b0bfe04fc297850c8077169c00f400d801a007c1c885ff027e14bc00581370b2231ba006c01f07160e447268b0f057a00142a987a50a8a169c006813f080205a401d81390dc9007e00f804d071e39342d680eb0bfd013600f804d0b5a14c488440559a8a353a028cdab1aa2088c5b2404d803e0a840e281c3000a013402880d70295014600f81c3000a0a84026874301d64422026c0c90196168a00fc01f0b5a002c78e852b08aa1a2410d81c70daa068c0d0861b04360c7c01a877d061224bc47f88810d5e23ea01ac219217232ea00fc00b003e115c079831f006a154c88987ba806b3e5c00f8457063e03e40028035145a235c496812d15ee2ccc0244035800a004c2cd8fb71f2e007c22b831f01d603e406080bd025e16742c38541006a137429484fb15ee080c0f58a1c806b04bc2a0831f0b52129c1c284a70b760864000877d10ea246439f88fa803f04bc009859b0b3a161c00286d5038e14043da81a3063218642e285c30f2a154c045878f00021df443a892d123221ac47d4013800a2dbc1f581c6800b150c64d80fb0d9a004c02680510096016c01a800522d6230c5aa40058026013402d8b0f0a8601642d2813b0642418c0358457006a36b426a80fb00960154028801f0d9a0f7c64d84a70a6e001458f4035809a004c02d8dad161e150c02c81030096015407d86cd07be00d42d285330a5604ec831832100d601fc30f883a806b0134009805b1b5a00d42a180fb0096014436683df193616b41b084a7063e0424226405b806a150c009804d00b2040c07d85d9009607cc078801f00361b341ef8c9b07f6418c2d2810d1f620d840758535094e0c7c7a1805b07120c2405d88bc821b150c009804d00b2007c07d86cd07f6418c2d280f1006a040c025805500a20f7c08680658a76019429c410d8b4a04142c38c9b09ba001433b86ed0176257201ac5430026013402c80fb009601440f980f10d9a0f7c64d8035021a1694082814301ea089c033410d806a004c07d8543009a0164025805500a203c400f86cd07be04ec83183fb161e36b405f8325163d040e009801f0a8603ec36684870b2a418c1fd83ef093d00d62a18013009a0164025805500a203c407d86cd07be040c22b85330a62123c05f80350cb2164417d41038a86004c026804b03e603c407d86cd07be326c2d683610212019e0338908809b03c4009801d01f6150c36683df0016154c058804d00a60f0c253868e81fb0c9407040f1802607ec3ce40e18da2039441c4013810e004a05fc95b0142281c078834081770b0c3ad806923dd019e03484f88027004c03380fb0a860a3405d806b0afa42e479e800b1212256c05081f502922f641108bda8177004c07d80e1051a16b403385430d9a326c05d80f10d4602fc2538244817f42f424681051f5e0d8423a866081770cfc07d90bd051a16b42a1916b0d9a326c02d84dd03621234288810508ca3ebc1b08b1322f20c7c05f855101761df202dc13f01f6150c366832106463f7402d8ca281c3004c03385430b4a04ec8318f3d00d616c428e8321027d004e03380130b4a0fa2009c083002603ec2d68c9b06c2188c19f8b030f3a07cc2c390bd0406079c16282d71411004e041879d01f642f42a180130d06079c0c48ef1059245e2041c79d193602a2033c0fd00ca03f40338527010603ec2a186cd07be4424084408381f603f403385270b5a14a42a186cd07be326c0058553025e040c264828d020a12340a1839b09fa038485c877d0105040e07d85430aa603f403385270a521b341ef8c9b094e2ccc1e0831f1cde0a34082800507c9019e07e80fb0a861b341ef8c9b0206169429c8361094e)) (q (ReplayFast.packedGroup 6 0x37642048dce8057003400384d900ee004429c8017027e14dc2d5800500ce00ac00585510f9e02ec920402b89b247fc429812f005600ec01a8a8d009215341e1847b22ce01341838084805715448568f5d2482034c7168838802f136402c800d000e136400b807700560264201800b03e61f3c2f587590d5a2b2c05dc5c50b9a11a41864099801a001c26c801700ee001429c813f005614dc008812f0076012404c9167151a2be47ae881a813311f404282dd0aa644540ef84c903f902162f484e480ef14e42d28b770c36179c1a840178056001c00684d90a6e14e42d585a5000a0ffc0088017063601dc042812f01ca026423e80bb027e186c1908001056608144e440bb8a9e17a47e385ce8133003400385e509b20c6c0088005248217148868b7722ce0122042c4d9002e0014884831c80ef002c3be80e4802f001c00684d90a7216ac0088017001604bc072814d2212021200bc01709b2153c175805909e9005e0158007001a136429c845708aa005c01380c701923e3c09f8135248213d4028c05106f9005e00b802b09b2019c2258135099240aa033c4d900b3442418f4055863e3d5c581902a802f00ac003800d09b214e42d58011001600d4586855301ca12ec00b85cb0b861df408a813f062601461c0831e8057001c00684d90a7216ac0088551001604bc072802b029a1f54042404991622c1433d88c080570f0c003800d09b214e40088551001604bc7a780e50b5600d429b848308f60f042a685a5217209cc0158049009a171c0288055148a0d4430d40558aa203942dd8303170a01540fa852c809b173c31884e480570c6c3ec8686803f2e3c46b4013812e2c7c4124011800e003400280811e3a037c78f9131220e14e4523800b09b21b92003c013000e1484264400780561404002801307d6001c00f85ac800f00ac2808013000a0fac7ef8011000e13742d580fb03021a9402684d900ed00ae7ef80130022001c26e800500ce3dd401580fb0302013402c84d90a4201de6488099079a385a02cc0671eea004c7bb904d00b200aa033c0130022001c006800509fe152403385ad0e821834309828700ee0c7c1658fa105e502d658e8a048133026409740b385921f3204cca2d0c8a287203bc61309ba0c7418b812f00ee0cec2ff8521117d019e009801f8676392a009c01300ce001c26e8005003e04bc03b80990b3a183430980b3124225e40fa82ab16621a7474b82d9025a2322059c005025e02cc2308645125a262c0fa82ab019612d40b680b501761ac205ac00503ea180420b82d3073a0b1405a8804819707d438c80bb8d3e2cc2059cf6d23e2296448c8a6512de19142a085bf0ace1cd47b2409980ce004c003800521aa02648f8831f1bcd026626e800700ce007c09780990a8207ac49089790abe458c4dd40999fbe00140038067002604bc51683cd063e378203bc9fd13e207c44f3401f800a019c7b68013000e137434582f9025e00ec026802b07d616b42938dc300ee007c23089f080ef0aac3bd898e80573dd47bb85ac8027001c00290d5002600ac443807703623ddc2d683871bce302c2038dec80ef0014006915722120ce415c82cd035605dc075802d1fd900ae009800500ed004e00880bb005617fc280800d0166032c0098b8d22620262009c011002602ec06e40cb8022004c05d80cb01bb0d6418d82e0819702ec015800d0b4a4762059c011017600ac2ff8b2b172643e47a68a8d094d004e05d802b0bfe14040068013100e14f43a084a70b7602640828b2b1e9a2a3204ccf1f220e2a32033c011013202cc03380bb005502ce002800709ba0c7433b80b31db641a2059c00b01322cac2918011001a13fc28088bb0bce03648158ec908de10dc0828b8d01f50266002910901321a2c05980770b5902ce00280991f3e002c884831d002211547bb80d30356411c0714099800a442418e800b002213fc2808013117603648568099225203ec2d64099a0564652033c011000a03c4033807787d63dd2015c00d000a17f42918399007216b200cc0bd013608dc04b8019005207f403b885110e21f4454987e08023032c06380bd013602640028511002208dc1eb4011803200a40088e0903fa00d2008cb370676032c01583d9012e006404d800521aa17fc09f8e4b169a14841e281030eba080c6138814800f004406480290196031c28882150056161c1ec80270136026400280dd19ba05541ac8317063a1ffc0038869040a1f4201ac0c90052085401580cb07b202f400c8e53001621a442287d1071a2092008c1090b0e00d407d80e9025e001486a800d1fbe02cc27f85010a92004429e810d0ab200043d28a27052616ec33e410d9bb6376435e810c80233f7c09784d90d7a041c00885591bb63764086c407180102ce2c38fdf021200d407d80b3025e001426e82ad009a0f3434584c90a423772084c0b3063d041e149867c81d316ac01a40b3806a16ac7ef80050b0e00d407d80bb055a0af415c8339016606ac07440b3a212136419c82bd0572001408380eb059a02cc62c410785820af415c800507060e1c26c852106a617a481b824115ee394c442801b0b961042081cf9915bd03ee002800b01f609a415e81f90bfe04fc725831d0aa21ba408181b1104d040e29082bd001609a47cc80a5000a1f9c15390d50a9213fc21f807d0806) (ReplayFast.packedGroup 6 0x3365a58b4681972fac572822117f5021e043807c81932bc440c8ceb091102fe03b84750e9a2bfa05dce250fe609c205ac3510fe60e52051c5e706763afc1b38ebb1a6a06ac0518616815302d47938759015202ec58d8583105102ee8a78972816b3b6c4c18a95241902a627384e312ce1f7452b40998e82036430b82950b5902165558b5e80ff1df41c4805680ef0214458800b013222744588071000a22ac03b88af1e3e02a445985d30f42360431282ab00fd02a604c831f116201c444e8077115e1654243912520c642e4456833f1cc6000403c85d50442364a04cc08500ee08bc457408580e201dc457889506362c1c04488ac80ff08744444077916201a443088ac80e32204038825510f101c64408071110617c43ac85e706ce331c825887e80e3220400588811e4e1d640f986ad0f322c6c20b88790b0a331c43b805310fd01b638487070e0219cc3b787250a35019e1df840a80cb10ec0a9405d8b0a1e4a01dc5d50075016e2f9863280b31694423861480af01640f98057120e160448480690c550166005890880af242417389090f7e01a437988f1001618ac2c288e100a70b2405481e680a31614426404d912a268c4d0812d05ce322a024d1971381009601289c1000624a400cc2050636006201ac55120520fd2012c2bd067a0c6c057833f06a2006403185ff004a26f41d288cc804b00942d0887c804b175401288f50bd61d5c35b814705d10096102899b00ea46342558481025a2bca00fc7cf1c4a11da00cc0af06a20002009c33b056e1a4a008ce910ddd0036008800d0b4a1c3a006c00d0f8a04e2006c3430022004c0d1878102ce0c7486984fb09aa166c15187410aae03e418c87c5099e0864000859115f20032008c16709f6135400886ca8027059c27d84d50c3200462e281ef0995003662f8af3184608845664009867a438414285e706ba0092003c5631192007c2308b22800b003400380050ef200442534005800a00240978007161e1354009801917020394028804d079a00d4024404da14a1604264895b03ea1a0200cc009025e00ec00c8005000e135426480499eda012401d90a514a228e402e8a4c80930efc024401980120014852812f145a0ab42a085810e5a1572009c009025e00ec0098005001228b42c080070cc6137400c4013800a001c004812f00260f345c28a650b02198c26e805a806b090c72d4013800e135426480050012004c00384d50762221c4c780a11802001c5878339063d004e0028007161e00248528013125a01344c5833913fa07d41784013800e13542648009025e00ec2a085890aba1ccc3bf872f0e6e001c26a8013000a3db43e04013806a00240038013000a17242a980e708d6119428e805300ae173400684d50b8a1e342368b0f01c22bc429c84550b4a16ac07e805905160c8c1524059800e00242e6800d09aa17143c680350b9211ac23280130a3a154c029800501ce015c0b980e0809b361c0034013800e119426a811b002609bc5954013800e119425385510b9a003400384d50b8a1e34232846b08da172400485370a7a2bc47e280130c122c7c05f4035801a001c26a846508d611b42e48005020e005c5b785ad08aa00d429b84fd15e2442c064804d110e1a8c31b404d8c12481c31084510aa500d60038465094d006603f8a30801300140038b0f0012006419e831d068616042018034803300242fa8019163100d62fa8f3080330014098800b000e36b423280050b6e4904087813502ea0aea008c7c5000d0026003800500121f0c003800908ca002c0f985510806280c9204009800a002c0f9800709aa132473d90090b0a2582003c005001200d40268059000e002c0f9831d0592019c19d85f1016a1d64356870105a616fc4528311142d001e026800500b2002401a800b03e6019c15e8b6f001a00140048035001607cc026801100b2019c311833f057a0cf46ce8019078e001c11b8327053603d4032865b088a161c35d8a67016a0f345434067914a2c6c645813320f10166002800d000e016401a40658cbe208c18e404d806a002c0f9804d0b6a328202ccd35063a45641ac80558b4e186a026ca1b006b00140048011006a04bc0268051945a0f34532404d8b0204bc15a83cb147a012609986ea806b00d41fb8010806b00d40038009002234d409783cd170232444da83bf0a3d00d60978005202a00240038a1d145a281c51885410266117c86786ff175e0d3a008c00d000e004401585ab00c900ae84888530b59005e7d192071f4100460048011000e003400280170a760ffc2d5802b001615447ae8e0d1bfe102460a402b80562dd47068b6b00ea2b22015c8b91162007c44083bf16e636d41118dfd0aa2354a00bc4a700130044003800d000a136429c853710a6111c1ff85a50b56005c09f802b00120c6c0248035248201342e28af9063e2ddc58180cd107100d61dd8551001600d41448921125a24642dd810b00e101360289240801300046ec88091a2e2d6c6ef8de11b46025421381910012088403686391b8e194c63484831fb600046ec8d1716b6377c6d18dcf1982061404a8427007a058c0fb404980560044003800d09b214e442980170b5600141ff831b00aa002c144831f12420f3c48c91050216383a015c007001a136429c8853002e14dc00283ff0056120c0ea80591802))) (q (q (ReplayFast.packedGroup 6 0x1452e80f914b2423c10140f9801a0cec57580d1147229942fa8c11001226d2068c22f003e26d41638083136a000c102823b025629a40028fdd0086056419f8224801f29a4532800d23e22ba4001400d81a200143ce83e9073e07cc001858714d200ec00689b5082e1aac7188083001d00363ce81f903f62114164800d0592079c068c58114c902ee4b780051cb60e7c2648a650bea02ec57580b9147226d42c08c108177000c06480a3062e01dc3e780ba819b0d4403b40c986b200241b1409d8b02027205ac2ab079a34fa058ca6f1a1227c2055c00312420c5c04489ba814b29e40058a7903e6232c53985d5025a33ca049c5751a4e3e7202ac4a518dd014619c85e706362cd42e28397072a03fc02882b9093e015430d84d30b361b5202ac5030afd01461ca8397166a1ebc028839509ba0152029c00310ea012426f807680a3014404985e7072e0e5405a80af0ba206cc029800110ea118407f8b5101560292049c5e7016a00041cb81b3015e17440298093040a01442f38397072a02d4057893d0ba206cc029800110ea118407f80ab0142029660487131cba183421d816d20c60f5a028c3970366179c05785d100a60c541cb81b3072a179c05a80af0ba2014c04980510002081407f800b014a3b241ee8f051336163c2a8881c80a3179c2e88397036602bc029831511ea0e5c2f380af0ba206cc029831511d2246c2fb800b03e60142049c5e7000602c4049892502de2472058c9bd02de26da049c003058e024c3fe897c812705bc4c8897480a702d402980930006245c4b589911361024e2fb800100ee024c86b88e48127081477c89ae80ef26d4044891880a729544d68089122500667e5837b06722e8a006c23b0cda4192003c00511a2006446b858100620034451805303b2001c46040538032235c2fa889123de3a5c00688a300a608ac837889b1d722202029c01911ae17d4066805e8063164445c801911ae17d42c0874f0e0640ec4604019800600144688077001a228c00c803111b6014c15e868280a7224431688c0803300641464031801a228c2ca820d0062226a00cc071001a228c11780030032226a018c0710636022485c816b042d003600688c9000a234401888d70bee16041f9876f0e36388c4604031801a0dcc3d980030126161444885430f3a014c01880b100e20c7c044889a8127003446485d71d2e023c04988db112201c40fa80948127003446485f700f604ac44d889100462202006c0c911b603e406888d70b020034049409f863e027a07cc0f901a322e406488db001a23441b984a501a103e606488db01bb135c2ff84871c160c8424f40d1839604e459740cd83ea2202064c5f306e6001406488910b0a17ec36780cd1e6e2202064c5f30106235c2c085fb0d9e020c46b8581000a23441b98dbb063e226c04f824d09ae198c25480c8813f04e40e580cd01b9027654f872f0e661cdc3bf8f7a812b17cc178409391a2235c46084a901a2001a048ca1d145a1a64511408d8b060a6202ec05d011a1d6407c40118aa20042046c08d0e2a1ab434d809d013e04240f982d905a604a42df86ef0126024404a84b90fb5027e2db805c813b0274356808f8f3a07cc16982c50106079a046c08d012219ac047905a811b1ab434d809d00ba023400581f301261f5c20b80530fd5024e04780931b99027602e809f020a02744398f270eb219ac002904310b1041602e81050e721d6c2f8410584ae02540498104813b017404f8373063a0d9c04e41058a8216042b6409d84ae041c3ac873700ba027c1b9831d0bce00148928587020a027442c4105812a024c085409f813e041a07ccec104ad027e082810f01f20af408881db01060174005809f1f4e3d746db409fa212020c08b809f0a31045e25e81ee813f0af419c827500ba002c046832d02ea17a404f41118eb2017400581f30e2a1ab40488095082e1fc466984b881f303e42a191090122023c049828d022216c408b80e309822eea08bc111051a44242ba8e251cc6045c19584c103ad045e048808f1782116c5e44111851a150c2bb8fdd0a320cac19c85a713a503e6088805d000a045c08c80f90015046604a808f0126221c5f741178b622192088d109000a0ce41ac878907ae01740058b2b093e40ac35f832d03c22a5c25f8830821f08bc02e80050012002c086d06f01f31f9c07c9046801300144ed822f06a60b2419c82bd0c46067c7368abb0b5a00240ee410b8a8215ba084c00b00b904160828759020f17c402e410580ba002c0f9808f01261a6c3568cc7101604146e687d2820b017400581f3011a105c02987e48207137c71184610bc20f3438b40b99d7e12fc69a405d8172203c048800510ba410c3348e9d00ba040c427405d8172203c002885d208619cc02e886f0bea243202ec66f0de21a7c04a808f0126020c2a187df0b0a0964658805c82073ce442140fd9b9234641ba8da481f72fac60f8559182d02e600287b110ba06e407d885d109e025405c884281f70ce44218091011e2bac419813319ea416a07cc355144a455a037c06f15ee01da07ac78505fe0cca078c7d101121ffa075c3170f7500c6018854b0472038a074c2bd0dbd011659e8d15164a3104686804513bd039e3338b3d103e1d42071c5790c5215f2070c38922ce01da06fc8ff037a24a206ec5911881) (ReplayFast.packedGroup 6 0x29745118035198e1cbc563400d80160034013879d055a28b42c0805a801b002c48c879d001a03e45324027800a002c00184e700ce1b0c75187250e4e1b843868e21118a0eec0108027041629d201ac79d14fd00c62c0892c803f002418b801e804b000c0248205037a265200fc0051442007c012833b11410096002800b003e00040248025239a002406f8ecb0062217c0728d16806303946ed40258002000c10281011342113c042401f8016000c00480050486151c2a982170a8a0c5c000801f010200d401880251cc61d141c48079024e2232012c547042e154c2a28009062e007c0408243000a002c01a80310002000c01285ad04da250c5758039040a26841488c668073015c2b08c66804b151c10b85530a8a002418b801f0102090c002800b006a00c40124035810200042d5885f1c8a07543be80df008900c62d3912d00fd009600580090aa60c5c00f80810b86172c01085ad056e09b41308b690766024200fc0210f5a16ac2a9854500122194075401b91fe2b2407e4017863e00260048363003e005c064833d0bfe00c4826801b0a9e00d42a3800521c20c9c26d83a72339006e018904d006a111c0648005004a005c19e83f50042154c07b85cb0bfe3bc426d800b2232006c001817703a2011c198833f061626ec490809d14e900d62a8845107e900c618d8039057a032400f80310b4a0cf4057917306560c9c42d81dd2362110401a83891f3602041fa40398b0e007c85c80c900ae013418d80af00020cfc10280030d7628aa018c29d18e21f1a00fc005004a005c06482bd067a0dcc121847704ea020400f85511f4e1b7c3718f5d01b620b46db833f0b5a3f740f3858707e2398c162803100ae013410183d10072000c5188205044900e633b8151014900c62c38adb0c5e0b7c172827f00c205640c880b90d7613840524017867a17fc06482bd002e2a3c11b8031010636da00bc03f00a645cc01c801707ea17241de8552807300fc87081fb03f21a9c00bc0c9002e0cac15e803909a631c42ba91d48073020c01c403f807e45cc029c009063500fe19e8005209a446455d4017867a03a431180af03b2032415e90e1000a0d8c2508063027239b451283011dca16b400b85a32122024c2a18239007e03cc1fa855103f62e643f680571d1e02fa01fce590daa0df42694031857a2e5423b402980120062013ccc71499007618b80fe803300142f3807b045a337469a8367084644943a0859b1ce2003c03d80051002128400c84590132141430c836f035a0c7418b8cc5000637bc0664019801e0014250807b0186030400c854f2056411c78f801d006242140ab831f2425007603d831d059234d41b385cf098a32ea00cc0c10186003c00284a100f6481c005821504823db400c801d13ee466c5f0896f1316258c4ad85f508ba43aa00ec4a1063e46da00cc057121e24648e680e5007d003e05d8053002a01ec0028711001e006430580590b5a161c03b8027003a12a4043402783fa012c2548b988033005400780050016154c25485c909160c7c3b2400f80f6005405d8053019e43e438883c307821544005800f000615341dd8005004e22147248587005200642d7882a8053000c0458029012e27d452e81f50169025e04b8d4113cd025e1e686e6805303948e68e10804f002c7b680030776009c0ff90b900522f84045cf6d12de26044c585f50d8a3882014c06900ae275c4ad82ab01da472a013c00b0776009c034805713ae256c0fa8786804f009c4b7891913ce07d41558d42804f0f34144892d11da24a471085f50dc247ba007c0030aa200a404d8027012e02f441287d10fc22114007808b079a13ac56a40cf800a12a205dc053002a01ec00285a712be47cc77386170c2a142426b846515d60c8c2684077840601a44ac8cdb0032000a029c0150e2201ec2f3831d0b8a00147b6895f00a6135c26883851dfe13743088a21062e000c03b8001009202ec07283cd040a268205dcabf19821ea489089a080a701ec00a895f0b861c442f38317063a001405d80030bce161c306878f003201dc00083cd00a6377a05dc711062e0c740018005110a02442a887cf205601dc0008b2b00a603ac88c884702ba1b6c2ac8dde8123000c0488d491bb2379c5ae80e50ab2088c00087f31b49024600191f116d62b241e68d4716b6087c11180010fe6368a00cc203145a15040484015800a00542e285cd08ca006200ac0bb0aa2002c0039131019e00542fe847f045a0c6c5059212802b001400a80cf8176121488440bb9c7a001405d807b019e166c62c80d081a7119c7e040d18cca171c3f140cf80f6001405d8c5906b21eaa03dc0050f1201ec06780dd040d033e03d8e0b0b62121c2a1855301de3cf46d683fa80f7150c03d80cf0aa501ee70585b120f601ea067c2e300f7129c0028789090e01ec7128e0b1cc6165418b80011bba37c42ac80368177034c06b835f0b3a439a02ec05d03ed02e602e8ef6801f033c10a400d801a001452e8243017629a405c81d902b22464068800e817317cc2fd86cf13ce02e46dd89b481730b242f9833b10ae1d3c3b4873b1d2e38c404780b914c903e62fa800d067603e43a9874f0ed21cec74b8e31020a0b240518a6901733dec00140a3800a0cec2ff80b9014504164da8317082e07cc903890501ff01dc00140f99472)) (q (ReplayFast.packedGroup 6 0x154022800500a606f402f800d00c21cac3648f37003d002e005801c80f7002c04f4079801620f2003c00b000d01de0058b8a80e3002c05b406f80160392001c00b000501ae00591cc80d3002c287406780160562032c00b1581018e005859080c3002c852405f80163db202dc00b1cfd01660058a5c80af002c4fa4055801627f2029c00b14fd01460058928809f002c497404d8016258a024c00b1301011e005894a808b002c4c540438016263a01ec00b140100d60058a688057002c5414029801624f2013c00b12dd009600589188047002c47640158012005200fc00b12590056005898b002a41bc115892d0016003485281f500bd005600589c9125a002c006898b214a3db4011400d801600344fe801f0012005200fc00b003e0094526401f8016003401489fc801b00bc005800d000a29fa006c00b1392003452684e90d6619c40de80011a5a262a008c4650031002e00580270021002e0218413000a002c0f98011003e463c3ac86ad05b2222c0f98011003e463c3ac86ad05b204a47648b2916e200c400f8ec90a86038c01e85071e7a0f0c025803505c9004658e8001008a17c4015800520f200c400890610ec21ca40548ea2808b002c0f990088023002c0f98010808717c43ac86ad001607cc16c812d00e10106094803f8dde006201ec0191306138c8a7403980fa00c201bc9e7113e04b41738e7a806b169410090628033001401a801913d627c401b8035003e0294005803103e63c9c3ac87570d5a1c2c16989e31ece16fc75a89ec806f00d453189ee80330064537803714c629b201bc037003e029201bc01914de044c2f7801914de002c0f980310eb21d5c3b186ad0e161b3c169808f0b7a16fc4b98a5314d6106c75a891b0c0640f200cc037003e006401c801f014a06f401e83790d8e38c48a3403d803e00d419f8e8d08e606ea01cc0a5037a156c52c4037803200d480a8a75000225e42c191dd0161006600c801f014a00c479387610e5221b200cc035063a000400c80a51db617c43ac8aed05de25da01ac035000a00e42f8875b003602942f9800923de25ca01ac513007217c43b087290036029401b8aed006900de11780368073002401b8979000608bc837822d14ea08ac0528921011a07d439c80071d2e384a01bc037000a26ec01c84db221100e600489790376003c5808023124100de00d80a5001607cc00486f323ee24d201ac37f14d900c6018803500020bda01ac03100d217c43ad91ef003e00140188035000225544ae822f1282200c10140358062007c12a804c806300c44d0800112b601a42c28e65058e256c7b28056806300044ad805703ea00c44eb800112b601a441f906e806300044ad801900ae07d404a8a308057007c015802f80020062015c01b0639005e00280170bce006c00f831c804b272453285b3164d007e000807a802f005c04f401b8012005c157822d0635005e1ac80508027072c54c400d801e00060048005001a154401380130676028c26487cf062e0c740008017022e2bac01284a11a3a217c05380ea802f009c00980a3001a1f3c0048317063a000c0008017000a0124055801d0a82006c10282c70496015a00dc9a107e6040a00bc92d01122722009c027001a15442a781f903f6001419d80170026339416486a9005e006c17a87970d820ee412e802a8037001400680270676005c00982c919ca07ec0fc802f0d4e00242a8801b0b4a446470c8aeb09a61284596801e805f01940c181ee803748147d387ba802700342a881f906761ba40138009000a0c5c18e8001004a004c7e280811e0a3e6c0758d1b22f23454731806b07c2345a009c00d004e002418e855103f20cec3748317000200140128049214a005c0fd82430036004c0178371036207bc118401b848609ac0538d0d164a345401e801a805f0c5c002802f10be03ac731838900d500be18e8003062e00040788005004a01245e78b251a2a010400d8d0d0b56039c03580ea8037277c11083e700621d5447f4017801a15440fc833b0dd2009c00481fb000a005c06180c1018a0afc789802f062e0c741b8800101ea009413280eb1f8a3b9400d402f802e031406080c3017a0cec004800d0aa2153c0fd82c907be00d401b8265014e020407b83351ce6315c6618e2d005e19540704037806a005c06280bd07be009c7898005067612a401b84db0bfd00de006854f03f607e42a883a701a619546f24035801a07e42a8833b0dd200242b9913a802f00342a881f906761ba40138009000a3e9c00b80c701aa446478980eb06ca05c40598b830c11005e0068fa700263c142a881f906761ba4013800903f600140e68017062e0c741b8800101ea010c012825d00372c9468682210035005e0068fa70026005c19d80270012001467280d90a0e07bc01a825d0b56315c2588444806b0034013800519ca07e428381ef05b600240e68f050aa20cec37480351fa617fc26d83a701a61824067848b022a0c7c8e840358b5a005e00685510676009c00480050b4e16941f591b10bfe266478281cd09b63e7422080170952013c0374027801a002404183e9111e327409585991f4e03043a44025804a037a00fc31f039e015401b92111e65003600f80a30016000c0048005001a2a0c5008a3114d221b43928727198e1b8437d8a8a801b00140058003001a) (q (ReplayFast.packedGroup 5 0xc02380370b0a002c01e8005004a015a001c005001e00b400b8011015a002c00380030072010c01587a7003a02840098754800700b4005800d0012161401380490052005424b82130e4e0d2c1a486e10e1a1cc4001801b0b1609dc0188023008a00bc02e40098be6003c00880170ea61cac3788725002a002403083bb014200fc20a812907e2006443340098be617ec339800f095e002403b83bb00823252006c0750b0a17cc016800f0e561c94006803f077600542fd86cf0ea61a7c02d801f12720aac79b817f04b500560138855009100362f985fb0d6a1da4718812905b207cc001800d00420eec00f805a801b002c007800d002a327a016c0330016001401a80390b0a009c02485dd10aa1c9c386802d000500e60058585008500ce00585f7000a00d40198059037a43a2019c0330072002c00280350c4e000c01d8783001900ee0018b09051a006c0508c168073002c002864b005500ce00580270086118427685dd0ef61dcc721858707e201ca012c01d095d00262f984af00ee43fa003c009001e001c094800b00fa00140018023006600940134033803600cc02180490052007428b87250e4e1ab4386918305a900ce01180258b0a2122011c023009e0094028806b0b0a12ba003c00f000a001c2548054803f07d403a4007803e003c06782ed019e003c00580050c4e00d403e83bb00b6001c898802f16fd007e005800f00fa001400181f31d92431c81585510a9e0f7401f801f045e442401985e90096013401d8038809b169402990628077003c01a803b08f2173c16282d30d563a5c385802d23de009a016c01b0931007e0078551007e2cac02f800d001e002c0028627006a3b241ee8003021a00b43e781fd0096013400f8c17019601ba00fc077003e019a026c627006a00ec2d380fb00ee006c27b402d867244240168016805301242738026801f04e4002802900c6003c2528c49155a01a43fb8064805300a4004820f00520024002800f00c601c42528aad197a01e2014c00500f5003e00080050b0a01240058043009a017c2fc888b004e2c9c81d84e7005201b4117800e80fb17dc00b910880b701ac02d402d805a0b3c0f181e103521fba03ac01d009100ce019823f0af615f421e874a80e7418c0064067814200a200cc16d00310186880804880b7440401140558022005c244405388621d2a01ac05b0056137c01a403187da00c2022c073006100be03a803080370f34018401989a2006200bc4d70031003e0de8046801700c4017801b000200140018317001e005c8a88219001620042509222803f1184631401d889e00c200ac4dd0cc6019a006c001002a) (ReplayFast.packedGroup 0 0x1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31822 : (runProg 6 (evenMask 217) (s31822,get4 s31822 0) p31822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h38 h44 h64 h76 h84 h90 h93 h102 h107 h114 h116 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4366,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,(R Z5652 u124 124),Z921,Z921⟩,⟨(R Z1922 u102 102),(R Z6994 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3211,Z7800,Z3211,Z3211⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4766 u76 76) u84 84) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5849,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,(R Z7154 u44 44),Z2175,Z2175⟩,Z3500⟩,⟨⟨(R u71 Z369 71),(R Z5126 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,Z6745,Z1384,Z1384⟩,⟨Z2437,Z7415,Z2437,Z2437⟩,Z3708⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5296 u124 124),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1633,(R Z6880 u44 44),Z1633,Z1633⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7609,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4499 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5689 u100 100),Z976,Z976⟩,⟨(R u7 Z1986 7),Z7038,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4834 u76 76),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u71 Z1174 71),(R Z6063 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7197,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3545⟩,⟨⟨(R u65 Z428 65),(R (R Z5170 u84 84) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1475 93),Z6780,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2481,Z7454,Z2481,Z2481⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R (R Z5452 u100 100) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z6900,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2866,(R Z7689 u28 28),Z2866,Z2866⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4614 u107 107) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z5770,Z1072,Z1072⟩,⟨(R u71 Z2022 71),(R Z7072 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1228 120),(R Z6559 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2330,(R Z7250 u28 28),Z2330,Z2330⟩,Z3610⟩,⟨⟨Z497,(R Z5235 u100 100),Z497,Z497⟩,⟨Z1558,Z6810,Z1558,Z1558⟩,⟨(R u57 Z2518 57),Z7517,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3820⟩,⟨⟨Z783,(R Z5492 u124 124),Z783,Z783⟩,⟨(R u114 Z1746 114),Z6925,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7727 u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4695 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z7120,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨(R u7 Z337 7),(R (R Z5061 u84 84) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z6726,Z1358,Z1358⟩,⟨Z2403,Z7294,Z2403,Z2403⟩,Z3654⟩,⟨⟨Z548,Z5273,Z548,Z548⟩,⟨Z1589,(R (R Z6844 u28 28) u44 44),Z1589,Z1589⟩,⟨(R Z2637 u52 52),(R Z7568 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3863⟩,⟨⟨(R u65 Z843 65),Z5616,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z6955 u44 44),Z1819,Z1819⟩,⟨(R u57 Z3032 57),(R Z7753 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4451 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5671 u100 100),Z935,Z935⟩,⟨(R u38 Z1931 38),(R Z6998 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3234 u64 64),(R Z7814 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4772 u76 76) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5868 u115 115) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u122 122),(R Z7163 u44 44),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3506⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z6751,Z1388,Z1388⟩,⟨(R Z2449 u107 107),Z7420,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3715⟩,⟨⟨Z705,(R Z5306 u115 115),Z705,Z705⟩,⟨Z1638,Z6887,Z1638,Z1638⟩,⟨Z2836,Z7618,Z2836,Z2836⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4510 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z7048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,Z6099,Z1187,Z1187⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),Z7204,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,Z3550⟩,⟨⟨Z440,(R (R Z5176 u84 84) u124 124),Z440,Z440⟩,⟨(R u93 Z1485 93),Z6785,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2487,Z7469,Z2487,Z2487⟩,Z3762⟩,⟨⟨(R u71 Z745 71),Z5469,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z6906,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2914 120),(R (R Z7693 u28 28) u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4619 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,(R (R Z5781 u115 115) u124 124),Z1080,Z1080⟩,⟨(R u38 Z2031 38),(R Z7078 u44 44),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3388⟩,⟨⟨(R u71 Z325 71),(R (R Z4881 u76 76) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6713,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2339,(R Z7256 u28 28),Z2339,Z2339⟩,Z3615⟩,⟨⟨Z512,Z5243,Z512,Z512⟩,⟨Z1563,Z6818,Z1563,Z1563⟩,⟨(R u121 Z2550 121),(R Z7525 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3824⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5504 u124 124),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1767,Z6931,Z1767,Z1767⟩,⟨(R u121 Z2961 121),(R Z7735 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4704 u115 115) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R Z5816 u107 107) u124 124),Z1113,Z1113⟩,⟨(R u121 Z2119 121),(R Z7130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451⟩,⟨⟨(R u7 Z341 7),(R Z5066 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z6732,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,Z7302,Z2408,Z2408⟩,Z3666⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5278 u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1594 93),Z6856,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2741,(R Z7588 u28 28),Z2741,Z2741⟩,Z3873⟩,⟨⟨(R u65 Z851 65),(R Z5624 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6967 u44 44),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R Z7759 u28 28) u44 44),(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z3069 u107 107) u115 115) u124 124)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4466,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R (R Z5676 u100 100) u107 107),Z943,Z943⟩,⟨(R (R u38 Z1945 38) u46 46),Z7009,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z3256,(R Z7823 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4782 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5971,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,Z7173,Z2200,Z2200⟩,Z3517⟩,⟨⟨(R u1 Z401 1),(R Z5156 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1392,Z6757,Z1392,Z1392⟩,⟨(R Z2453 u107 107),Z7437,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3722⟩,⟨⟨(R u7 Z714 7),(R Z5431 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z6891 u28 28),Z1646,Z1646⟩,⟨(R Z2850 u56 56),(R Z7633 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4571 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u29 29),(R (R Z5707 u100 100) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2007 71),Z7055,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3339⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z6219 u44 44),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2313,Z7222,Z2313,Z2313⟩,Z3568⟩,⟨⟨(R u26 Z456 26),(R Z5210 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6789 u44 44),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2495,(R Z7483 u44 44),Z2495,Z2495⟩,Z3787⟩,⟨⟨(R u71 Z751 71),(R (R Z5476 u107 107) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2939 57),Z7707,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4644 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R Z5788 u124 124),Z1089,Z1089⟩,⟨Z2048,Z7088,Z2048,Z2048⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R (R Z4887 u76 76) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6717,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),Z7267,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3620⟩,⟨⟨Z519,(R (R Z5249 u100 100) u107 107),Z519,Z519⟩,⟨(R Z1579 u29 29),Z6832,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 (R u114 Z2602 114) 116),(R Z7530 u28 28),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3837⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5589 u100 100) u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1787,Z6938,Z1787,Z1787⟩,⟨Z3018,(R Z7742 u28 28),Z3018,Z3018⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨Z156,(R Z4716 u124 124),Z156,Z156⟩,⟨(R Z1124 u118 118),(R (R Z5830 u115 115) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7138,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u71 Z361 71),(R (R Z5090 u84 84) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z6737,Z1372,Z1372⟩,⟨Z2423,(R (R Z7358 u28 28) u44 44),Z2423,Z2423⟩,Z3675⟩,⟨⟨(R u93 Z637 93),(R Z5284 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1604,Z6860,Z1604,Z1604⟩,⟨Z2757,(R Z7592 u28 28),Z2757,Z2757⟩,Z3877⟩,⟨⟨Z859,(R Z5630 u124 124),Z859,Z859⟩,⟨Z1871,(R Z6978 u44 44),Z1871,Z1871⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7765 u28 28) u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4484 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5682 u100 100) u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R u38 Z1950 38) u46 46),Z7024,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7834,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4809 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z6043,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),Z7191,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3525⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6764,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7447 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u7 Z722 7),(R Z5446 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u128 128),Z6895,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 Z2855 120),(R Z7645 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4590 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R (R Z5759 u107 107) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z7063,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨(R u7 Z316 7),(R (R Z4866 u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1217 120),(R Z6435 u44 44),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2320 u46 46),(R Z7238 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3575⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5217 u115 115),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6796 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2504 u128 128),(R Z7502 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3805⟩,⟨⟨(R u14 Z771 14),Z5484,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1706,Z6919,Z1706,Z1706⟩,⟨(R u57 Z2944 57),(R Z7714 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4659,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R Z5794 u107 107) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7100,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3437⟩,⟨⟨(R u71 Z333 71),(R Z4900 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6721 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z7278,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3647⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5254 u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1583 93),(R Z6840 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2632,Z7552,Z2632,Z2632⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R Z5597 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6946,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3022 57),(R Z7748 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z4753 u76 76) u84 84),Z163,Z163⟩,⟨(R Z1128 u118 118),(R Z5837 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2163,Z7147,Z2163,Z2163⟩,Z3472⟩,⟨⟨(R u71 Z365 71),(R Z5098 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z6741,Z1376,Z1376⟩,⟨Z2429,Z7400,Z2429,Z2429⟩,Z3692⟩,⟨⟨(R u14 Z653 14),(R Z5290 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6869,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7598,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3881⟩,⟨⟨(R u114 Z897 114),(R Z5643 u115 115),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1914,(R Z6988 u44 44),Z1914,Z1914⟩,⟨(R u62 Z3181 62),(R Z7778 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4422 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z5667 u100 100) u115 115),Z922,Z922⟩,⟨Z1923,(R Z6995 u28 28),Z1923,Z1923⟩,⟨Z3231,(R Z7808 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4767 u76 76) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5852 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z7155,Z2177,Z2177⟩,Z3501⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1385,Z6747,Z1385,Z1385⟩,⟨Z2441,Z7416,Z2441,Z2441⟩,Z3710⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z5297,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1634,Z6884,Z1634,Z1634⟩,⟨(R u62 Z2781 62),Z7613,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4506 u100 100) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5691 u100 100) u124 124),Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z7043 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321⟩,⟨⟨Z285,(R (R Z4836 u76 76) u124 124),Z285,Z285⟩,⟨(R u71 Z1175 71),Z6067,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7198 u44 44),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3546⟩,⟨⟨(R u65 Z430 65),(R Z5171 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1476 93),Z6782,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2482,Z7461,Z2482,Z2482⟩,Z3757⟩,⟨⟨(R u71 Z739 71),(R Z5453 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),Z6902,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2877 u115 115),(R Z7690 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4615 u107 107) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5772 u124 124),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z7074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),(R (R Z4875 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z6639 u44 44),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2332,(R Z7252 u28 28),Z2332,Z2332⟩,Z3611⟩,⟨⟨Z499,Z5237,Z499,Z499⟩,⟨Z1559,Z6811,Z1559,Z1559⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7518 u44 44),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3821⟩,⟨⟨Z794,(R Z5499 u115 115),Z794,Z794⟩,⟨(R u114 Z1758 114),Z6926,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 Z2955 121),(R Z7729 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4701 u115 115) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R (R Z5810 u107 107) u115 115),Z1107,Z1107⟩,⟨(R u57 Z2099 57),Z7121,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3446⟩,⟨⟨(R u7 Z338 7),(R Z5063 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,(R Z6727 u44 44),Z1359,Z1359⟩,⟨Z2404,(R Z7297 u28 28),Z2404,Z2404⟩,Z3656⟩,⟨⟨Z551,(R Z5275 u124 124),Z551,Z551⟩,⟨(R u93 Z1590 93),(R Z6845 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2719,(R Z7578 u28 28),Z2719,Z2719⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R Z5617 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z6961 u28 28),Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z7754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4455,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5672 u100 100) u107 107),Z938,Z938⟩,⟨(R u38 Z1936 38),(R Z7000 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3235 u64 64),Z7818,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4774 u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5871 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u122 122),Z7164,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3508⟩,⟨⟨(R u1 Z395 1),(R (R Z5137 u84 84) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1389,Z6753,Z1389,Z1389⟩,⟨(R Z2450 u107 107),Z7427,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3716⟩,⟨⟨(R u7 Z707 7),(R Z5308 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z6888,Z1640,Z1640⟩,⟨Z2842,(R Z7623 u44 44),Z2842,Z2842⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4511 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5701 u100 100) u115 115),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z7049 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3331⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4842 u76 76) u100 100),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1193,Z6151,Z1193,Z1193⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z7205 u28 28),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3563⟩,⟨⟨(R u14 Z451 14),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u93 Z1487 93),Z6786,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2489,(R Z7470 u44 44),Z2489,Z2489⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R Z5471 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z6907 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7696 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4630 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5782 u115 115),Z1082,Z1082⟩,⟨(R u38 Z2032 38),Z7079,(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3390⟩,⟨⟨(R u71 Z326 71),(R Z4882 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z6714,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z7258,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3616⟩,⟨⟨Z514,(R Z5245 u124 124),Z514,Z514⟩,⟨(R Z1574 u29 29),(R Z6819 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2551 121),(R Z7526 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3825⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5505,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1770,Z6932,Z1770,Z1770⟩,⟨(R u121 Z2962 121),(R Z7736 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4706 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5818 u115 115),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z7131 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3452⟩,⟨⟨(R u7 Z342 7),(R Z5069 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z6733,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R Z7303 u44 44),Z2412,Z2412⟩,Z3670⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5280 u107 107) u115 115),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1595 93),Z6857,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2743,(R Z7589 u28 28),Z2743,Z2743⟩,Z3874⟩,⟨⟨(R u65 Z853 65),Z5625,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6968,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7760 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4474 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R (R (R Z5678 u100 100) u107 107) u124 124),Z954,Z954⟩,⟨(R (R u38 Z1946 38) u46 46),Z7017,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z3257,Z7824,Z3257,Z3257⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4783 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6015 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z7181,Z2204,Z2204⟩,Z3519⟩,⟨⟨(R u1 Z402 1),(R (R Z5157 u84 84) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1393,Z6759,Z1393,Z1393⟩,⟨Z2454,(R Z7440 u44 44),Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u7 Z716 7),Z5439,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z6892,Z1649,Z1649⟩,⟨Z2851,Z7636,Z2851,Z2851⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4583 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1051 93),(R Z5753 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),(R Z7058 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341⟩,⟨⟨(R u7 Z309 7),(R (R Z4848 u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R Z6311 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2316 u46 46),(R Z7223 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3569⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z5212,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6790,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2498,(R Z7491 u28 28),Z2498,Z2498⟩,Z3789⟩,⟨⟨Z758,(R Z5477 u107 107),Z758,Z758⟩,⟨(R u65 Z1701 65),Z6912,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),(R Z7708 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4646,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5789 u107 107),Z1095,Z1095⟩,⟨(R Z2055 u56 56),Z7090,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R Z4888 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6718,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R Z7268 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨Z531,(R Z5250 u100 100),Z531,Z531⟩,⟨(R u93 Z1580 93),Z6834,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7546,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3840⟩,⟨⟨Z811,(R Z5590 u100 100),Z811,Z811⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,⟨(R u57 Z3019 57),(R Z7743 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4203⟩⟩,⟨⟨⟨Z157,Z4719,Z157,Z157⟩,⟨(R Z1125 u118 118),(R Z5831 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7140,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u71 Z362 71),(R Z5092 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,(R Z6738 u28 28),Z1373,Z1373⟩,⟨Z2425,Z7378,Z2425,Z2425⟩,Z3677⟩,⟨⟨(R u93 Z641 93),Z5285,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,Z6863,Z1606,Z1606⟩,⟨Z2758,(R (R Z7593 u28 28) u44 44),Z2758,Z2758⟩,Z3878⟩,⟨⟨Z864,Z5634,Z864,Z864⟩,⟨(R u38 Z1879 38),(R Z6982 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7767 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4486 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u115 115),(R Z5683 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1977,(R Z7027 u44 44),Z1977,Z1977⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7837 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4811 u76 76) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z6047,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R Z7192 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3528⟩,⟨⟨(R u65 Z422 65),(R Z5165 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z6769 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7448 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R u7 Z723 7),(R Z5447 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),Z6896,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2859 120),(R Z7647 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4594 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1058 93),Z5764,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2018 71),(R Z7064 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨(R u7 Z317 7),(R Z4867 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z6455 u28 28),Z1222,Z1222⟩,⟨Z2321,Z7241,Z2321,Z2321⟩,Z3579⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5218,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6799,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2505 u128 128),(R Z7508 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3806⟩,⟨⟨(R u14 Z773 14),(R Z5486 u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,⟨(R u57 Z2945 57),Z7715,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4666 u124 124),Z88,Z88⟩,⟨(R Z1102 u30 30),(R Z5798 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z7102,Z2083,Z2083⟩,Z3439⟩,⟨⟨Z334,(R (R Z4903 u76 76) u124 124),Z334,Z334⟩,⟨Z1341,Z6723,Z1341,Z1341⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7283 u44 44),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3649⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5256 u100 100) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1585,(R Z6841 u28 28),Z1585,Z1585⟩,⟨Z2633,(R Z7557 u44 44),Z2633,Z2633⟩,Z3860⟩,⟨⟨(R u1 Z825 1),(R Z5612 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6948,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3029 57),(R Z7749 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4223⟩⟩,⟨⟨⟨Z164,(R (R Z4755 u76 76) u84 84),Z164,Z164⟩,⟨Z1129,(R Z5843 u115 115),Z1129,Z1129⟩,⟨Z2164,(R Z7148 u44 44),Z2164,Z2164⟩,Z3489⟩,⟨⟨(R u71 Z366 71),(R (R Z5100 u84 84) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,Z6742,Z1377,Z1377⟩,⟨Z2430,Z7404,Z2430,Z2430⟩,Z3694⟩,⟨⟨(R u14 Z654 14),Z5291,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6874 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7605,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3882⟩,⟨⟨(R u114 Z909 114),(R (R Z5645 u115 115) u124 124),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1919 u102 102),Z6989,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7787 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4434 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R Z5668 u100 100),Z926,Z926⟩,⟨(R u38 Z1925 38),(R Z6996 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z3232 u64 64),Z7809,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4769 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5864 u115 115) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z7157,Z2180,Z2180⟩,Z3503⟩,⟨⟨Z386,(R (R Z5130 u84 84) u100 100),Z386,Z386⟩,⟨Z1386,Z6749,Z1386,Z1386⟩,⟨Z2443,Z7418,Z2443,Z2443⟩,Z3712⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5303 u115 115),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1635,Z6885,Z1635,Z1635⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7614 u44 44),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4508 u100 100) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5692 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z7045,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322⟩,⟨⟨(R Z294 u78 78),(R Z4837 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,Z6075,Z1177,Z1177⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z7199,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3547⟩,⟨⟨(R u65 Z431 65),(R (R Z5173 u84 84) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1481 93),(R Z6783 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2484,Z7463,Z2484,Z2484⟩,Z3759⟩,⟨⟨(R u71 Z740 71),Z5466,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),Z6903,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7691 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4616 u107 107) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5773,Z1077,Z1077⟩,⟨Z2024,Z7075,Z2024,Z2024⟩,Z3385⟩,⟨⟨(R u71 Z322 71),(R Z4876 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z6675 u44 44),Z1235,Z1235⟩,⟨Z2334,(R (R Z7253 u28 28) u44 44),Z2334,Z2334⟩,Z3613⟩,⟨⟨Z500,(R Z5238 u107 107),Z500,Z500⟩,⟨Z1560,Z6813,Z1560,Z1560⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7522 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3822⟩,⟨⟨Z804,(R (R Z5501 u115 115) u124 124),Z804,Z804⟩,⟨(R (R Z1760 u100 100) u102 102),Z6927,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),(R Z7733 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5812 u107 107) u124 124),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z7124 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447⟩,⟨⟨(R u7 Z339 7),(R (R Z5064 u84 84) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1361,Z6728,Z1361,Z1361⟩,⟨Z2406,Z7299,Z2406,Z2406⟩,Z3658⟩,⟨⟨Z557,Z5276,Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z6847 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2735,Z7581,Z2735,Z2735⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R Z5621 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z6964,Z1825,Z1825⟩,⟨(R u57 Z3034 57),(R (R Z7755 u28 28) u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4462 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R (R Z5673 u100 100) u107 107),Z940,Z940⟩,⟨(R u38 Z1937 38),Z7002,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3254,(R Z7819 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z194,(R (R Z4775 u76 76) u107 107),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5959,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u122 122),Z7166,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3510⟩,⟨⟨(R u1 Z396 1),(R Z5153 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1390,(R Z6754 u28 28),Z1390,Z1390⟩,⟨Z2451,(R Z7434 u28 28),Z2451,Z2451⟩,Z3719⟩,⟨⟨(R u7 Z710 7),Z5309,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,Z6889,Z1643,Z1643⟩,⟨(R Z2848 u56 56),Z7624,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4512 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R (R Z5703 u100 100) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1996 7),Z7050,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3333⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4844 u76 76) u100 100) u115 115),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1203,(R Z6155 u44 44),Z1203,Z1203⟩,⟨Z2295,(R Z7217 u28 28),Z2295,Z2295⟩,Z3564⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5188 u84 84) u124 124),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u93 Z1490 93),Z6787,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2491,Z7471,Z2491,Z2491⟩,Z3784⟩,⟨⟨(R u71 Z748 71),(R Z5473 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z6909,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7698,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R (R Z4030 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4631 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,(R Z5784 u124 124),Z1086,Z1086⟩,⟨Z2035,Z7084,Z2035,Z2035⟩,Z3422⟩,⟨⟨(R u71 Z327 71),(R (R Z4884 u76 76) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z6715,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z7262,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3618⟩,⟨⟨Z515,Z5246,Z515,Z515⟩,⟨(R Z1577 u29 29),(R Z6829 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u116 (R u114 Z2589 114) 116),(R (R Z7527 u28 28) u44 44),(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3830⟩,⟨⟨(R Z808 u78 78),(R Z5508 u124 124),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1773,Z6933,Z1773,Z1773⟩,⟨(R u121 Z2963 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4707 u115 115),Z141,Z141⟩,⟨Z1116,Z5819,Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R Z7132 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3454⟩,⟨⟨(R u7 Z343 7),(R (R Z5071 u84 84) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,Z6734,Z1368,Z1368⟩,⟨Z2413,(R Z7322 u28 28),Z2413,Z2413⟩,Z3672⟩,⟨⟨Z599,(R Z5281 u107 107),Z599,Z599⟩,⟨Z1597,Z6858,Z1597,Z1597⟩,⟨Z2744,(R Z7590 u28 28),Z2744,Z2744⟩,Z3875⟩,⟨⟨(R u65 Z854 65),(R Z5627 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6972 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7762 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4476 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5679 u100 100) u107 107),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z7018 u44 44),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7827 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4801 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z6031,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z7185,Z2207,Z2207⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R Z5158 u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6760 u44 44),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z7445 u28 28),Z2463,Z2463⟩,Z3735⟩,⟨⟨(R u7 Z719 7),(R Z5441 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),Z6893,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2853 120),(R Z7639 u44 44),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3971⟩⟩,⟨⟨⟨Z35,(R Z4584 u124 124),Z35,Z35⟩,⟨Z1053,(R (R Z5756 u107 107) u115 115),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z7060,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨(R u7 Z312 7),(R (R Z4863 u76 76) u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1210,(R Z6335 u44 44),Z1210,Z1210⟩,⟨(R Z2318 u46 46),Z7227,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3570⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z5214,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6794,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2501 u128 128),Z7494,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3801⟩,⟨⟨(R u14 Z762 14),(R (R Z5479 u107 107) u124 124),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1703 65),(R Z6913 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),Z7712,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4654 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R Z5791 u107 107) u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2064 120),(R Z7097 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6719,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z7273,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3644⟩,⟨⟨(R Z540 u76 76),(R Z5251 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1581 93),(R Z6835 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2625,Z7547,Z2625,Z2625⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R Z5594 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z6941,Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R (R Z7744 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4730 u124 124),Z161,Z161⟩,⟨(R Z1126 u118 118),(R Z5833 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7145,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u71 Z363 71),(R Z5095 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,Z6739,Z1374,Z1374⟩,⟨Z2426,(R Z7379 u44 44),Z2426,Z2426⟩,Z3689⟩,⟨⟨(R u93 Z644 93),(R Z5287 u115 115),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,(R Z6865 u44 44),Z1614,Z1614⟩,⟨Z2761,(R Z7594 u28 28),Z2761,Z2761⟩,Z3879⟩,⟨⟨(R u26 Z875 26),(R Z5636 u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1897,Z6984,Z1897,Z1897⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7772 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4494 u100 100) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R Z5685 u100 100) u124 124),Z971,Z971⟩,⟨(R u7 Z1981 7),(R Z7031 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7843 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4826 u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z6051,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),Z7193,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3530⟩,⟨⟨(R u65 Z424 65),(R (R Z5167 u84 84) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6774,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7449 u28 28) u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3753⟩,⟨⟨(R u7 Z725 7),(R (R Z5449 u100 100) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u128 128),(R Z6897 u44 44),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2860 120),Z7668,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4602 u107 107) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1064 93),(R Z5766 u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2019 71),Z7068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨(R u71 Z318 71),(R (R Z4868 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),(R Z6535 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2323,Z7243,Z2323,Z2323⟩,Z3606⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5220 u124 124),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),(R Z6802 u44 44),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2506 u128 128),(R Z7512 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3809⟩,⟨⟨(R u14 Z774 14),(R Z5489 u115 115),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u38 Z1713 38),(R Z6922 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u57 Z2946 57),Z7718,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4143 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4667 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5800 u107 107) u124 124),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z7103 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨(R u7 Z335 7),(R Z5058 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,Z6724,Z1352,Z1352⟩,⟨Z2401,(R Z7287 u44 44),Z2401,Z2401⟩,Z3651⟩,⟨⟨(R Z545 u107 107),(R Z5257 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,(R Z6842 u28 28),Z1586,Z1586⟩,⟨(R Z2634 u52 52),Z7558,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3861⟩,⟨⟨(R u1 Z827 1),Z5613,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6952,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z3030 57),(R (R Z7750 u28 28) u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨Z165,(R (R Z4761 u76 76) u84 84),Z165,Z165⟩,⟨(R u7 Z1132 7),(R (R Z5845 u115 115) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z7152,Z2166,Z2166⟩,Z3495⟩,⟨⟨(R u71 Z367 71),(R Z5120 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,Z6743,Z1379,Z1379⟩,⟨Z2431,Z7412,Z2431,Z2431⟩,Z3696⟩,⟨⟨(R u14 Z657 14),(R Z5293 u115 115),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6875,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7607,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5648 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u102 102),(R Z6992 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z3209 126),Z7797,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4362 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4442,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,(R (R Z5670 u100 100) u124 124),Z928,Z928⟩,⟨(R u38 Z1928 38),(R (R Z6997 u28 28) u44 44),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z3233 u64 64),(R Z7812 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4771 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5865 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u122 122),Z7158,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3505⟩,⟨⟨Z387,(R (R Z5134 u84 84) u100 100),Z387,Z387⟩,⟨Z1387,Z6750,Z1387,Z1387⟩,⟨(R Z2448 u107 107),(R Z7419 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3713⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z5305 u115 115) u124 124),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1637,Z6886,Z1637,Z1637⟩,⟨Z2825,Z7615,Z2825,Z2825⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4509 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5698 u100 100) u115 115),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z7046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4839 u76 76) u100 100),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1182,Z6091,Z1182,Z1182⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),Z7203,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,Z3548⟩,⟨⟨Z436,(R Z5174 u84 84),Z436,Z436⟩,⟨(R u93 Z1484 93),Z6784,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2485,Z7465,Z2485,Z2485⟩,Z3760⟩,⟨⟨(R u71 Z742 71),(R Z5468 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z6905,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7692 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4618 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5779 u115 115),Z1079,Z1079⟩,⟨Z2030,Z7077,Z2030,Z2030⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R Z4879 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6699 u44 44),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,(R Z7254 u28 28),Z2336,Z2336⟩,Z3614⟩,⟨⟨Z503,(R Z5242 u115 115),Z503,Z503⟩,⟨Z1562,(R Z6814 u44 44),Z1562,Z1562⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7524 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3823⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5502 u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1765,(R Z6928 u44 44),Z1765,Z1765⟩,⟨(R u121 Z2957 121),(R Z7734 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4703 u115 115) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,(R Z5813 u107 107),Z1110,Z1110⟩,⟨(R u121 Z2117 121),(R Z7129 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3449⟩,⟨⟨(R u7 Z340 7),(R Z5065 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z6731,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,Z7300,Z2407,Z2407⟩,Z3663⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5277 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1592 93),(R Z6852 u44 44),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2740,(R Z7584 u44 44),Z2740,Z2740⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R (R Z5623 u107 107) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6966,Z1831,Z1831⟩,⟨(R u121 Z3057 121),(R Z7758 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4463 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R (R (R Z5675 u100 100) u107 107) u115 115),Z942,Z942⟩,⟨(R u38 Z1940 38),(R Z7005 u44 44),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3255,Z7820,Z3255,Z3255⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4780 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5963,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u122 122),(R Z7167 u44 44),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3512⟩,⟨⟨(R u1 Z398 1),(R (R Z5155 u84 84) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z6756,Z1391,Z1391⟩,⟨(R Z2452 u107 107),Z7436,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3721⟩,⟨⟨(R u7 Z713 7),(R Z5312 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,Z6890,Z1644,Z1644⟩,⟨(R Z2849 u56 56),(R Z7627 u44 44),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4570 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5704 u100 100),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z7054,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337⟩,⟨⟨(R u7 Z304 7),(R (R Z4845 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z6195 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2310,Z7220,Z2310,Z2310⟩,Z3566⟩,⟨⟨(R u14 Z453 14),(R (R Z5192 u84 84) u124 124),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6788,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2493,(R Z7479 u44 44),Z2493,Z2493⟩,Z3786⟩,⟨⟨(R u71 Z749 71),(R Z5474 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z6910,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2938 57),Z7705,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4643 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5785,Z1088,Z1088⟩,⟨(R u38 Z2041 38),(R Z7085 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3424⟩,⟨⟨(R u71 Z328 71),(R Z4885 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6716,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),Z7266,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3619⟩,⟨⟨Z518,(R Z5248 u100 100),Z518,Z518⟩,⟨Z1578,Z6831,Z1578,Z1578⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7528 u28 28),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3833⟩,⟨⟨(R Z809 u76 76),(R Z5588 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1779,(R Z6936 u28 28),Z1779,Z1779⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7741 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨Z155,(R Z4715 u124 124),Z155,Z155⟩,⟨Z1119,(R Z5821 u124 124),Z1119,Z1119⟩,⟨(R Z2131 u107 107),(R (R Z7133 u28 28) u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3455⟩,⟨⟨(R u7 Z344 7),(R Z5072 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,Z6735,Z1369,Z1369⟩,⟨Z2418,(R Z7355 u28 28),Z2418,Z2418⟩,Z3674⟩,⟨⟨(R Z625 u29 29),(R (R Z5283 u107 107) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1598,(R Z6859 u44 44),Z1598,Z1598⟩,⟨Z2745,(R Z7591 u28 28),Z2745,Z2745⟩,Z3876⟩,⟨⟨(R u65 Z856 65),Z5628,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6976,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7763 u28 28) u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4478 u100 100) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5680 u100 100),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R u38 Z1949 38) u46 46),Z7019,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7829 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z6039,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,Z7189,Z2209,Z2209⟩,Z3524⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6761,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7446 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u7 Z720 7),(R (R Z5445 u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u128 128),Z6894,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2854 120),(R Z7644 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4586,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1054 93),(R Z5757 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2013 71),Z7061,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨(R u7 Z315 7),(R Z4864 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),(R Z6411 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2319 u46 46),(R Z7228 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3572⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5215,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6795,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2503 u128 128),(R Z7497 u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3803⟩,⟨⟨(R u14 Z770 14),(R Z5483 u115 115),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1704 65),Z6918,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2943 57),Z7713,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4655 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u30 30),(R Z5792 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2076 120),Z7099,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3430⟩,⟨⟨(R u71 Z332 71),(R (R Z4899 u76 76) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6720,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2380 126),(R Z7274 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3645⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5253 u100 100) u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1582 93),(R Z6839 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2629,(R Z7548 u44 44),Z2629,Z2629⟩,Z3858⟩,⟨⟨(R u1 Z817 1),(R (R Z5596 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z6942 u44 44),Z1791,Z1791⟩,⟨(R u57 Z3021 57),(R Z7747 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4215⟩⟩,⟨⟨⟨Z162,(R (R Z4751 u76 76) u84 84),Z162,Z162⟩,⟨(R Z1127 u118 118),Z5834,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7146,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u71 Z364 71),(R (R Z5097 u84 84) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z6740,Z1375,Z1375⟩,⟨Z2427,Z7398,Z2427,Z2427⟩,Z3691⟩,⟨⟨(R Z647 u78 78),Z5288,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6866,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7596 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3880⟩,⟨⟨(R Z887 u50 50),Z5637,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1911,Z6985,Z1911,Z1911⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7777,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4351 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4495 u100 100) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R Z5686 u100 100),Z973,Z973⟩,⟨(R u7 Z1984 7),Z7035,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318⟩,⟨⟨Z247,(R (R Z4829 u76 76) u107 107),Z247,Z247⟩,⟨(R u71 Z1172 71),Z6055,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2214 u44 44),Z7195,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3531⟩,⟨⟨(R u65 Z427 65),(R Z5168 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6779,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7450 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u71 Z733 71),(R Z5450 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z6898,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2865,(R Z7688 u28 28),Z2865,Z2865⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4603 u107 107) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1067 93),(R Z5769 u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2021 71),Z7069,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨(R u71 Z319 71),(R (R Z4869 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),(R Z6543 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2325,(R Z7244 u44 44),Z2325,Z2325⟩,Z3609⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z5221,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1553,(R Z6808 u28 28),Z1553,Z1553⟩,⟨Z2507,Z7515,Z2507,Z2507⟩,Z3818⟩,⟨⟨Z777,Z5490,Z777,Z777⟩,⟨(R u38 Z1723 38),Z6924,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2947 57),(R Z7723 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R Z5801 u107 107),Z1104,Z1104⟩,⟨(R u57 Z2089 57),(R Z7118 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R Z5060 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,Z6725,Z1355,Z1355⟩,⟨Z2402,Z7293,Z2402,Z2402⟩,Z3653⟩,⟨⟨Z547,(R Z5272 u115 115),Z547,Z547⟩,⟨Z1588,(R Z6843 u28 28),Z1588,Z1588⟩,⟨(R Z2635 u52 52),(R Z7561 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3862⟩,⟨⟨(R u65 Z840 65),(R Z5615 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6953,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z3031 57),(R Z7751 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z4764 u76 76) u84 84),Z166,Z166⟩,⟨(R u7 Z1135 7),(R Z5848 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z7153,Z2173,Z2173⟩,Z3498⟩,⟨⟨(R u71 Z368 71),(R (R Z5125 u84 84) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1381,(R Z6744 u44 44),Z1381,Z1381⟩,⟨Z2435,(R Z7413 u28 28),Z2435,Z2435⟩,Z3707⟩,⟨⟨(R u14 Z663 14),Z5294,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6878 u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),(R Z7608 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3884⟩,⟨⟨Z917,Z5649,Z917,Z917⟩,⟨(R Z1921 u102 102),(R Z6993 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z7799 u44 44),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,(R Z4364 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31822 ok31822)
