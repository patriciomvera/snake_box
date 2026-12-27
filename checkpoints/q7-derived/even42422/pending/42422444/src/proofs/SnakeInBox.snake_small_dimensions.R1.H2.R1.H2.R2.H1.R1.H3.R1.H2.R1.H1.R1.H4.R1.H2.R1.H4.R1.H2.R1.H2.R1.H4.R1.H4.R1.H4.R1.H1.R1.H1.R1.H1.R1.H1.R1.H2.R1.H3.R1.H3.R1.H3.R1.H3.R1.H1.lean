import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s41183 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 7305631311597431685142) (lf 90117)) (node (lf 1318945) (lf 837769595309211702) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 1008918473160097832) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608357357961290) (lf 720658412006014998) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 109960827576454) (lf 3424567) (lf 7674755346455666966554) (lf 109960827576454)) (node (lf 88859811084653856798556166) (lf 1035933476740448320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543813) (lf 8634085127377715462188) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069))) (node (node (lf 5435957257) (lf 3539297) (lf 7305793449980110340134) (lf 5435957257)) (node (lf 130303739076749) (lf 1035947767908483083) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 9150503897146556252218) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 972852292611670024) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1261056276323008520) (lf 1008892084880637963) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11437512780695877238806) (lf 8043681221830785957916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 101553310987325458780586000) (lf 8634103157169387765832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 5903633724897170210836) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204359) (lf 3490073) (lf 7305676347593705472022) (lf 1204359)) (node (lf 123708011454623) (lf 1026920777309929483) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1035951066443415592) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 118759604838488) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 80999653353768227677749252) (lf 3473729) (lf 909828290536620064) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 1053952271081603083) (lf 2751782921) (lf 2751782921)) (node (lf 1035941177349128326) (lf 8412580088802280210486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808365607) (lf 6493992579054663139336) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1543675923) (lf 3457393) (lf 855785096081817648) (lf 1543675923)) (node (lf 7449600047) (lf 1117015860944044039) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 900825484362317888) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 666609716973174796) (lf 7315693613) (lf 7315693613))) (node (node (lf 120409073885339) (lf 105562176487464) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 9150593952646429409308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151171) (lf 8486529206778466173004) (lf 5839151171) (lf 5839151171)) (node (lf 140754200477880) (lf 7231817312605183361044) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 2483134469) (lf 3244321) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 6644097059) (lf 102260353220619) (lf 6644097059) (lf 6644097059)) (node (lf 5570650179) (lf 9150404810258172526636) (lf 5570650179) (lf 5570650179)) (node (lf 53332287299617) (lf 6051198663690790535176) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 139275) (lf 3260747) (lf 828753601907441700) (lf 139275)) (node (lf 102816082665643) (lf 1035940073810214988) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973352521) (lf 1026920777310191670) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1946329107) (lf 3375485) (lf 891820490707484740) (lf 1946329107)) (node (lf 4362477585) (lf 1117021358502264843) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 1116998268757917760) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 7305604284502109274124) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10477894764999764770828) (lf 125351036780555) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11585104751532957843482) (lf 1053936877918584872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232775721031) (lf 1053967664244621398) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753999085758) (lf 720657310548230164) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 73735) (lf 3391789) (lf 7305658335394219212826) (lf 73735)) (node (lf 6778331173) (lf 1116994970222805003) (lf 6778331173) (lf 6778331173)) (node (lf 11953940561512800755716) (lf 8633977040986658373676) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 3391835) (lf 6494019617145101828134) (lf 1433739)) (node (lf 59926403964941) (lf 126452897726550) (lf 59926403964941) (lf 59926403964941)) (node (lf 936859236700815496) (lf 8634112154473037873206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 991273) (lf 101164197330952) (lf 991273) (lf 991273))) (node (node (lf 100065692762246) (lf 774704900767711243) (lf 891820484667686980) (lf 100065692762246)) (node (lf 12550856883) (lf 7527091322972686172188) (lf 12550856883) (lf 12550856883)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 828755799320117260) (lf 1007699) (lf 1007699))) (node (node (lf 2214846491) (lf 900814488306286599) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 900825483422728232) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426882121) (lf 9150612004428334268512) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 972878684514615316) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 6125057705276382412822) (lf 155659)) (node (lf 2214830097) (lf 900819990092513334) (lf 2214830097) (lf 2214830097)) (node (lf 12819292335) (lf 1117004865827602472) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 936831194120192022) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 3440955) (lf 7674584212968361459744) (lf 352267)) (node (lf 127005875298467) (lf 1116998270033264704) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 9150611975841031946284) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 693629115714191368) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731940489) (lf 3506533) (lf 8781541983078813581350) (lf 9731940489)) (node (lf 1062944631225090188) (lf 1117012562409111563) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129207314784459) (lf 1116994970223034426) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458493610) (lf 5903624713299868942348) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 50031738724379) (lf 1035913683047514123) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 9150485866255372320796) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 9150639012831959007304) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040055) (lf 6493929535256949604372) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 3244315) (lf 7010555464011580047382) (lf 1335435)) (node (lf 123708011454609) (lf 1035927979182309430) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 1053967664244621352) (lf 141300197695649) (lf 141300197695649)) (node (lf 105784551419033653416149022) (lf 6124949611188743929864) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 95118293082253) (lf 3195205) (lf 7674728328156437577760) (lf 95118293082253)) (node (lf 3288670217) (lf 1117002668079775816) (lf 3288670217) (lf 3288670217)) (node (lf 4899528773) (lf 900819986804178998) (lf 4899528773) (lf 4899528773)) (node (lf 131407143526599) (lf 7674584199774221926408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 3359091) (lf 972878686393663536) (lf 10134659219)) (node (lf 16040468655) (lf 1035953265466703883) (lf 16040468655) (lf 16040468655)) (node (lf 51132727140365) (lf 8486403099391829803072) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726061) (lf 6272568601973985820684) (lf 15906726061) (lf 15906726061))) (node (node (lf 6862900449933387776138) (lf 109960491499560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 9150620974244193681436) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728707) (lf 9150621000632472748108) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 693635712783958036) (lf 1007707) (lf 1007707)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 972859989193064470) (lf 4630814725)) (node (lf 15235063971) (lf 981886982677020730) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 864785692227010604) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 828743704423596040) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385035) (lf 3391821) (lf 6494019616045590200356) (lf 385035)) (node (lf 102816082649251) (lf 1117004866834595916) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614661) (lf 8265123229802647207990) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913040425) (lf 828759097586614280) (lf 6913040425) (lf 6913040425))) (node (node (lf 10537312403) (lf 3473789) (lf 936857586492899398) (lf 10537312403)) (node (lf 864788446912544912) (lf 900805692213231644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 936861435992506508) (lf 9150566950839874437184) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 828750301761896460) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 126453166161960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 100061329932328) (lf 105015911211163) (lf 105015911211163)) (node (lf 47834326425623) (lf 8412724223781565628506) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 6272640663966070390804) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1122439) (lf 3522861) (lf 7453250302382673575962) (lf 1122439)) (node (lf 125905692565667) (lf 900825483422728203) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931139) (lf 8633995055385167888428) (lf 13758931139) (lf 13758931139)) (node (lf 7181459491) (lf 7305586267904576503816) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695879) (lf 3539291) (lf 828759099599880230) (lf 1695879)) (node (lf 59926403915789) (lf 128649974693899) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8043645209526441345082) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7453367386077380771848) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675913) (lf 819740903416971292) (lf 8781560015069509140550) (lf 1543675913)) (node (lf 12550824083) (lf 8486322014807327686684) (lf 12550824083) (lf 12550824083)) (node (lf 14027448519) (lf 1053952271081717832) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 8781415867995595816972) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 94567328825388) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 1026926274868150312) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510288969) (lf 9150621013826612281444) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 891794096388620308) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3293455) (lf 7231862349700968775702) (lf 548899)) (node (lf 53330676293661) (lf 918834388870463542) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 126450683002920) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410617757850) (lf 101165808181280) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1400971) (lf 3211583) (lf 7305658338692754096160) (lf 1400971)) (node (lf 1035927981061849222) (lf 981894678989979720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 7379535399074901999670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909249589412) (lf 7231844327605877866504) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10805715081) (lf 3457387) (lf 7305703380186586021930) (lf 10805715081)) (node (lf 3288719399) (lf 1026943867054456843) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 8634058113476532584506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893035) (lf 6493920523659648335884) (lf 893035) (lf 893035))) (node (node (lf 85232590831888008332066826) (lf 1116978478555529244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669463) (lf 1026906483659030556) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008921229322191048) (lf 1035940071327055948) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023607) (lf 7453160227091591118868) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597603) (lf 3375389) (lf 891813891356016662) (lf 1597603)) (node (lf 8265006124671624773776) (lf 1116992771199516683) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231119008) (lf 1117021358502264872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 7010393326728413020168) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3211591) (lf 7969885240535582031904) (lf 112710479093893)) (node (lf 32438613270563) (lf 981896874993221643) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 7010510420318724866056) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403111059) (lf 3375481) (lf 7305793455477668479024) (lf 10403111059)) (node (lf 12819226791) (lf 1117018060974129252) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 8043699256020504772672) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 7305586270103599759372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1286173) (lf 5771689995) (lf 1286173) (lf 1286173)) (node (lf 16644513974) (lf 864785690750451752) (lf 16644513974) (lf 16644513974)) (node (lf 14564352197) (lf 1035947767908483158) (lf 14564352197) (lf 14564352197)) (node (lf 893021) (lf 6493974571253223391252) (lf 893021) (lf 893021)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 7453205266386399789082) (lf 13221568645)) (node (lf 12013887651) (lf 1026922978950807610) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 8633941012189639344172) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 7969660047360073564168) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 647215) (lf 3178833) (lf 7010555471708161441828) (lf 647215)) (node (lf 8633859947400709554314) (lf 119852807929867) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9150566945342316298294) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121016361) (lf 7453277314084833198088) (lf 8121016361) (lf 8121016361))) (node (node (lf 2080563219) (lf 102263641554955) (lf 936859785516154954) (lf 2080563219)) (node (lf 105564995960976) (lf 1008892084880736284) (lf 105564995960976) (lf 105564995960976)) (node (lf 1695823) (lf 8634103152771341254720) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 7969714092754625363980) (lf 7449747505) (lf 7449747505))) (node (node (lf 86322065875085) (lf 136347495235595) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 1035927976698888232) (lf 104466155389082) (lf 104466155389082)) (node (lf 65426780905495) (lf 8486529214475047567450) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018049) (lf 6494019607249497178132) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3375413) (lf 7010555466210603302938) (lf 1122313)) (node (lf 1026915284114751620) (lf 981890280943468608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 1026915279752052780) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 675614717204676616) (lf 15369789635) (lf 15369789635))) (node (node (lf 7600842271574581133446) (lf 3277151) (lf 855785095410728998) (lf 7600842271574581133446)) (node (lf 11068532859376786243596) (lf 136348770959446) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 58829979623499) (lf 8043681238323460374586) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 7674737322161552801800) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5972877321) (lf 900805692213133323) (lf 1071965570348073030) (lf 5972877321)) (node (lf 20669939732) (lf 7379562406379015110684) (lf 20669939732) (lf 20669939732)) (node (lf 16040714439) (lf 8486484168583169130568) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 891813890684928012) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 1026915279751708683) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 109956934729768) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 675614719150833672) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 828753600967917590) (lf 1204357)) (node (lf 53330676293649) (lf 981884780365135883) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 1035947767908483112) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241869853) (lf 909820591472197674) (lf 6241869853) (lf 6241869853))) (node (node (lf 42334217707533) (lf 3350935) (lf 7453250305681208459296) (lf 42334217707533)) (node (lf 22542605918217) (lf 1026930675263766600) (lf 22542605918217) (lf 22542605918217)) (node (lf 927851487757353094) (lf 7527136373262611120182) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6913024071) (lf 7969714090555602108424) (lf 6913024071) (lf 6913024071))) (node (node (lf 14027071633) (lf 3285391) (lf 7969885246033140170794) (lf 14027071633)) (node (lf 4228243499) (lf 1035951068926492768) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 9150611983537613340730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 893029) (lf 7305577262904345001996) (lf 893029) (lf 893029))) (node (node (lf 102815008792731) (lf 94567328481320) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322663) (lf 8412697168098940895260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229322158224) (lf 9150566957436944203852) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161176) (lf 5903651739295679725588) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 101165136855062) (lf 1409359877)) (node (lf 2617548835) (lf 900822189384204346) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8264961094718503436332) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7969624018563054534664) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7526974222789667537028) (lf 3342663) (lf 936836689732173856) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 1026932871938015239) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416069) (lf 8486421108292781178934) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 7674593206973476683784) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161240211) (lf 3506553) (lf 7674755358550294872112) (lf 14161240211)) (node (lf 35737416605737) (lf 1117019160485757030) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 1008911876090413120) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 6125012663782550487052) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143888187405) (lf 123154362794024) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 981879282806915112) (lf 34638576050203) (lf 34638576050203)) (node (lf 14497235140) (lf 1035951066443415638) (lf 14497235140) (lf 14497235140)) (node (lf 17249001663) (lf 7305631310497920057364) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 3020202019) (lf 1053944576446644282) (lf 3020202019) (lf 3020202019)) (node (lf 55530505183301) (lf 8043681230626878980140) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589619360) (lf 5903633718300100444168) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 1302673) (lf 3359063) (lf 909828290805055524) (lf 1302673)) (node (lf 1417261) (lf 123154631229526) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 9150593966940080570422) (lf 119310502109321) (lf 119310502109321)) (node (lf 827433) (lf 891813890416492552) (lf 827433) (lf 827433))) (node (node (lf 84023517546408279781031942) (lf 136348770959367) (lf 1071971072872398928) (lf 84023517546408279781031942)) (node (lf 483379) (lf 7379472334386467536924) (lf 483379) (lf 483379)) (node (lf 7449747535) (lf 8043699260418551283784) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260282928) (lf 828753600296828940) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 87971467575436) (lf 837764097751072812) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244535) (lf 1008908577555300392) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777753) (lf 9150621008329054142554) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7674638249566820237332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79174032212100) (lf 3506485) (lf 936849887898239002) (lf 79174032212100)) (node (lf 1368103) (lf 1026926274868150283) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 8412697176895033917484) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 6125012661583527231496) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 3408225) (lf 936849888703545382) (lf 3288473613)) (node (lf 95119232770189) (lf 1026940570868416602) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 8633977048683239768122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900334283) (lf 7674755336560062316552) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5972959241) (lf 85770967367708) (lf 5972959241) (lf 5972959241)) (node (lf 30239992635415) (lf 8633941003393546321948) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750395977) (lf 8486511190180933402696) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 7453376395475658784780) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12819112095) (lf 1116987273641295879) (lf 12819112095) (lf 12819112095)) (node (lf 12953575607) (lf 1035937872303685672) (lf 12953575607) (lf 12953575607)) (node (lf 1794139) (lf 792710508485935116) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 6051252714582900473878) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 7674566193072293806102) (lf 286725)) (node (lf 35736342749213) (lf 837769590141796363) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325111) (lf 1026932871938015272) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 747680009770287126) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1138699) (lf 3522871) (lf 8781559990880253329434) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 1053947873035026443) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9150593961442522431532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 7305604282303086018568) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288604689) (lf 3195235) (lf 7453376409769309945894) (lf 3288604689)) (node (lf 792728653582860428) (lf 1053962166686400523) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509478091) (lf 981886979388653626) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 1071931485487611912) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269787) (lf 1008892087766876188) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 8265042150715703230492) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 9150611991234194735176) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 6051207677487115059220) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3522841) (lf 7453250300183650320406) (lf 1335431)) (node (lf 106113677893777) (lf 1026920779927552054) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1053965465221333032) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690001999) (lf 12349038686) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 81000833945388945089052676) (lf 3506497) (lf 972878685319921696) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 1117002666804314119) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 8633941017687197483062) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 828752500516749320) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812111379) (lf 3482023) (lf 891813893100847152) (lf 1812111379)) (node (lf 11879702699) (lf 1117015861950873696) (lf 11879702699) (lf 11879702699)) (node (lf 51132458688581) (lf 8043681241621995257920) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 8781316788803793485836) (lf 7315497005) (lf 7315497005))) (node (node (lf 102815008776339) (lf 105557411561483) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 8486529180390187106332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107586627) (lf 8634103159368411021388) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315055288) (lf 7305604288900155785236) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 4630618117) (lf 3277089) (lf 7969885235038023893014) (lf 4630618117)) (node (lf 11208532131) (lf 102263910219834) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 7379535393577343860780) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 6124985639985762959368) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 253969) (lf 3293515) (lf 7305658340891777351716) (lf 253969)) (node (lf 102815948431523) (lf 1053954470104891403) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 1035927976699150390) (lf 48933703852041) (lf 48933703852041)) (node (lf 843877) (lf 7305676339897124077576) (lf 843877) (lf 843877))) (node (node (lf 1946329093) (lf 3391869) (lf 909834889216999492) (lf 1946329093)) (node (lf 91880723694654925561987088) (lf 1117021359777448042) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306155323533) (lf 8265123235300205346880) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943823) (lf 7453178237092054122508) (lf 16040943823) (lf 16040943823))) (node (node (lf 85837127537679366701088780) (lf 125353654517800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11585104749883086422042) (lf 1116987273641295912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232775720983) (lf 1117018059967332438) (lf 52232775720983) (lf 52232775720983)) (node (lf 17181884606) (lf 6125057704176870785044) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 188423) (lf 3440941) (lf 7453232287984164061210) (lf 188423)) (node (lf 3020201989) (lf 1116994971498381370) (lf 3020201989) (lf 3020201989)) (node (lf 112713432342723) (lf 9150485875051465343020) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695883) (lf 3440987) (lf 828755801064947750) (lf 1695883)) (node (lf 26941055082509) (lf 126450683002891) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 9150620988537844842550) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 598057) (lf 7305766411889671651336) (lf 598057) (lf 598057))) (node (node (lf 100066162565254) (lf 774704907143184412) (lf 7674755369545411149892) (lf 100066162565254)) (node (lf 12282388643) (lf 8043600157037493141532) (lf 12282388643) (lf 12282388643)) (node (lf 7449731143) (lf 1008916274136924232) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 7305676342096147333132) (lf 1007667) (lf 1007667))) (node (node (lf 2214846487) (lf 900814492534374444) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 105558888153128) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973401673) (lf 9150621011627589025888) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 6272631657866327261206) (lf 286731)) (node (lf 4362346525) (lf 900819990360948790) (lf 4362346525) (lf 4362346525)) (node (lf 12819292319) (lf 119852807929896) (lf 12819292319) (lf 12819292319)) (node (lf 14698561738) (lf 972859991139221526) (lf 14698561738) (lf 14698561738))) (node (node (lf 614411) (lf 3473723) (lf 738678306127511584) (lf 614411)) (node (lf 127005875364007) (lf 918844280247222283) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 8634112148975479734316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 6125039683181291503624) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715085) (lf 3359083) (lf 8781559997477323096102) (lf 10805715085)) (node (lf 1062946280693858444) (lf 1117012563684425818) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410416439491) (lf 8265123232001670463546) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062978719843958954) (lf 6051198665889813790732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 50031738740763) (lf 1035913685531148316) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 8412634117704157593628) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 981896874993303628) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 828744804740546580) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3277083) (lf 7969786155846221561878) (lf 1597579)) (node (lf 864779649745649808) (lf 1053942377423388726) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 1117018059967332392) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393756454942) (lf 6272523563778688778248) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112710479126669) (lf 3227973) (lf 882793494203629600) (lf 112710479126669)) (node (lf 10920688686960707141640) (lf 112159246434380) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 40136939708425) (lf 8043681236124437119030) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 6272640657369000624136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403094675) (lf 3391859) (lf 1071957878195994672) (lf 10403094675)) (node (lf 11745452199) (lf 1035953267949748324) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 8633977051981774651456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 6493929530858903093260) (lf 15906676941) (lf 15906676941))) (node (node (lf 8043492070650799079562) (lf 112155286634507) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12886417590) (lf 9150638988642703196188) (lf 12886417590) (lf 12886417590)) (node (lf 1728659) (lf 9150639015030982262860) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 6051252713483388846100) (lf 1007675) (lf 1007675)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 6272613645666841002010) (lf 9463472261)) (node (lf 11476983971) (lf 1008908580441292858) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8043645201829859950636) (lf 13624729795) (lf 13624729795)) (node (lf 12986944727638820388896) (lf 7305577260705321746440) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 385031) (lf 3457357) (lf 828755800930730020) (lf 385031)) (node (lf 129205167055019) (lf 1117004865827602443) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125765) (lf 8412697182392592056374) (lf 119310502125765) (lf 119310502125765)) (node (lf 991335) (lf 7010555456314998652936) (lf 991335) (lf 991335))) (node (node (lf 10537312389) (lf 3506557) (lf 972886383511928902) (lf 10537312389)) (node (lf 105564995961004) (lf 918820090991149084) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062963875027697804) (lf 8412724209487914467392) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1076488969238724782) (lf 7231844329804901122060) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10478164982626875768844) (lf 128649974317067) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 102816351084699) (lf 981884780365135912) (lf 102816351084699) (lf 102816351084699)) (node (lf 65427317907527) (lf 8486511200076538052698) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105569) (lf 828753600833699860) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1237127) (lf 3178801) (lf 7674611231267590848538) (lf 1237127)) (node (lf 125905692565637) (lf 900825487919087680) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 9150503889449974857772) (lf 125907840311491) (lf 125907840311491)) (node (lf 106993846205060452603936802) (lf 7453160220494521352200) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1433759) (lf 3162463) (lf 7010555472807673069606) (lf 1433759)) (node (lf 11068532859376786292772) (lf 136347495612423) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 50033081294923) (lf 9150449853951027707962) (lf 50033081294923) (lf 50033081294923)) (node (lf 58830516477995) (lf 7674728314962298044424) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5972877333) (lf 837755296490422283) (lf 7969930297422576746566) (lf 5972877333)) (node (lf 837769598262853778) (lf 9150404801462079504412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16040730831) (lf 1117002666804428872) (lf 16040730831) (lf 16040730831)) (node (lf 13651140118577370775602) (lf 828759097855049740) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 4228112411) (lf 981879286095626284) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 1035933474257109032) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120967257) (lf 9150639028225121796196) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 7674755343157132083220) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 7305649325995941199894) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 100064618528822) (lf 4362346513) (lf 4362346513)) (node (lf 175926223028272) (lf 136347495612456) (lf 175926223028272) (lf 175926223028272)) (node (lf 120410617757850) (lf 936836691678330912) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1663115) (lf 3244351) (lf 7674593220167616217120) (lf 1663115)) (node (lf 1035927981531652230) (lf 981894679258415176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 8412553067204515938358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062975421309026468) (lf 7305631303900850290696) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879456905) (lf 3506539) (lf 7453277332776530870314) (lf 11879456905)) (node (lf 4228259887) (lf 1026943869671735392) (lf 4228259887) (lf 4228259887)) (node (lf 8634004080183119200394) (lf 9150566947541339553850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742821) (lf 828743704692031500) (lf 7315742821) (lf 7315742821))) (node (node (lf 85232590957989897477251082) (lf 1116978477548142603) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 1035913683047989276) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265082710607389065360) (lf 1117004865827684428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 7674521155976508391444) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 909828289865531414) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 1116992772475125814) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620231053472) (lf 7084369473998944649260) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690051153) (lf 7231754255613330292744) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 112711552835717) (lf 3227975) (lf 891800693458386976) (lf 112711552835717)) (node (lf 58827831877675) (lf 981896878281670732) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973286983) (lf 918834385313693750) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 7231871349203642138632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 3408249) (lf 7969876242132420296752) (lf 12013723795)) (node (lf 16040452263) (lf 1117018059967332363) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7453160222693544607756) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 9328836648) (lf 18143888236565) (lf 18143888236565)) (node (lf 136352328261814) (lf 900814488306286632) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564352149) (lf 1053962166686400598) (lf 14564352149) (lf 14564352149)) (node (lf 208915397443676) (lf 828750302298767380) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 7674566195271317061658) (lf 10000375941)) (node (lf 15235113123) (lf 1035930177937129530) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 9150449846254446313516) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 666607517949919240) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81605370723245044590002182) (lf 3211601) (lf 7305703376888051138596) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 119856096297046) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502125705) (lf 8412724203990356328502) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912811049) (lf 7674638242969750470664) (lf 6912811049) (lf 6912811049))) (node (node (lf 5838659603) (lf 105562176487435) (lf 972888582535184458) (lf 5838659603)) (node (lf 105564995944592) (lf 1026906483658653724) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 893009) (lf 6493992581253686394892) (lf 893009) (lf 893009))) (node (node (lf 88521223348365) (lf 136348770959400) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 1116992771199516712) (lf 102816283967642) (lf 102816283967642)) (node (lf 103367511432038939215151174) (lf 8634103167064992415834) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 828755799856988180) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2751602697) (lf 3391797) (lf 7453277323980437848090) (lf 2751602697)) (node (lf 125355399856260) (lf 981890277923356683) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713432342661) (lf 1035922479141011500) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 8781325793804024987656) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187857) (lf 3318163) (lf 882806693175001126) (lf 1187857)) (node (lf 97318390292645) (lf 1008926169741606923) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 8265042167208377647162) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 7969885227341442498568) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214764553) (lf 900805696709787676) (lf 2214764553) (lf 2214764553)) (node (lf 169328146415636) (lf 8043645193033766928412) (lf 169328146415636) (lf 169328146415636)) (node (lf 1712209) (lf 8634058121173113978952) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 909828289194442764) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 1026915282369413164) (lf 6375858207) (lf 6375858207)) (node (lf 12953575611) (lf 981894675969933352) (lf 12953575611) (lf 12953575611)) (node (lf 16711885001) (lf 101164197568520) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 6272586621870053474326) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 7305658333195195957270) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 981884783653765174) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 1053962166686400552) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 101166881923120) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143932933) (lf 3375425) (lf 828759099197227040) (lf 42333143932933)) (node (lf 2751782949) (lf 1026930672914726923) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 864791189785149494) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 720650713478463496) (lf 7449927751) (lf 7449927751))) (node (node (lf 14027202705) (lf 3309935) (lf 8781541985277836836906) (lf 14027202705)) (node (lf 7449468971) (lf 1053965467167572064) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 9150620990736868098106) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 7453151215494289850380) (lf 893005) (lf 893005))) (node (node (lf 120407194837147) (lf 100064618266664) (lf 120407194837147) (lf 120407194837147)) (node (lf 135801968320663) (lf 9150566931048665137180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008921229187940496) (lf 8412724216084984234060) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775325369) (lf 6051225691885624573972) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 2885984291) (lf 918836583665713163) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 8412535047308448284716) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 5534689829625983565832) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 972865486751203360) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 1026932871938015243) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9150503894947532996662) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 747672311242735624) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 891817192172601406) (lf 7748434236364146507923)) (node (lf 3288703017) (lf 1117019159478976523) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 1026926274868330560) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 6272586616372495335436) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129505521685) (lf 123151745089547) (lf 51129505521685) (lf 51129505521685)) (node (lf 32439015923739) (lf 1008900880973791272) (lf 32439015923739) (lf 32439015923739)) (node (lf 14497235092) (lf 1053965465221333078) (lf 14497235092) (lf 14497235092)) (node (lf 17248936127) (lf 7453205263087864905748) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 828752501724708890) (lf 13221666949)) (node (lf 6778298403) (lf 1053944574500093963) (lf 6778298403) (lf 6778298403)) (node (lf 11953832472922519257092) (lf 8265042159511796252716) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140752589553824) (lf 6051207670890045292552) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1433745) (lf 3408215) (lf 936849888569327652) (lf 1433745)) (node (lf 26941055131685) (lf 125353386082390) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 8486529194683838267446) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121000009) (lf 909828288926007304) (lf 8121000009) (lf 8121000009))) (node (node (lf 100615985488019) (lf 136348502523915) (lf 118759604600920) (lf 100615985488019)) (node (lf 417827) (lf 8412490002516081475612) (lf 417827) (lf 417827)) (node (lf 5302214727) (lf 8265060189303468556360) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 7305658327697637818380) (lf 1007735) (lf 1007735))) (node (node (lf 86321998758028) (lf 837764092583575563) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244527) (lf 1026922976333217832) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287348809) (lf 9150639022727563657306) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 855785094202769428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900799099506311300) (lf 3522869) (lf 972878684917268506) (lf 900799099506311300)) (node (lf 56628540153895) (lf 1026926277485690944) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369609413) (lf 8634058105779951190060) (lf 15369609413) (lf 15369609413)) (node (lf 15772442819) (lf 6272586614173472079880) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957261) (lf 3473761) (lf 972878685722574886) (lf 5435957261)) (node (lf 130303739125901) (lf 1026940568519524363) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291233317385855918090) (lf 9150485882748046737466) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130307900137643) (lf 909801897828368392) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1261056276323024916) (lf 85771235803164) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638307581975) (lf 9150449837458353291292) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448841) (lf 8634085142770878251080) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 7969885229540465754124) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 1116987274648551468) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 1053952271081603112) (lf 12953575599) (lf 12953575599)) (node (lf 51133398212635) (lf 675621316220600340) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 6125039690877872898070) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 7969714098252183502870) (lf 548869)) (node (lf 6509830175) (lf 837769595577647158) (lf 6509830175) (lf 6509830175)) (node (lf 12819325103) (lf 1035940071326973992) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 101165137092630) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 106507) (lf 3359035) (lf 828752502127362080) (lf 106507)) (node (lf 88859811120685952419553286) (lf 1116998269764829248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 8486529189186280128556) (lf 1630279) (lf 1630279)) (node (lf 13134568224772871192612) (lf 7453178234893030866952) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5436088337) (lf 3424613) (lf 7674737338654227218470) (lf 5436088337)) (node (lf 1062946280693907620) (lf 1117012562409111559) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120410282221763) (lf 1026922976333447226) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071986469458690250) (lf 5534689831825006821388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 32437673631771) (lf 1026906483658555403) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107957927) (lf 8412616103305648078876) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 8634112164368642523208) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 6124994653782087483412) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3162395) (lf 7674611229068567592982) (lf 1597575)) (node (lf 123705863938193) (lf 1035927978913873974) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 1117015860944044072) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001951) (lf 5460866824533992112136) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 101165807943712) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 1117002667811340360) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453701) (lf 9150449851752004452406) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7231862342004387381256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5570207763) (lf 3506545) (lf 909828291610361904) (lf 5570207763)) (node (lf 11879702695) (lf 1117015860944044043) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 5903633720499123699724) (lf 15906726117) (lf 15906726117))) (node (node (lf 120409073901723) (lf 105562444922920) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651826838) (lf 8634103132980131954716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586579) (lf 9150611993433217990732) (lf 6107586579) (lf 6107586579)) (node (lf 140754200232120) (lf 7453178241490100633620) (lf 140754200232120) (lf 140754200232120)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 7674755344256643710998) (lf 2483200005)) (node (lf 11476967587) (lf 981886982408585274) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 9150422824656682041388) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 6272559592575707807752) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 385041) (lf 3342667) (lf 7453232293481722200100) (lf 385041)) (node (lf 129204227498147) (lf 1053954472319729740) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436416009) (lf 1053942375477067830) (lf 5436416009) (lf 5436416009)) (node (lf 8121016421) (lf 7453250292487068925960) (lf 8121016421) (lf 8121016421))) (node (node (lf 237589) (lf 3416479) (lf 936856486981271620) (lf 237589)) (node (lf 106114751783085) (lf 774704900767809564) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 8412697187890150195264) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 7674539165976971395084) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164982626875818004) (lf 126452897726504) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911276715) (lf 900819985864507432) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106488855) (lf 1117019159478976598) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181819070) (lf 6272631656766815633428) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 319495) (lf 3457325) (lf 6494019610548032061466) (lf 319495)) (node (lf 6778363941) (lf 900825483422728199) (lf 6778363941) (lf 6778363941)) (node (lf 13490495683) (lf 8043699245025388494892) (lf 13490495683) (lf 13490495683)) (node (lf 7181492323) (lf 7010438362724686807048) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 3473755) (lf 7305676356389798494246) (lf 1302663)) (node (lf 59926672416805) (lf 126453166162006) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882211819656) (lf 9150639002936354357302) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925227) (lf 7453340364479616499720) (lf 1925227) (lf 1925227))) (node (node (lf 819742003734659206) (lf 819740903148535836) (lf 936856480941473860) (lf 819742003734659206)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 7449862223) (lf 1026930672914841672) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 918828887084204043) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935570974) (lf 981890277923356712) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8120901719) (lf 9150639026026098540640) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 7453376399873705295892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 6493992586751244533782) (lf 548875)) (node (lf 6509830173) (lf 918834388602028086) (lf 6509830173) (lf 6509830173)) (node (lf 7084410014100092207262) (lf 123151745466408) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14698561690) (lf 1071939182941552662) (lf 14698561690) (lf 14698561690))) (node (node (lf 1155211) (lf 3506491) (lf 6494001599448057430048) (lf 1155211)) (node (lf 819750800901554310) (lf 109960223178824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 9150620983040286703660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741859012) (lf 6493974564656153624584) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 11879456909) (lf 3391851) (lf 828759099868315690) (lf 11879456909)) (node (lf 1433647) (lf 1026943867054456839) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 8412697184591615311930) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 6124985642184786214924) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 50031738707987) (lf 1053928081825431563) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 9150503880653881835548) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 1008918473160179788) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 7010438369321756573716) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335443) (lf 3293467) (lf 855785094336987158) (lf 1335443)) (node (lf 1008894837821505680) (lf 1053942377691824182) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869299194036617376) (lf 1053968763756265512) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913153249393488019486) (lf 6493884492663606050824) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552868493) (lf 3342661) (lf 7453376406470775062560) (lf 112711552868493)) (node (lf 1400875) (lf 112155958018059) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 8265042165009354391606) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 6494001586253917896712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013707411) (lf 3424627) (lf 7305766433879904206896) (lf 12013707411)) (node (lf 12819226795) (lf 1053967664244621323) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939109294114947084) (lf 9150485886046581620800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 828744804203675660) (lf 15906676909) (lf 15906676909))) (node (node (lf 8043618172539944263818) (lf 112159514787880) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136352328261814) (lf 819749693805658152) (lf 136352328261814) (lf 136352328261814)) (node (lf 14698569923) (lf 1008926169741606998) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 6125039689778361270292) (lf 1007725) (lf 1007725)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 7231844337501482516506) (lf 10000343173)) (node (lf 12013854883) (lf 1026922978682372154) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 8265006130714777223212) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 7453151213295266594824) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 385055) (lf 3490125) (lf 7453250307880231714852) (lf 385055)) (node (lf 129205167022243) (lf 1117004867103031372) (lf 129205167022243) (lf 129205167022243)) (node (lf 110514274869385) (lf 8486484158687564480566) (lf 110514274869385) (lf 110514274869385)) (node (lf 843849) (lf 7231916385199915925512) (lf 843849) (lf 843849))) (node (node (lf 85771907383428) (lf 3539325) (lf 108863999950918) (lf 85771907383428)) (node (lf 97318457409680) (lf 85767678656540) (lf 97318457409680) (lf 97318457409680)) (node (lf 1062962225558880396) (lf 8634085138372831739968) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909393) (lf 7305631306099873546252) (lf 909393) (lf 909393))) (node (node (lf 88521223397525) (lf 128652189450280) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 1008906378532012072) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232641372183) (lf 8634085152666482901082) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 7305658332095684329492) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1368199) (lf 3244337) (lf 765696605356900378) (lf 1368199)) (node (lf 94569074278532) (lf 918839882200645643) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543875) (lf 981879282807259180) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 7674521149379438624776) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695903) (lf 3211615) (lf 7305703377987562766374) (lf 1695903)) (node (lf 11068532859376786292748) (lf 136348502523990) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 50032947060803) (lf 7527172404258653405242) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609034) (lf 882780300064096264) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214780937) (lf 837755301926486044) (lf 936857580453101638) (lf 2214780937)) (node (lf 3422855189) (lf 7379535384781250838556) (lf 3422855189) (lf 3422855189)) (node (lf 13893198023) (lf 8265123239698251857992) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7453277316283856453644) (lf 2023651) (lf 2023651))) (node (node (lf 6375596059) (lf 1008900880973791243) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 1116998268757737512) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120901705) (lf 9150639029324633423974) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 7969930269934786052116) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 7674584207470803320854) (lf 1106053)) (node (lf 6509830161) (lf 100064886964278) (lf 6509830161) (lf 6509830161)) (node (lf 175926223028256) (lf 1008926169741606952) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321755) (lf 972865488697360416) (lf 6510321755) (lf 6510321755))) (node (node (lf 1155085) (lf 3277119) (lf 747685505382268960) (lf 1155085)) (node (lf 8486322024707295297670) (lf 1008916276754251848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 9150422830154240180278) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757741613220) (lf 7453205256490795139080) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 14026940553) (lf 3539307) (lf 909828291207708714) (lf 14026940553)) (node (lf 7449485359) (lf 1035951068658057312) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478226456714) (lf 9150593969139103825978) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742797) (lf 7010429357724455305228) (lf 7315742797) (lf 7315742797))) (node (node (lf 85232590957989897410068490) (lf 1116978478823964700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841239) (lf 1116978477548617756) (lf 105015642841239) (lf 105015642841239)) (node (lf 941365585509941392) (lf 8265123241897275113548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 7969669061156398088212) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3440925) (lf 936849887629803542) (lf 1089541)) (node (lf 1008911880453062800) (lf 864793392096739386) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1153027619828400288) (lf 7379517379178834346028) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690051105) (lf 7305541231908302716936) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 112711552966797) (lf 3260743) (lf 7674755349754201849888) (lf 112711552966797)) (node (lf 58827831894059) (lf 1008918473160097803) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964745) (lf 8043699250522946633782) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161207443) (lf 3424633) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 16040583343) (lf 1117018061242564708) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323595) (lf 9150503900445091135552) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960551) (lf 7674521151578461880332) (lf 7449960551) (lf 7449960551))) (node (node (lf 18143888236557) (lf 119855827861544) (lf 18143888236557) (lf 18143888236557)) (node (lf 16644571321) (lf 918828887084204072) (lf 16644571321) (lf 16644571321)) (node (lf 14161584277) (lf 1117012562409111638) (lf 14161584277) (lf 14161584277)) (node (lf 2105581) (lf 7010483405318030360596) (lf 2105581) (lf 2105581)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 7969714100451206758426) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1035930175722176523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 7527172396562072010796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140752589619408) (lf 8781316786604770230280) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1187979) (lf 3244369) (lf 7453277329477995986980) (lf 1187979)) (node (lf 8633913990596238000266) (lf 123154362794070) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 8486511180285328752694) (lf 119311039013061) (lf 119311039013061)) (node (lf 991333) (lf 7969786148149640167432) (lf 991333) (lf 991333))) (node (node (lf 5838725143) (lf 9060401163) (lf 972891881070067792) (lf 5838725143)) (node (lf 1466419) (lf 1035913683047612444) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 9150620994035402981440) (lf 5436465223) (lf 5436465223)) (node (lf 892977) (lf 828752500785184780) (lf 892977) (lf 892977))) (node (node (lf 720662262378037388) (lf 819749699241558060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 900822184887795752) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103367511432038939215151126) (lf 9150612001129799385178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899282953) (lf 3424565) (lf 855785094605422618) (lf 4899282953)) (node (lf 1026915284114751620) (lf 1008911876090232843) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 1116987273641639980) (lf 15369576645) (lf 15369576645)) (node (lf 15772475619) (lf 5903651732698609958920) (lf 15772475619) (lf 15772475619))) (node (node (lf 1140957193) (lf 3342687) (lf 891813892429758502) (lf 1140957193)) (node (lf 97318390292621) (lf 1008926172627337306) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 8412616119798322495546) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407546245323) (lf 891787499318853640) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5972959253) (lf 918820090991050763) (lf 5972959253) (lf 5972959253)) (node (lf 20669825044) (lf 8412580074508629049372) (lf 20669825044) (lf 20669825044)) (node (lf 5436465225) (lf 9150566955237920948296) (lf 5436465225) (lf 5436465225)) (node (lf 1859763) (lf 936849886958714892) (lf 1859763) (lf 1859763))) (node (node (lf 10805829787) (lf 1035922479140667403) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 1008916274136809512) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930377) (lf 936823497538797576) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 7674593214670058078230) (lf 1597573)) (node (lf 106113677910173) (lf 1008906378532012043) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 1117012562409111592) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321693) (lf 108864000188486) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217674757) (lf 3408193) (lf 882806692772347936) (lf 42334217674757)) (node (lf 26940786663433) (lf 1035937874518523976) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 8043645207327418089526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 7674755355251759988778) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 1053965465221333003) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 9150639005135377612858) (lf 44535388921925) (lf 44535388921925)) (node (lf 892973) (lf 7674512144379207122956) (lf 892973) (lf 892973))) (node (node (lf 102814874558611) (lf 100064886702120) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 8412724189696705167388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 8634085144969901506636) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 6125012668180596998164) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4630585349) (lf 3178785) (lf 7453367393773962166294) (lf 4630585349)) (node (lf 2886000675) (lf 918836587893719098) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 8486322023603420708908) (lf 5033746499) (lf 5033746499)) (node (lf 53332555800609) (lf 5682263782215928414216) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7527046286980976582794) (lf 3195211) (lf 6272640672762163413028) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 1026932874555457612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166948361) (lf 981884780365398070) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108012517094375590) (lf 8781397851398063046664) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1220629) (lf 3187075) (lf 936853188446388286) (lf 1220629)) (node (lf 4362477613) (lf 1117019160754192486) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 1035933474257289280) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 828747003226963980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129505521677) (lf 123154631229480) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751532957909034) (lf 1026915279751708712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14094467220) (lf 1117015860944044118) (lf 14094467220) (lf 14094467220)) (node (lf 16577847487) (lf 7674566191972782178324) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 6272640667264605274138) (lf 13221798021)) (node (lf 3020234789) (lf 1053944576715079738) (lf 3020234789) (lf 3020234789)) (node (lf 97926681079912863791333380) (lf 8412616112101741101100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 6124994647185017716744) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1695889) (lf 3424599) (lf 7674728330355460833316) (lf 1695889)) (node (lf 26941055131661) (lf 125351037157387) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 8634103147273783115830) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 6778593321) (lf 936849886690279432) (lf 6778593321) (lf 6778593321))) (node (node (lf 819742003734659206) (lf 85764591550475) (lf 7674737355146901635140) (lf 819742003734659206)) (node (lf 417811) (lf 9150359765465805717532) (lf 417811) (lf 417811)) (node (lf 6375989323) (lf 8412634141893413404744) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453232280287582666764) (lf 974947) (lf 974947))) (node (node (lf 87971467526284) (lf 837764098019508268) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356244511) (lf 1053944574500093992) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769431) (lf 8486529217773582450784) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 909828289731313684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900799099506311300) (lf 3359031) (lf 7674728324857902694426) (lf 900799099506311300)) (node (lf 56628540203047) (lf 1035933476472012864) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 9150566939844758159404) (lf 13758931077) (lf 13758931077)) (node (lf 15772442787) (lf 828747002958528520) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731785) (lf 3490145) (lf 101166210596902) (lf 2214731785)) (node (lf 97318390243469) (lf 1026940571136852058) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7969930263337716285448) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1261056275651919880) (lf 981870486713761803) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11437512784544503578662) (lf 7527172387765978988572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223437) (lf 9150593976835685220424) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 909804096851623948) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095707) (lf 1116987273641295883) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 1117002666804314152) (lf 12953575583) (lf 12953575583)) (node (lf 52232909840411) (lf 693635714730115092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 6493974572352735019030) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 720658410059857942) (lf 548871)) (node (lf 53330676293663) (lf 864791193073483830) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 1053954470104891432) (lf 12819325087) (lf 12819325087)) (node (lf 104576584816600607743361050) (lf 855766400827375638) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 221195) (lf 3391803) (lf 7231862355198526914592) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1116998268757737483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 8634103141776224976940) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681093) (lf 7674539163777948139528) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5436219409) (lf 3457381) (lf 7969885243834116915238) (lf 5436219409)) (node (lf 1062946280693907596) (lf 1117012563415990362) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129206375243971) (lf 1035930175722405946) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690218) (lf 5682263784414951669772) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 32437539397651) (lf 1026906486276390940) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107957911) (lf 8633977032190565351452) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 9150620998433449492552) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 6272568606372032331796) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3195163) (lf 828759098526138390) (lf 1204363)) (node (lf 123708011454621) (lf 1035927976698888203) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 1035953265466703912) (lf 141300197695665) (lf 141300197695665)) (node (lf 52232909938767) (lf 6051162634893771505672) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81000834017453136398098442) (lf 3547567) (lf 7305793446681575456800) (lf 81000834017453136398098442)) (node (lf 2751766537) (lf 1117002666804314123) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 7527172402059630149686) (lf 48933166964805) (lf 48933166964805)) (node (lf 65427854647335) (lf 7305649318299359805448) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812127763) (lf 3539313) (lf 936849889374634032) (lf 1812127763)) (node (lf 12819243183) (lf 1117015862219309152) (lf 12819243183) (lf 12819243183)) (node (lf 44535388872717) (lf 8412616123096857378880) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 6051207673089068548108) (lf 15906726093) (lf 15906726093))) (node (node (lf 120409073868947) (lf 109960223064104) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 9150611967044938924060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794259) (lf 8634112166567665778764) (lf 1794259) (lf 1794259)) (node (lf 1007723) (lf 7969687075554907602964) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 7969930271034297679894) (lf 4630683653)) (node (lf 12013838499) (lf 981886979388424203) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 7379562415175108132908) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600452128) (lf 6493920521460625080328) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 647185) (lf 3375437) (lf 7674593222366639472676) (lf 647185)) (node (lf 129205167038635) (lf 1117004865827602439) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973286921) (lf 1116992771199778870) (lf 5973286921) (lf 5973286921)) (node (lf 6913040457) (lf 765686709752250376) (lf 6913040457) (lf 6913040457))) (node (node (lf 172037) (lf 3441021) (lf 972885284000301124) (lf 172037)) (node (lf 106114751766673) (lf 864776894657396764) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027697860) (lf 8634058116775067467840) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 7969687071156861091852) (lf 16040911055) (lf 16040911055))) (node (node (lf 10478164982626875817996) (lf 126450682626059) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105015911276699) (lf 918834384642424872) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641470535) (lf 1117021358502264918) (lf 52232641470535) (lf 52232641470535)) (node (lf 16510730430) (lf 6493992585651732906004) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 581639) (lf 3506477) (lf 828755800259641370) (lf 581639)) (node (lf 88255274378863047984037892) (lf 900825487650652224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571876035) (lf 8265060173910305767468) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181459523) (lf 7231799291609604079624) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433735) (lf 3490139) (lf 8781415882289246978086) (lf 1433735)) (node (lf 59926672416781) (lf 128651921014870) (lf 59926672416781) (lf 59926672416781)) (node (lf 972891882211803272) (lf 7379562422871689527354) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 59930564976683) (lf 7305793433487435923464) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214780949) (lf 819740897712504843) (lf 7969903275824812474438) (lf 2214780949)) (node (lf 12550824099) (lf 8412535038512355262492) (lf 12550824099) (lf 12550824099)) (node (lf 14027448523) (lf 1035937872303800392) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7674611223571009454092) (lf 811059) (lf 811059))) (node (node (lf 6375612447) (lf 94567060389932) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893935505438) (lf 1008911876090232872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769417) (lf 8634112179761805312100) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 7674737328758622568468) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 828752501456273430) (lf 286739)) (node (lf 53328528777233) (lf 918834384642424843) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 125351037157416) (lf 1581121) (lf 1581121)) (node (lf 14698496154) (lf 909811795379175450) (lf 14698496154) (lf 14698496154))) (node (node (lf 1269899) (lf 3522875) (lf 828753601639006240) (lf 1269899)) (node (lf 1035923583015338118) (lf 109960491614280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9150638997438796218412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757741858980) (lf 828750301493461000) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 14026940557) (lf 3441003) (lf 7010555475006696325162) (lf 14026940557)) (node (lf 3288719403) (lf 1026943869403299936) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 8486484160886587736122) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613))) (node (node (lf 85231410240267290920763402) (lf 1053928084040663068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802102669479) (lf 981870486714236956) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085524113) (lf 1026932871938097228) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023655) (lf 7305586274501646270484) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3326235) (lf 882806692101259286) (lf 1597587)) (node (lf 1008911880453079196) (lf 1116992772206690358) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119024) (lf 1117019159478976552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913148743045081579550) (lf 828739306377019400) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 95118293049477) (lf 3162439) (lf 7674737335355692335136) (lf 95118293049477)) (node (lf 32438747504683) (lf 981896878013235276) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416071) (lf 8633977046484216512566) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941383) (lf 828753600028393480) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161191059) (lf 3252619) (lf 7453340386469849055280) (lf 14161191059)) (node (lf 16040452267) (lf 1053967666459263076) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939107644646129676) (lf 918839882871832640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 7231799293808627335180) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043618172539877081226) (lf 9060401192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136352328261814) (lf 837764092583575592) (lf 136352328261814) (lf 136352328261814)) (node (lf 14698569875) (lf 1026940568519524438) (lf 14698569875) (lf 14698569875)) (node (lf 1007709) (lf 6272613642368306118676) (lf 1007709) (lf 1007709)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 7305631313796454940698) (lf 11074084997)) (node (lf 15235080355) (lf 1026922976333217803) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 8412580083304722071596) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 7674512142180183867400) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647199) (lf 3539277) (lf 828759099465662500) (lf 647199)) (node (lf 6862972516324592599178) (lf 119855827861590) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013063) (lf 8634058111277509328950) (lf 119311039013063) (lf 119311039013063)) (node (lf 843817) (lf 7305703361494888349704) (lf 843817) (lf 843817))) (node (node (lf 1237015) (lf 3383707) (lf 1071965575314260038) (lf 1237015)) (node (lf 864788446912544912) (lf 981870486713860124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1062963875027648652) (lf 9150593972437638709312) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909361) (lf 7453205258689818394636) (lf 909361) (lf 909361))) (node (node (lf 88521223397517) (lf 136348502523944) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 1026920777309929512) (lf 104466155454618) (lf 104466155454618)) (node (lf 65427317907479) (lf 9150593986731289870426) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249018081) (lf 7453232284685629177876) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1630343) (lf 3260721) (lf 828759098794573850) (lf 1630343)) (node (lf 125355869642914) (lf 105562176667712) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758963909) (lf 1008900880974135340) (lf 13758963909) (lf 13758963909)) (node (lf 15772459235) (lf 7969669054559328321544) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695919) (lf 3244383) (lf 7674638259462424887334) (lf 1695919)) (node (lf 11068532857727317475340) (lf 136347495612427) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 58829040083011) (lf 900822185827434554) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176133265261609002) (lf 7453376393276635529224) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5972959255) (lf 864776894657298443) (lf 972886377472131142) (lf 5972959255)) (node (lf 20669939748) (lf 9150422815860589019164) (lf 20669939748) (lf 20669939748)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 882806691430170636) (lf 2023635) (lf 2023635))) (node (node (lf 4228112407) (lf 1008900883859898412) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 918844280247222312) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272265) (lf 666607519896076296) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 8781587009179482718228) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 6494001593950499291158) (lf 1138821)) (node (lf 6510092321) (lf 981884783385329718) (lf 6510092321) (lf 6510092321)) (node (lf 1441187619047604256) (lf 1026940568519524392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869901) (lf 792723702625468452) (lf 6241869901) (lf 6241869901))) (node (node (lf 42333143965709) (lf 3309887) (lf 7305676353091263610912) (lf 42333143965709)) (node (lf 26940786663461) (lf 1008916274136809483) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 7379562420672666271798) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455))) (node (node (lf 11879587985) (lf 3260783) (lf 972878685991010346) (lf 11879587985)) (node (lf 3154468903) (lf 1035951066443415563) (lf 3154468903) (lf 3154468903)) (node (lf 8634058123378647646346) (lf 8634103149472806371386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742765) (lf 7231790286609372577804) (lf 7315742765) (lf 7315742765))) (node (node (lf 87421711769747) (lf 94560953106443) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 8265123215508996046876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322190992) (lf 8412697194487219961932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147481) (lf 675621314274443284) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 872488965) (lf 3473693) (lf 972878684648833046) (lf 872488965)) (node (lf 1335331) (lf 900822189115768890) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 819749695953223724) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7453115184498247565320) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 7969930276531855818784) (lf 6346382602072256233604)) (node (lf 58827831861283) (lf 1008918476045942860) (lf 58827831861283) (lf 58827831861283)) (node (lf 4899528713) (lf 8265060179407863906358) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846534) (lf 7453232278088559411208) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013756563) (lf 3449251) (lf 7969885249331675054128) (lf 12013756563)) (node (lf 1450033) (lf 1053968763756265483) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 981890277923536960) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960527) (lf 6051225687487578062860) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944730714125) (lf 119856096297000) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 94563771711528) (lf 1531963) (lf 1531963)) (node (lf 14564237461) (lf 1026943867054456918) (lf 14564237461) (lf 14564237461)) (node (lf 2097388) (lf 7231844334202947633172) (lf 2097388) (lf 2097388)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 6272631660065350516762) (lf 13221601413)) (node (lf 1351717) (lf 1035930178205564986) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 900814489246040108) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 5682272789415183171592) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1187975) (lf 3342673) (lf 7674638258362913259556) (lf 1187975)) (node (lf 8633913991695749628042) (lf 123151745466379) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 8634085132875273601078) (lf 114912455598217) (lf 114912455598217)) (node (lf 827465) (lf 882806691161735176) (lf 827465) (lf 827465))) (node (node (lf 5838921751) (lf 126452897726475) (lf 114361558089808) (lf 5838921751)) (node (lf 450611) (lf 1116978477548240924) (lf 450611) (lf 450611)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 663601) (lf 6272640659568023879692) (lf 663601) (lf 663601))) (node (node (lf 87971467575444) (lf 819749699509993516) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 981886979388424232) (lf 1564735) (lf 1564735)) (node (lf 103367511405016791359471638) (lf 8634112174264247173210) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 828759098391920660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 3473717) (lf 909828290133966874) (lf 79791760605864921497911300)) (node (lf 125355869642884) (lf 1026926277217255488) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495621) (lf 8265123224305089069100) (lf 13490495621) (lf 13490495621)) (node (lf 15504007363) (lf 6051225685288554807304) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 3375457) (lf 909828290939273254) (lf 2214731789)) (node (lf 130304007577771) (lf 1026940568519524359) (lf 130304007577771) (lf 130304007577771)) (node (lf 99739700883462732043010058) (lf 8486403096093294919738) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 8781541966586139164680) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5972860937) (lf 918820095219302428) (lf 5972860937) (lf 5972860937)) (node (lf 1499191) (lf 8486367050803601473564) (lf 1499191) (lf 1499191)) (node (lf 6510223439) (lf 8412724213885960978504) (lf 6510223439) (lf 6510223439)) (node (lf 1728691) (lf 972878683977744396) (lf 1728691) (lf 1728691))) (node (node (lf 10805829783) (lf 1053936877918584843) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 1026930672914726952) (lf 106115691372703) (lf 106115691372703)) (node (lf 136354476007624) (lf 666609718919331852) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211529) (lf 7674539171474529533974) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 6494019608349008805910) (lf 1138823)) (node (lf 123705863954589) (lf 1008906381418037302) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744825) (lf 1026943867054456872) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241755165) (lf 114361558327376) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217805837) (lf 3440961) (lf 891813892027105312) (lf 42334217805837)) (node (lf 3288670247) (lf 1035937872303685643) (lf 3288670247) (lf 3288670247)) (node (lf 1035941177416278150) (lf 8265006136212335362102) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6912794663) (lf 6272631650169745866760) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3408241) (lf 7969903260431649685546) (lf 1204243)) (node (lf 7449468967) (lf 1053965467436007520) (lf 7449468967) (lf 7449468967)) (node (lf 51132727140427) (lf 7527172407557188288576) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693645) (lf 7969660049559096819724) (lf 7315693645) (lf 7315693645))) (node (node (lf 120407060603027) (lf 102263909990440) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 8486511165991677591580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107619411) (lf 9150593979034708475980) (lf 6107619411) (lf 6107619411)) (node (lf 140754200477912) (lf 828747003763834900) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 1409392645) (lf 3211553) (lf 7674728322658879438870) (lf 1409392645)) (node (lf 3422871587) (lf 102263641784378) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 8633895976193365557292) (lf 6644359235) (lf 6644359235)) (node (lf 53332555735073) (lf 5903624711100845686792) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7527046286980775231620) (lf 3244363) (lf 6494001601647080685604) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 1035940071326973963) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899512329) (lf 1008906378532274230) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720617126) (lf 6494019600652427411464) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 172051) (lf 3219847) (lf 972881985465417790) (lf 172051)) (node (lf 4362477609) (lf 1117021359509012586) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323589) (lf 1053947873035206720) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943847) (lf 7231817308207136849932) (lf 16040943847) (lf 16040943847))) (node (node (lf 51129237020685) (lf 125353386082344) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104751532957909018) (lf 1035922479140667432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14497120404) (lf 1035953265466703958) (lf 14497120404) (lf 14497120404)) (node (lf 17181884654) (lf 7969714097152671875092) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1105927) (lf 3375405) (lf 828753601236353050) (lf 1105927)) (node (lf 55528357437477) (lf 1116994971229945914) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940559313576148996) (lf 8486403088396713525292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859683) (lf 6272568599774962565128) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 3359067) (lf 936838888755429412) (lf 1302667)) (node (lf 24741897609229) (lf 125353654517846) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 9150611981338590085174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 991305) (lf 972878683709308936) (lf 991305) (lf 991305))) (node (node (lf 86871553228934) (lf 85771235426332) (lf 7969885260326791331908) (lf 86871553228934)) (node (lf 3959873587) (lf 7379517370382741323804) (lf 3959873587) (lf 3959873587)) (node (lf 7449731147) (lf 8633995070778330677320) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 6494019602851450667020) (lf 974899) (lf 974899))) (node (node (lf 1302559) (lf 864785690750451723) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1116994970222805032) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288983) (lf 8634103170363527299168) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 936849887495585812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960357789828) (lf 3408183) (lf 7453376403172240179226) (lf 109960357789828)) (node (lf 88858040197222780681601030) (lf 1035933474257109003) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311429) (lf 8412724198492798189612) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 7010456377123196321800) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288473609) (lf 3514795) (lf 1071957877524906022) (lf 3288473609)) (node (lf 130304007577741) (lf 1035947770123173978) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455107) (lf 8265060181606887161914) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 936823495592640520) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1261056276323024904) (lf 981870490002604060) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 11437512784544503578646) (lf 900805693153017884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223433) (lf 8486529204579442917448) (lf 6510223433) (lf 6510223433)) (node (lf 8121147479) (lf 5682272796012252938260) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 1116987274916986924) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309487) (lf 981896874993221672) (lf 105015911309487) (lf 105015911309487)) (node (lf 50033349713947) (lf 101165002874900) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p41183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0a968c55300c210f496852d380c24b46258848ca59f03fc2b0869f2585203640680d2a59b0094078480d901a1fe403b52cb8c9e1662409c81301a54b2606c92c781d60d32962c6e909f94b0e15484b70fbf01843ef52c188d61a4a95fc80901a5491e9238280a56b4ad4069492b928a24ac3b552bd8c9e133c2cc52bb80b2053295cc7f910d94ade0ef80d901d60fa42078350a4af495c14252b5901e225648c88948fc3004c06987e10fb12176479885c82c301ac0b052b180d604a495848ab925e22aa959c245060d4ac60fb815e9173226445c52af88360d42230c92f115611828efc1d323bd20b6479882c9097212c06952ad80aa0be4955c24504d94aa640580d2a49b0ee4069924d031d4a9e94a8418a54b04341a452538486494a951c05924fd0ae61dc82b88c0718542cf86210c05248603689209b4337442788da0a543022415c529f8672106294ec4750d19221e4a28886a537045c1a8529991ae2264403449980de15a42218498900b2174479880485fb043417e8348a52f0c941a85273811a043417e9272a52b24d444f5293857613b442e801311e61f8a948c32505194a3e3d98933128a250a946c47b0d25215e43b892310ad4a2e035812902c12486192892091c325144704885910a253c44d833f082524d649b893490232044069528986b20dc2943c4130fe71fcc4425285844e10ca941c35906dd490e0859242a50315ac07847e982121fa293fc24304d949f603581ff0716057293cc35924f1216e06987e110b5216649e8858a4f724bc42747f9925e1fe292cc06301a649640ac527986de48641df5277929e221293ac1190c9e08ca3ffc93f0ffd466e3b587b3233624a2939c055016d49c6426926f927e216a92bd257109d49b61138434a4c70194931526b83c206d492ac0d30146212e404893d0ff91fa6046804b016d1f9645c80d30fd2204a3ebc84b10a61f5c3f287f5116e4952459c80d01a51f7e0698809101a1f5c3ef87f51166495692a8076a4d3034c246880d24cf24bc459526590a623cc45b5263847a0a02930c1d30455497e21e85cd092501e60268078a4bb024c92dc56701e1205e4978816a4b3205c92bc92f10194956002848ca48702340e99242a4a70cc4928c06d07120a32415c9191055492e925884aa49f24f44254827927e209a457c93d115d493641387e1927e202a3edc191104e20ac3ed87e110162304069800709ed06b604781ac9033206448c8850a49724f43fa4277812209da924c7e510a524364a2890ca48f214c06987e5102109de19682d284df09bc00d8276a48b08f413f486b8686034c435893d1011490e02980b6a48301b4198892184860a3203fc06900fd1fb63f68920a47f01bc221849ca47b007491dc03104d946ae02891aa928325043d9523988ea16e2441c5730a8d06be04781ae8fe31fc44415219a432221291bc24d049e1de291ac5f30f3d48ce30e820d0c8948c6055854ea45f06240e2522d926621ce4a28872a457169c914c46f0b71489e19b8412a44b169c2dd521b8f66191c90d8942a4471e343e883a90f451fbe47e87ef11461052910d1c900651fce3f9889aa43f085c20a521d913621f64a7887ca437251447c48758bba31c23f5c875082a1fac44f5219929e21c290bc37123971ecc8e58874a42b055c1bf492d925a1daa46fc8df129e20c2909c7890f81484609b877890431fbc410520f80ea178c737520d91ce23fc446520b929e237a904c2270cb9481e3f5888106fd23664a788d8a40b0f3c1e8836705a1480e41a9201926e21d28ffc02d005e19fa8fec0ab044a07628fdc253065e0b428fcc223015607628fbc7870bbe055c2ea51f5865a0b3a109c341042610628f9c32b05a147c6395847b0a8d47be2f887cf0f3d166e39385090a8d16462c880dd0b3547b63e487a0a3d7091c12283d2a3d30f3c1e98091048a0cb416851e787e60f3a8f2c069022601e28f1c12d029946ce22591b2a3c3024c2b6844b0a31477e094814ca3bb477436186d51b5147766d286cb1b41476e8ed8efd095e3bca3d2c7cf0f49476e26084b31de147660a6802d04e5475e3e687b6a3ab0374076822ca3a701bc24c407b80d2044403d51d1916a473e48c8818a39b038c0748032a39724dc4a351c9848e09243bc51c780de15b424c51c580d2046426d807aa38704448e0c06900f146fe088806909b201ea475c93d11d508d606b80e5046108be11a80d9045d46f62fa87a4a3771e243d151b980d2044c03e51b7822e46d62128350a367024c2b685108ca7194c3db51b18fa61eda8d4c093088a46a28d7c56900de1324221849aa35b01a42b484d1093546ae034811509ae01ea8d4c5330ace14428d3c56909a212628d2c7b30826250c4a2889ca3471e042f58798a343185c3d484f10e2a467e300919d8f66237c8cdc94f1281466619782d2a32f092c16751958f521c5427886f0a3270bac8c8c7b310ca248c4a4518f8e5e1eda8c6c7a90c2e13c4303518b825e04e40eb45878b0e163c07851898efe17943cc5187827206aa8c2c7730ede1af435b83330519460e3c08798a30316a42d58032a2ff1eac1af83d9077945f6125832b052945ee30a87a90c42167c30051798e36186c2954d399a7217742f08d249a7334842f38d38a2ef35046a785db1a5945d619e871d05d545ce2bd857f1b3d) (q (ReplayFast.packedGroup 6 0xd32357c67d262d1aa635486af0ef14e362d38610a71719fc3bc53898f221efa1c3c38707224e1e227844d0ef1493692181d305fe4e1a42dc08906324932424c08906320ee442d47e390921f8a925d24b05014e1e3299381045d4e16193841b26f94e0e05a834ea70310ac3db537f83ee057a932d26505054df608d8350a6f7472c1b9491d923a4de6016814ca6ef0ddc0b153758e4e1c2a9b9c113259d4dc6337868ca6df07fc193841b071610329b6c6150fcd4be603592f8a6d703ac1155369823616529b3c421064e4a6a9b2c1170b294d8e2fc8194a6c30fc4078535f8cea1c2a9aec43909154c760ff806b26394d6e337870aa4cb499424853598c2e46929abc35907794d5629380a2a6a7136403f5351890600c4139534f8ad2474a9a6c36f10e64d2e44e8412a6934724139525f8216497a180c3010f6d4d1e93b8940883f107c3db53458886474a9a1c031090509263938248a6830a0442688a908bd4cfe2e68158a67b47ac136532da65a103299dc02304d94ce61db840ca66f1a5c2505335a39209d2999c7f900ed4cc63b58870a65f22e4246532d866a1efa995c69f265310e424653278ad21282992c57101e1092613682490e154c8e39387b6a64307fc0b15313821e150405d530f8e520c1a97ac0a1100a0aea979c38b02c54b7e3d992db914a1052224c449088e1de296bc0550602151405d51bb8f9246ea969c111259f01348e052c5928623f432152c38232164a95fc52b24f323344a1526b8252057a92fc5992626165292bc05303a64c3a1d2d26f11210e761ce87710749491e14291d9a4ca12323edc08b0fb545e604292f2a2ef01949234d3980ca495a4a7c0f724d5253604592c292970c4496747d780ce1f5a15cc0890571252608092de928f022c9624945863a4b6a49fc55d24bd24f602c91d8926f34e48bb492f80de4bd2496c55525a524a604292d692471eac93c491d80b209b203bc06100ed1bc63d386f08de71e9c37946ef8f4e1bba376c7a70dd918163d486048c031ea4300418f810e063a13fc06504fd029604280a48577022415d4191810e06420cac0870329123e033848e891b019c24640a1810a028227cc08b09f1122e033848a8927019c249449180ce12420c9c08703250a0e0328282850f0194143428180ca0a02142c06505090566031815889ef022c27b44fb811613ea051c0850145029e04280a6923715f48bc42bf81120afa27ec08b09f90ef63d583bc8c0f1ea430343c38f560f0a1e0c7ab07810efe3d583be857b022415e407980d601e248cc9371259237649b88dc910324dc440481f926e207a482c937120923fe4a28928919325144644861928a2182419c94510651f7649787dc917724f495f47d5927a1f52453c93d1175229645388a4911f229c447487b914e21ea434c8a710d120ee453883a9047229c41148fd91fe23f2473c8ff11cd233647f88cc907323fc41c491192462442465c9231195241e49189068ed7253c3b5490b929e242a44cc899123923d644c88f491af226446b48ad913222b2479c8f312352126479884891e3246447848439232210a335c93f0cd51f6649f87d8915324fc4544847927e211a3d9c94d0f65250e4a587b29253250c3d9490392921eca3f3c9470f651dae494876a8cd7240c33540138fce004a3f1c7e300251f763ee80128fb31f6400947d58faa004a922c06524894c660f09318a52301b494846038f52180a91ac78b246947ee04891faa3e702448f951f5812247d28f1c05923c5469e03791a68a23024c28840bf811a02fa05dc08d01750a36036828c8a27024c28945178126145a14ac06d05290a460368290851f01b4147429380da0a4a16bc09105ad0b3e04882ce85a3024416842d381220b4a8cbc091232d0b5604882d4893701bc24d416580d60592040c069010102e604680b8816f023405b40bd811a02f20afc06b02bd01f6034807ca30f023c8c341ab811e06aa0d4c08f03511276037849c893f01bc24f51c78896471a8dcc04f237146fe02891bea2fb01b48be531f8f961eda98ec33525014c6e39587b6a633021c09181b3031d4c5e33d8032a62b21dc432c92310c94c4e2a1865284e310a43db872b04e14c460fb816380d6058a987c10b011a02e405b930d845a4c24115415d80d607dc0ae4fbb9f7606d40d98f1a9f773d3c0db8fbaa6170c4c081841106854c263e9918ea60f1cbc2a352b5809604248e046278c4e4ad41f544a180de128244bc8171125214e4798896905b20b4429484f909e24bc44948c5913223128f2c04f23c94c163fe8825927a2092981c08501f20b8c02080a0a6030c2497fc10d06a14bf603681f7071a057297dc32506994be60fb80f090b7216c15f519981224662407c069009e01f22ffc5ff0bf6466a069c80f01a54bde02791c2a5eb046c2b480f0a5e7212c05252f181e2009c0af52ef86520d42976c10f03b94bae45787f4a5d3209c458480b81a622f440552c5887a4b1292bd25701a5491618b9244a5cf187c8cd52e582364b8a45ec93f11794b8e048832301e114560498514901301840698809127a1fd403b8003248d14660498518a5c301b419280f0a5bf12ec2c052db83d6021c96d52dd81ba03bc1a652db824e0dec92c46a18d42466a96cc78723354b369668518a5af00dc05252d581ba0d42961c0ff0ab6) (ReplayFast.packedGroup 6 0x216445384f909f6001c00893bf03160afaa27c8fd12855136048832d01e1512e8f091b328931c9c383544786620a32a22c121024e3c1aa21c137035d51063ec87f6a87f0174019543d84760b7c950543b8f961efaa1cc677286f1e4c3bc5435861e08ec16d82baa867158c34d848ca86307ec0988164a82715b4a09542f83fa0f24196840ca85b0f248fa435385fe043405d434b86a6036c1a5542ba402227aa14c3ed06c20f32a13c0b503b950963e887b6a84704ac0d4542188de16faa0fc719128150762dc941b8ee61a32a0cc5a70b71505e2f89224a82b043c2cb54138896126aa08c72d0f6d503e08780baa81b0d5c43d836ea817185432253d58e264f52a04c5a70b79501e042808927c9501605a94038342076aa00c5a727ff11ec2de53fd88ea16fa9fdc90327bf244437953cd9216217a707c88924024a2259dc2c707a52cde33787049653089c2184b178a12182a580c83912852afe47c864294ff06843064a558ce600ca4abc9330f311d7610b864a87830f043e58b17011602143ae888b11962cec4ab8abf13eb15f44c4c71b0a59255e9e68b2916760f043e68a7f0f962c5c3ae888d1072289c4c492770f6a255c04180870116021452a89410e3a1c444fa8b37016a383c580850926b615347a182c508d611fc0cf80329c1f4f345948b3b0eba223447388892402021c04593df0c0e1da49fe4a55810e022c3d487ab0f4e2c0452a8b370a1206847074b3b87821f2459d87cb162e186c55f93fb08f61b5459453fb87821f2c58b86151602169c3ae8889126a48043e48b3b0b7a16e409e85d927f60dc29fec47b0b7a4fae09e8370a79b0f043e486d516752b8e0a585bc953f19cc3388032944f18749e6475d8eba2c041e087c916761f2c58b8a9f1266289c2ee8ae2953f0f043e58b17010e23843018ae2944f1d7458093df07821f2c58b86150f521f2459d9183144e1e449f5877927fa295420187c7079a1ccc37f8b370e224fdc54f53fd810e02241e193fb8ebe1e629f5c08701120d541b093eaa7bf0f043e58b170c2a1ea43e48b3b0f9a29fc3da80870116167430388e911ce238441d894311f24f3438d871d0e32262455f89f5165202d423d8ae30a9e18842ee85730c851d769ef8b370b4e4fec1e087cb162e1f3453f808b010a182c3068509157e15f438d852d119e232c41d8903279a1eac3ae53fb87821f2c58b861b157e4fe628493f58b4e182a9efc3c10f962c5c043808927ea18744c485a70c1a06849ef53f587821c443d387cb162e1f3453f8087011602244a189411072242c9e686f313121d9c1e18a5527e706844e3c5a70c1923963b7860a87830f04472891127e62cdc38893d516521edc39689c713e94fce9918abf0e361edc4e3872913e9271e1e088e510ca021404489c6953f022c04487110de1244e94a8414843f089410f80f08ebb29540d0898887834fcc4898b1707821d7458085a70c162a7c3db86f50f7d4f9619e82ec8ebb185c9918abe882f219444543c1966e0f0455f87b112262c5c20b876f153d105e59b8913162e022c04487c30f7e0f5c39983350de21d2c48a856b114a223c32d93e5040229fc20b833d231e27d21e0c7b1010e022430b861f160226242d3860b0c1a068452a875d07820f0c1eb835f0f861e44513475d92262c5c04580891112222c49a89110de21bcc9ea87330eba2ca43df93f90f1217643cc8b3aa7e74fcc5808913162e169c9fa8a9f8f122a7c59d53f98caa19642dc8567023211ec23a8594953f1b7c36a8a9f165217bc91c53f79222240a9fac5a70c1a182c04380890f861efc1eb83350ade1d2c28486fd157e1de438d83c714aa1eac9a383c0a7e7021c04586070b3e2b8a9f8c3d708294fbe93b8830a7db0b1c38353eb878629529f4c7b30eb61e624e3c2ef04ba271a9f3c7ab12820d6493b83c29227244c3db53e5810e02241eb83c107e629529f1c2c707994f8693c93d2a7bf29549eec35907854f6e12282d092274f74387891327b64f4c55f87270e562cdc9ea8b28a7a7022c04293d2a7b71c3c46593db16521c949ef53db919e21a4387808501124f5459b872927b627d29eac08b01124f1a489d3dd0e1e022c0428913122223349ea870f0e4e4f7e59b87a712054f76387808b010a022430d8abf0e5e1c9c39589f5166e2ca433186f3122a21a49edc2ef04be271a9ecc935121d4f5e9478798a7ab2afc9e9c57d0a594f4619b93cf840210ca9e6c087010a4f2e10881c6a793180c47189350f314f1e33186f2a78b15bc3a553c3919620da9e0c065116e499c92488b300160a029dfc08b0abe22ea9dec08d021603c29ddc01904d94ee622184cb23a54ede02b80b8a76b0ee41f553b380b209ca9d8c7ff11614ebe21e84b7275b1234975d2eb00ed4eae03185cd127e47440ac43e3862610441f153a9807a03fc15484bf00ed44de33a8704a26703e4292804322f144c68999137097a44c2899c4ab096a44ca7a7d3a91d2a03d47a753a981fa03dc71b53a7809602e29d2c329274715ac3a5415d826205729d0c1fb026206a29cfc72f0a994e76193834ca73704ac0fa81cd03514bd618b823d25e94e6607d80430a4e02929adc72526b506b60d481ad0272182a9cbc7f500ed4e560fb842104654e4e32887b6a723136c0404387899e05841c3934ea71f07fc0af53178236))) (q (ReplayFast.packedGroup 6 0x9264b694cf137a25a40c4824913ad0b864b6896313d63e1c1708969271a286c0c482498126023400b8091011e419c79e82b3013e0b7c5168a110492416a170d4b312da258c4f58f87297a2b4c170871d271a024c0469117299a153423d927f8daa2bf288bc7ab0f6621ec0a2928885c3038404680910052023c30c818906be1eac8338f3d1fea0b843d9888f077e0dec146905e95a7258c4f594b312da3e1ca5e835f0f56023400b808f0e1e2b4c30c81890f664d1c79e8ff5111e0b7c1df905b06f649fc82f4ad3a96625b44b189eb1f0e52f49c680e30056005c57a94d9222e17bc3278ad31526474c03d81572062398c2589034a22f4e34a6291170bca2b4aa62d38d07ae2b4ca628931231153663da896d01c203541a68434a97b4e344bf94bd12da024c04894d912ee1b544c3935b222a263aa6cc72b29b152f69c6897f01260234a5e861712ee153423d94d98daa261aa5ed4d906be1e043d587b311fe21ec499928306e2536c3cc8257027a261c2ec85bb0ee61a3a88ac2b309e244527c3c9bd01260234048808f271a2bd40ed813d251221ec49d94bd26b62c7c159911509e22adc4f7c7cd263527ae4b189eb1f0e27baa6dc26525055366049809129b13e1e9c687ab012602447c3897f0c2a468c49988ff29b31c5c390898f26b6261a7c3c08d011e53640ed49ef8c623e1c4b449eb92c61eac30e89eb144625049c6920b143606243018a1493d7258c30e87ab0e3a23fc49991a293d31c7447f496393ae25b4a59938d13d6023c4f7896303123fd40ab89e893df023404789bd03b627bca6cc13d234624cc4399288a9af15342a5846f0b3153561b894d390f624ec3cc54d18e1e1edaa67d38d1435533630f86191565532e0468091060e0c0c39694a8a99317bc2dc54c7920e21daa5ec6d523122b7aa5dc6e1133d483e1ab814506e143361ab83709f1b023404781da937b023404789bc9f0f1eac5118a1f13664a2443d87b3271a185450d4f85a4024a0a7bfcfab036a3c2a276c4eb09da1f8279bd1cb2505290e39391d6940b097413289c293bb0acc9a3496d92da0ec24dec22703b125b63e8896d20ae089c5029057044e10943e8808d011e4e343db81db0e1e04f44de8a4313ba27ac4f78ad98f564a2430a91ca9487005c01494bb0e5a09ca4dec70f06ae005c01482d904da0dc443d920114861ea44de87b2949713c437649bd8126024430b8615149626f455b825d0e4e3cdc58f85fb05664332521c70f149226dc57a87ab0fce186c559872b0db22bf2502ca05143e0d644d9837110f61eac9c687b714361c3ca5e4a0b85661bc24d9c08d011e267609e81da92db1f44a59896d028a009c00b814d01c200a414680d5238225a44af89b312f6055c907897327fa48d44c382731316098413d900892db009c00b814d29660244047899d12d225b41af837110e221f44bd835f299526ce9c6897f0be617c44b9897b130601d40ab86211ce126764ce8027002e05340708029051a03548e094b3011a023c4d9899f1486055c7c28e3b1efe0a742128f88936726740138017029a0384014828d01aa4704a5980df011a02440478f8702ae282c1168ad9299226ca56cc20d15b1282e4ce8027002e0534a0b94c6933b009c00b814d01aa4704a59808d0122023c502899d1f0e0d641b88879104220e450586190c3a286ca0b8a1e94173e34505820d02da287c2f88e50941707140c0818900ea286c50585f324493e362ec816f244a07140c48a1a9f0f3e1c7bf841d1f19532e3c381571f0e0dfaa64cfad1c7e3e041bd829d1f6a106c7d84f7f9efe3c140da8f80a98f52cc0708029051a0d7c048808f06e221c4a628f8702ae0dec56981891f393e1e7c383b91efd53161af887d24ee0efc0c48ad329871e1c90a54c1831252fe585938d8126023c9c654bd8c2a1eca82bc08d011e076279bc08d0122023c79b905705ba4162a5dc08d0122023c181842503b152e639691d6a96f167c8c654b58db2274aa59c0df004e0592a58c7cd0f8541d60c49074a68f1eac9a383c2a95f244444554ad92221bbaa55c0e101aa0d429d7c55b275d52a600b802904e5529e9fb86eea94b240c3f68758958b024c04887110e361c64562935b1579528e3d588fea9171eaca4554a18e321c44597549d8f025272a4fc71b128552761bf949b8f321fc449d4a238126024438b8721144628b2a4cc5990a95525e1ac921694474d6c51151178122023c83d9117077244faa4ac3370eb13d460db8f50a9271f9424554918656092c147548f864a5202a46c05701750ba643988ff05d20dd2a45c7170566250493b83bc84a709441298778a9130d9ca43c77904a60f4aa42c8e111f21912a41c089061e2042a40c243051d51fe06c8596a8fb046c2cb47d580ca08e43ea547b822e51e62128348a8ef0c740f988b28c7318e43208efea8eb014ca3946378c6e18b2a39c10d05ea02eaa38c11728df07e4078546d8a721edaa35c60d235151a62b8849ea8cf0c8c1a6546586460bcca31c245059d44b6212841d225951863318684a8bf5134078808f07a55176290851d1e2d4a3e9479182a8b70cf48d254599e3e05c478254578e1a1c9c288545587561e8aa29c11902163c72975c55509624bac24854518bfa13da9dfc6b30529063e0f48127031d001e2af86e9063603ec29080a30ffa) (q (ReplayFast.packedGroup 6 0x2d42a749fb93f60994598555f926621cc1b7555d84c24a0aa9ec1b51c7954b607280d704664ec2a91d1411db140763f59288a01301bc03484af1db12a760378069095e392a4f1c0e5153a035c11995472012548c80e816d02d217cc533952d0b6e269c4f1837510e622741548418a03b40240728a9d01ae08ccaa3901d00d6401a9d6c01100064eb2a91c0e5153a035c11980691d36402454e9547203b17cca9a5009a012407254cc06f00d601a42578e6893c7095c130825d1532548c4f1552791521fda9d8c06b00d254f28a0c4b109764502849d3b101452a76aa382490be62a72124c78d0752092254ed01d153a12bc80bc4c50dc601a4037806b2a4e39a2804c06f00d212bc2628ef4953b2824035806921261f4407380d700da005401189a7153a397415482a7202e40241a68e5ba82209ca54ec06b00d2005401189a704f62a743c59521153209cc13082a11cb5556e1d591baaa8f1e24aa3499b86f6266aaacc06f00d612c4821816d21614d361ab934caaaf21cc44e9555867e1062a63d4c706dd554e21c845aaaa3554456a85e9151955462ef85e31529553e3c5879eaa9b1c9c3a5554b80de01ac0348f011ce2171477a5549867e29ba80ec789203a551e3e4879eaa8b3b7c0b78e62aa7b3ecca9e8e4900d601a4aa1c1671cc554f60358fb300d23a3a7d9cfb302da05cc7c54fb39f6605a47ff552d80de3ee4a96953c82b30a1c40c8158aa8339b40b38e4eaa7f05a481a553d896e269aa9dc06b00d239c474d81671ca545c634f869d22e154e600a80230e561cbc13a553790e60dc2a8cd51923ed54d654a821714cd3e4e0b681731f25431e25f90a8a03b47b4037806b0be654d41d4901d134e431ca9b9527096e4102a9bc06b00d2549c73650c78be6545a80ed1ed0be654d41d4878901d2035c2cc901ca127055c546501d80de01b403480150046431c1399521203a3bc475c869f0dc62a7280ec06d00d601d45048a9d04f64074154816d21de109484955358f1254d4a9d953900de01b40348217152a01d4a8b8ef12a6e3ae2a9cc0e901ae299c03a859900de01b40348ef12a723ae2a9dc0e501ae08cc0748599212554e634f86dd14fa548453b55378d3e1b7458a9521161d54d607280d7046601bc03489b9134e268410b95171d2e12dc8574e8b9d160a7c746553381ce035c1a8508d85420aa4846553185e60d22a97c3f3086554b603680691f5a0a8471f552b80da01ac2018361074d424e03680691d2e0a8484950c780da01a4a9590c705423aa2a95c06d00d20a6c1538eb8a3db1e248f6552980de01ac03490311db205b484f5527935e055c4cd5525853a0a6486755238e5a1a52a90c06f00da547e33686bcaa3b24ac55f551b802a008c139551991b223daa8bc0e901ae1662a8ac06d00d60fe41ce55138f12106c8f65511a382543e00d828caa1b1c0438186b687c707941f1550b862245da3ebc7d70501487690e8414aa130b5ca83c361079d54160fd815eaa072e442ee8b9caa030c7c14054ff8b024ccc46a54df8096537a9a9c05126a553f62b8849aa9f719d438654f981da037411954f78e8219d435b54f58a7653ce2228510a9e31e443e054efa46e0a32a76c5fd032953ae0f9832107d553a60f4812702b1539e2298778a9cb006c0a654e381ae0354222805b0065538618b8286a9bf042403e54dd8902016434954db8452163432d54d983b2077409581aea9af15bc37e84530a25533e10f865aa98b240c48886eca97b242c43852f180d64bc2a5dc06d051e00a407848df91be071aa26c78f0f7d4d7e391852aa64f138c99384e6a68f013403f529d8be648a293cc79107f252c2925c7b5250944560fc944ca1b307640eb80530175432e284854ca0b719b43464909919a24227c3c723013e14c648188cb0a613d560a481dc9e7b186c93c891a9e5f1cd433286ec95a71cbc05a830688f3119c23c8032945b015c05f4a23812602449af49dd9d5e43cc25590f493af438c87b86e921fd1e8e4b687a313ae09244ee8a1f967a1b3c4e949d78f46275c4eec6e10d9627224ebc7a313ae1e244e949d78d9e1e2459e47a38f1e02643d186d50dc21b7c4e184ed13511e8e4b682490132274c36c86e3166a2aa4276c72d05c319b494e42b18f1609263e887a0831b1f9c900836e813302644eb818ba976298a04ed24b00ed02664b680990fa602743c485f10f45027604c89bd04920b844b689ff132a0274a5f89ff0e3a26f44ca835f031218640c589dd1685062e049808d01224d6c3938b350a961c2c2c4867515521b1c59e409d811a023c566809f271a288c585409984920d7c170896d012602444eb89ff271a2c2c50f8acd013244545a1409985c2275c4b6824906be287c566938d161627fc4ac8093011a020c00b80910052023c9ad8b3504ea099482d8f5521b2432c0c5818d013a026415782b109d9288e0c48f3c943f2c9c07180d50126023450f8b430e4e535a50fd38d161618544ff871705661eac481948b10ca0f5c3e687b7085e1cac19b8b3504ca0baa50dc7850cca466a50ac661233527ae4f58f350a3a3cba4f5c5210a4a40fa4ebc96d0fa21e243d0496980520a32124c249299e287c4eb8a230f560234047861513d625a40ec8a15040218842ef8a11a89e19124f5c189143e18544eb8a230f5628544b1d19d0c05) (ReplayFast.packedGroup 6 0x5542608ef282ab01a4037915f1de22a74120806b1cd2048476c84a3004a00540ab816702aa3a4c3288ef50f6e1b4c397872d09064462369c55700da01bc0348eb501ce035c8b386d306220c74767912d069d1b4e8b5806d00de01a475a80e700be008c06988b31056225493d86d31d860b3c16883b70df61bdc7778ef729da53ac74183c91dc545ae073806f00d2008c044808b1d863bbc37d82d0a2cf039c06b806f00d2041ca3c8ece8da708f418b92450da60a1a8afca9d00d201bc0358e690482457c8b0c1671d25457e034806f00d639a43278ef50b863bca80bc68d15ab1dcc2de4a9d80d201bc1208ed900d201bc0358e690946039406b95511de617dca8b8ef102ce3a4c11983a9202d090625180e901ae09042cc8a9d15aa4466037806904e3451c77384b91de1090656a8a9d04e2090407380e500de01ac034805f004644648af916122ce3b9c7498e691c96193c9c981f11de2495c2ab8e35008603ec29391b71d9e0c448bc875105b20b7477b8ec30dee0b428b3c06909523a443279146a2c3457c56a8a9d04e201bc0348ed91dae3a3c252864f1db9457e88c8ad5153a09c4120806f00d24584773806f00d2128c25c8ef10c9a459c71a915f0f6d459e034806f09723bc432681e7094603dc02187b701d2039c06b806f00d2017c01185950a361cbc393853505a23bbc761855d062e45e416e834d1d9d45861388a9d15aa09042f88efd1ccd457e07480d70a8616528a3c4af2aed44ce16f91789ccf01ac03484a91ccd446656a8a9d00de01b40348eb509523aca56ac4bf15a9410e17180a49ef7193ca8b4ad5896e2a740378ad51c7313148ae4ad5894603a406b859900de2a7425b827100d640ec327816d214d2a7613882411c723dec25b8069094616dc07480d700d638ec54e85cd1c9e164c2f88ad49ef709c42db82411c723dec8219119096e17340f886310ac201b4034805f1c9e390c299869f1c9a24fc898c8b511e218b288cc06b00d2441e25b8e3aa0873dec71c84a3096e410a880c4270f6d410e03480e901ae55e27bdc4af1c7301bc71c8f7b1fce01bc03484c51c953dee2db82709d9b0acc8bf4e3984e255ec2db806f00d2193c0358e4b1f1e05b47dc4e3390f60dd225ec8f50c5912ae3bf879884e309c4255806f00d2476a255c4b700de55f2138c271096e09c4abd84a300de01b42559107097a458488044ab84e201bc03584ab13cf131c82144ab895609c4abd84a300de279c8b0913093cf09040f882712af6128c07480e701ae01bc02f8023062205c40b690b10ca645b48af925f2b0616549cf8f7b22ce1c9c2ae82d122660b7488c4639a45a0dc2138c4a300de01ac03482711db2398c76f84a71dae45b48a3957a84e355ec2558241094603a407380d700de01ac0348015004618e476a8ef31cde17342ca931f0f6a1cbc39385430cb2562c4f382d104e238e231cc2410956128c07480e701ae01bc0358069002a008c2ca8e331d9e39a42e186390f6e196439787270a86279cac582d104e238d2719c0d7094603a42ca80690b82129c8b08ecd1c6618e63e986389c6701a4073801500461edc32c872f0e4e150c4f3958b05a238cc138c2712b1945868b6931e8c7355244d744ab894603a406b806f00d601a431c916109563b647318edf094e3b5c2cc916d228f194cac944aba2c2128c07480d700de01ac2cc84ab229605c481844aba2c2128c03584ab096a451c8b686532ad14586037959522c212d42589154a2c3452c2619148a16f01bc03484b723b518e61208639084e54ca77ec5cd15ab1b7c57646398946458432c84a32a2e18e485b955100d601a474c8efd1cde18ec2e68ad4a16f01ac25884b5216e05b482346398946545c03786392aa255648b5463980de01ac0348e931de618e473485c315a945863db80e901ce039406b8425046619549b2872f069d3c0611e917684833c0425b82408d7f0c5ca1e42418d7e09048b08f00a2df0c5c931516d81d2035cab851618f96128c07480d700de45bc25e84c322c256248b6559580de01a476c8edf095a3b72780c2411e01564e0b78e8eab2349ec140558f881a3b8aa85c2972a15563616e82e31d3d562e537833d13cd3c0603780691e0212cc77a55898f6e55c629f85948483090403780692ae23bd425485b71dd9561e07380d7069956160d09506aa571e44a955571897e55c2ac1c0e901ae14d42ca5571aae20902a69d4d3251155c603784b70b6e458235fd5710d7e12dc25180e901ae01bc034859923b51afeab8806f0d7e45baabfc75f06e11afe35f89e32afe2c8aac0c93310e64332abfc5e115a955f626284c722d5090603782411fd155ee2519516848312dc0348e52847f090411f876aaaf3166472746bf8c621afaab0c27b139d1afe4f195610d7d55de2548eea8d7f278c2bf86bf094603a406b80690b3217dc77e55758cda1a3aab9c99104222a124a7c087129d55c625189e30bed1afe35f857f094603a406b806f096e131c25f95710b3245aaab8c0e901ae01bc2db859922b91afe25b86beaadf21cc1ba46bf8afe128c07480d700de55ba35dc6bf0eda1aeaab7c5991fcd55b607280d7046555ae817816d213955a681b816d2145559e2559144aacb559482781b71e9955960dc81b31e81558e037806b200205a47dc55618bce176c5764b318e5e)))) (q (q (ReplayFast.packedGroup 6 0x420c352940f021e41fc00a90d90ad244527b1c3c1010a022438683d328962cb47b38f691ec6159c35294571eae00c414a4b2d8e1a1ca43da81cf0cb6159ca07801d28ad296e3948083010e022c04280890dea1bdc3a28743223a3d94834940f021e066400a80f091f729b44d5851b0f6a1c3c318857d27a6231c46788cb241621a452d88fb0f7e272e37b89ca94b72c0c3d489029397022c04280890dea1d0c88e94151ec923ee3878085011223ec3948725124b567c17682ef067a099453c48fb81162ba48bd8b02838729b40e18b1d14da1c3c4d593d31196233c4348a4f1076272c466892511f615f45964a4f8e1e4f44527872914b54f463d58902949f1c3c48187ab14b61c945274b2d8f6a0fcc9e887c304021dbc3b8864b23ce17640e685ba939729b43da870f12061eac4e58b2d0e4a293c1f987c50f861bdca4ac77107994f461f993d0949f02140448a4f2b4e276a9e8c7b50e1e1f14219873329292cb63da870f010e0214044898d14b627dc0e383f327a20bb24e5ca6d0e522cb436c89ca838729b44d587b50e1e021c04580851536195432c85730402046411082270a5a233c41d81c3038e26320e1c08b010a1c3c4d585730a5a233c434883b0a36021c04487290e4a02f4ad1813d038626144b095a784ca0bbaad1c087011602142dd85bf244a461c8d48f42953729b42f785f12b461c9454d86d70daa2a9a54dca9b0dbe2ccaad1caa10dbe2d02596c72d0e522cb258ec9ab0e1e022c0428089163a1ca439289ed16220994177886310be219c900920b119a14bc22b95a30b7a569609e8374ab47021c045859d0b4e181c57955a18bde1952acfc78f0f120f0436589fcab1b089c32d4a6d8e1e1ed4045808914da5632acec243051929b638787a727ed26ae3da870f0116021404489ab0e4a1cb43958ac313ca1e9c9fb86f11e5e1bcc39983c10ece1e3c3e08a6d2b3346441764a6d87ae0cf4536948b2b3126ae4d587b50e1e02140448abb0e5e1c9c4f88b2d0f4e5674176833d14f24fdc3d38087011602243788f2f0de61ccc1e0876712821e3c93b87c107860fcc527559d8f4e46424d5d59f2b3a1cbc36c89aaab3f1c3c044808504ca0bbc431920110d20dbc3b187b2ab3b1b644cb559b86c20e7aaccc3f31475565e2dc876f0f3d56561f987c0ab270fe4a78558d8de23cbc399944d0781562e1928292ab1300b400c8272ab07090c14853d9a7b21e62abec7750d7955ee33787250d1d55e6a2b8706aaef1ddc1d1448f8872123aab8c2db261555a62b7832f0e021d2a3ebd3ad0fad538611e94e0aac71f2c3e150558daa1b2c6f34f518e221c6c38c8da29e8f3d1c7a89054aa031b5ca8055598dae1b3436f8de8aa9b1e4c33686b6aa7f54fcaa4c6cb0dc22fe2a9fcbfd0d9e361aa99c11306a1545e1e982f323d1542ea808d830dc22fdaa80c6e30dbe30aaa75c6c30dae1b546c34d7f9b061b2c6bf548384720c7413f53a782124e9a917c619245d51e63bc8449289f19e4019543d8876147427b51f3849647ca9c9c1390c1206ba99dc34b06460c22930c1f70216498293ec04909721a0c22e5263a7121032916c13124f9476e393867b0a0e1c125add1db04ba09845ad51db968a09945a9516d8d761adc1cd8164a2d70b1c1825147864a0a3a1f2c7ab07c944b6043812703d21f827bdc22d236208aa733c08100fe037454cc01d23a5279e1ab919a8c9b165c26f44b58d4a5402120c0e901ce5532090c4b50482048425b806b00d212cc73744b5824212dc034824100d612d4090957b095e39b225ac121096e12d412081210c9a4582369c5fd1cd51936251916d1ccd12d612086d300d601a454c8e6c84831b4c25a89e7048204840b3864c9dfb073c05c464d894601a48a38f7b225912d691689e7096a0484120926302d2128c99d80690c9a1edc8b68efd1dfd193607480d700d219348ed916aa6cb183428c464d8c9a194474b533b8f36128c2f889e30b9a4cec56d86dd135d4cee07480d700da01a423d95210b262b8434f8eb8a4c7059c120525f8472542a916c4af0241476e214956ca2d7166474b5167a89e192a8b0c64d0f6d457e950885d290544b62548e909e8f06e40d98f4693cf1b4c120816b13cd44661eb87c2a16f1064325900991fa228a4f3c24113ce3bce09e85be9c731dbc3bb83a693cf0484251824100d2059c74c90b722da194ca8b44b5848201a44f384b502d205ac76f44b593ce048403580691cc612d481b49e7848204f49d880690242128c03589e71cc612c47bd953e93cf01a41208169027a4ec42518f7b20123b72369c4b702411306299859482431304120812102d201bc03589e68983128c120812109823dec0b4806f00d61b4a54ec33d0831255625f8e388983090409084c1027a558a369c4c5208115d618f83172235130609081730481055600a933a824301bc034824100d63b64734815522c201bc03484c11de601ac7348121094625542ba95171de115d6ab6806900de01ac734841d1dc607bc0368eb5084a3b3c188837b0da6041c2ba9259128a021474181cf1c692556037806909823bcc0358e690be20484369822707691b4e036806f00d23ad40358e6901ca035c115822d1dea109420e864f03e23b3c7718ef10622041c1bd855712aa4962260c06900de01ac0b58e6882ab01a4037915f1de2) (q (ReplayFast.packedGroup 6 0x2f0ab4fc59f1b895a76b4e8dcf0c322e82b4ec6150c3a2e6ab4dd17b1b85060603a8180ad3347cc1e65697816211f42a7569581262b8c01984450a9e5a4e0e885bcad230f4c1e7832d05a15a3e669861519955a3687c829d1db95a2eb448d330c2e350ab44c6150c3634c2b43c26517715a162ec813d2add569643995a4aa6f1e642de8933027a54dab41c3d707a155fe3f392010b7216f42ec813d2afe4f5ab40c77507990896900890506e6089434248fb86ae051447d81c8acff169c2dc9225088a016c24155a9a7ae1f9c3af95a8acfb097460f422588ae0892b3dc36107fe0f32b3cd679171a186c5d056798c3e18746cf4b8bacf2186c30e8b8aacf3366c30f8b9cacef169cb3ac05d00b216f2b39c3610f1a1de2b38d2012c7559a6b3482d0acdf057c1d3561f8c2a587ab36c36107a9591619b9644acd70ce49a64bb184ca09845d856698ce656d2b33c28d0d79599638b8942acc7060cb30c2ad07a5255e1ab892b12ad597e90095a4ab5756ac376565d821602dab2dc5cd1e4147ee08991faacb30fcca4a56398fce4804b1c5657834a101c306876f0f8559561ab87850ed5594e3b386ec94ab1a54347847f14a9489e1eb9226aca3085c8b3564f8eea47a2b26c2570d1d18263048778ac973364b1e8c82ac930994b0bd6172305557e1ab955f0f31591e04a81caac8b080420c56438f121efa484c52f12121a12b20c8a5122958fe02a80beac7b0994b1dc35706dd539e22894e69c6738cc3d9563984ca0dd2a06d40d0f6558de1b083ed079d58d63b7860cac670d5cb16563184224b7ab17c10f017158b612b836eac5716bc0d3860cac531dc48f356278ace144ab12c4032c471e443e15621889615b42895495a92a1f0ab0fc3570b3e466ab0ec1f503f20f42b0dc3d32c330f340fe81aa952b048454a561786ae557aa62c7a70cc61c4ca6253efa7de26aab0ac5330ace16e42d496138b4e1462b08c5670b31583e06e8518ac1b4a241b883571925582e31087a9142155beab78798ac13052401956078a32159c2a75605841a459ab01c20d16e957e6b0195f90bd635eab01cd891bca176c6e35601805e1462affc6d50dae3622571c47d15c557f6095814cabf74e6c32c55f98bce17846dd491387b2244aafbc7c928792a960908aa4abeb048453355f388de05342de55f1a41a0f0a9e1c77f278557be016802f05ae03bc28c55d181d603b4ae85009a012106255fc8e1157d57b609e9288abd7060c9ee53eba7d6076aaf4c58b01e1579601295e4abcf1f3c3db52a7a54e1e629e3c713278d57960748518abc7114c28c55e18806576aaefc7cb289957763e687beabb71e443e355d9a4324d5aaebc7ab292d57562b7832f2ba1574e222868caba30b5c0188518a7b31df49ec8f2eab9f11c482d55cd83f604c40d555cb82321662a25c3f32895572633695c78f161adaae2d20106e955beab78932ab87098461855c1a19a56fea15841891ef482c47b55bd803a09caaddc02301ce0b5aa25c7cd289556e60758232ab6f4f7490c9282ab6b091434955b388e21a4aad8c4730a9d5606ac091828c7318e48c149139226460aad7c47f2b5b09ac34955ab8ece0dc2ad4d20106e1568e48c890eab3f07d407855938fce541690090cca9ff11fc2a754ed84ae0dd29fdc7a727f551de36a8b88a8e30c8c1a8546184220712a2bc24b06560b5aa25c7c50f861e3cab4543d8f121f0aa03c7a70e26198c9fd53d38e3237aa9e1c5dd27ad4efe1089166a76b0404a7f4f878c3e3e1a42dc1eb10b521260f58848a7570444040539580ca51da31bc5570c6d4bae08092eaa6ab07c49d552fb86324ed28b5c72922d5484e08b9394a087010482151fb864a54428dec1ed29d946de07d9354a32f0c9ca38517d8e364f4a15cc3190571251e2ad8946927f019c49f50838aa650f2840c329236d41ce38994609ed304c4a824f2f8e223cba7b3c11325f53d8e19993be925303d44944e198f9e46f259bc7cd2b252cb63928b36963b1bfc8fd4ab18f92484a54dc32b232d2a0e30a861b156129b630f8ab4924b1bec29e82fb124a29b405d4a798a2a144c2d384450b7929b600d801d05a203bc2894a5b8d4a1f5a527c1a10c1d272e0d0860d0eee0f4a4d5c08701124f724c6c7b52b41249606d80dd05a200c428948fba4060dc2467c57d0c85089609e85bc8387070c47d822514da26ac3da870f0116021449288cf119621a45274925a7a614b452d8b1c91f726ac3da870f011602144928b2d11f61c9439487b50e1e022c04488cf119621a44c68903280e567c3df86f50dee38624c6c0850112277cad38a78924b23ec392872914da26ac28d87b50e1e02140448b1d0afa4f4c4678869139624943df48fb94da26ac387898d150623ec58e93d32786289a47dc9ab0f6a1c3c043808b010a2a6c32a86590ae6080429693c3038d08969f98a6d1356146c47d8b1d044a29b447d8b1d13561ed4387808b010a2c0c3d4890311962cb62968a5b8ae62a6c32a42258f6a021c04580850112296c2b9865b044a1bd437b8f65039e41a2112c7b514b615cc32d82250e52021404487bf0f8a1dc43b68405069e3d8c1e98b2d1ed21d447af4f63810e022c1e486fb21061d448394a5b8e521ed4043808b010a296c3df944d0f8a1dc43b68791078210147b183c90df645f47a190632102) (ReplayFast.packedGroup 6 0xca6c6d5e51bc913fe9f984fe919f186c4674c9f8c36485a61bc3d1079e02443b894888a472a0c0e144ff8a4630dc2de813d0292052c27f8c9f0f1257dcb2197072df60f5c20293590ef20d546348d2f2d125b8490b4d2f86e221ccb344c9f89fe30dc64f852318d234ba6a3d6292e0d34be2de813d0b7217646978371193221ec900875b12761f9cb5491832b4534fe1f984309a6f0fccb534d2f8ec61da41ab95a32afe468264cc37129aa4804b5496f10fcd13fe61b872b09fd30de64f85230b3a1dbc3b985a90b565c1cb81851702c236341eb8407186e1f24acb8dcd0b66328c0c183c90bb2164463495b519320d5cb448d2f1a6234dc6a3857d0f0e055c3d3919b208a1bac8124d2f8f52250490586030c0e34bc2788d3eab6b31a4ada8217082a22744399608ab6b568cada88ff2cd3227490f4c37ae061dcc2ce8c9f0a4630dc8d096a918d25bc43f392012c1130de64f876f2e0e5c0c2918c37193b17ac64e4c378bd630dab03c1831947075c0ed810b04653276634968919321e04b7093d699335a2464e8c991936328c2be9606986f1dcc3b79669186d36363bb876f1b1930de63495a32b6a1a3461b87b522315bce20996f32e120cf463e5709a31a180c6c956f3867a323ab78c7a90f4e376a8d0ccd1198e32ec672862123415b863d487a71a8d59a63c08799126621cc3b99609ae1a58eab03c4f12ded30de9eb91a50efe0cf461b55b58f521e9c66753e992764fa2ad1c61b0c2a32d2a2ac72b0d19481eb03854c993f0d842018791079a327c16895b504a5327e2018361079a0cbcaf04523a7e6148a31cc32305a1148e31c85230b7a052c9038c9e9b3b0fccb8395f7292a1f143bd878f1b7a373c6f28cd91b3e0ab439995a31bc5327e2de813d2de231a464f95f71b9e3364b5487a92b25327e63483d707e636743d38c9f06ae0dc443d88730f662274b458413067a31dc30b8c66a6b319c433691cd0e95481e31c872b26361f245938b232c121a32291c76f0eee148c6c6d7090f8d148e2d496690a2e31a43b797072e161ddc3b9863907ae5bcc6e685b30c7231a4b798d9d0f4e327c1ab85231b1937363e494549b1b0d5c3d387b310f65c3a291c5232d16185c6338d8d067a055c3c392072db5327eb708c3928b6327a6cecc691b3a32046e68d4d067a1ea49ac56f39b9e320c6a796a90f52516ab34c76f2e0e5c2c3bb87730c721cac98d928d0f92095c8f48c831b7a33646a79431067a0ebc9a6815707ae409c3e383292cd1568e1ab91950b3e1994ad14639a7e618e2a44c7cd07e648141e8941d865e1f0265fc77f0f0232fa91dc36108061e44b4c83a68c7348ec634941d0b721764b7896f30f4e16f409e85b90bb25224b2786392dc15bc61b095e108061e441e68b1d0ef1507691d8c690ede5c1cb8597110b7e04f4b8987a72de20d5c3c0837129aa21c443d887310fa24ec3d9889d283a5a2c3da87c307ae0dfcb8ac16f08295c4e6dd85e52de55c463b797072e161dcc91d8c690bb25bcc3d396f12c9e1e043cc893310e65c3e1b7970d84ae1a42b85c7772bc2100cb84c3cd065e59a2b83c7cd07e61f0ab82c94124164632b79cd9d1b9a335c3d48617251d56d63bb87732c4a100c3da95b507995bc666496e1196e30e4b788c9eacd31ddc3b787c3079a1ed4b34564f8ebe0d5cb7093d6abcb36746e68d7b1b76185c3d496f2a4771cacb8184ff8b7a2b8c27f854d03a2593a27fc72b2bca13fc946923b0a315c0e395941aae0315f430d92c4adff11ecb7ec4450a255bee1b386730ef15be6b548d9f19064d7c6be55978be6565ab7bc621157e45eab28c5e92ca15b2638896c8adeb15fc6ac4c698e2231a29afc90309e2232c2bd935eade71dfc2f093d6ade31e9c38b894124160cf4a4491a50b3a1ddc1eb918d2ddf060c1e756ed8ede16c43cf4523999236b46ca85bf0b7a17cc2d585911ada05842bd8157208a148c81f566f87da0d84b3756098ee619cc33896090b795bae12e836eac9f1a34b278694a9db04f4a76541d8f321764a0e56e985125b9e35e86b92dcb15c48e955cf8e56573ab41c2ad2d055b8e09e94d4adc3332430b8cb6adbf472413656dd8306181ab63c78d06c25b1ab6dc863113e104c20c83d704020f340ee82ad012a0bb2b6cc72b08f6416aae2d5c510c526763f38903240221941b982ef012a2672b6bc36108060f3ab6ac36108060f32b69c25d2c755b4647f96cf913a1062b66d6b503955b2e2be809f0a595b2638e8c8ead8f0f3c1e68199033a47ccb3756c58f1e51e2b61c03306ce51e2b60c2e306e95afe222851698d31c6c38e8c6891bb237447156bd8ade590e3e49642acb31b5436f8d80a897512c3e69658ad771c7438c8c86a91316f42dc813d0bb256a227fc5bd012603bc06e84ff0ace153c02987b7016e05240e891cd29121ee490256958efe4f5aaf2c47b0b7a1cacaf287750ce6114cb488519025603b42b39695035556a6ad4875b0ec65352ae1d5c32c755ae6132940cad6f08340e24835906a20ec90087b30ec60dcab5ac835107648043d9876306e11b1e6f58d890d8e37b2a30c61d28c15ace2cf8600ad63186c30a8d96ad5f027c47d56ad84ca09845dd56ab82ae403ab54d6a90c2e18546cf56a99b9e186c6cc56a7876210c2b52c7930cf21de2b51cdd50c2a3782b50c26504c2))) (q (ReplayFast.packedGroup 6 0x4a3aacbd66323194cc66728c41198e59946685295882a4a548c45215a6620dca27ad15509e930e60d08c3689eb13d427f8c39242a5b1c669521589ea13fc61c8d4b18fe0cf41ab8db70f0e57dc1eb8413113621f490a4c3989ea30e436c8c229ac70d84b4c959a9873455461c4c4d805a565a61cd3f32bee0f5cb6384f51ac6198c3d38c77189a30e463783570b3e1e1c48c876b1256227c438887f082a0dc40b3837e9ac75cc4ba786630e261e9c19e86d7082632b46b1889f04ca5cd2ba7c6d71a495cfe600861718295cf63c3835726615cee05881dca59b024c9665739875647b2b9ac35712321674112568784c25a1a4cec26506ae267248cc3570f0e2462b97c18303ad5cb6a188161005a0da4b4854858c2a177ca42917aae2f15f48b356e191fe5aee44e8a9c8d0b115c342565183ae328c07581f92409571633186ee9a5f0d5c6975599ab8a0bbaa43d4872d21321e38896ba989714146e64c35867a566227ad15509e930ce57184691b9913d6b9c972f0f921edcb6384ff1866312c38784f5186a321c63c8c5d0f4e1854b9f4c35867a30d430a8d6f0afe085c20c88a10fda3146b928758986b0cf461a857f18a21ea4b8b4c519ba61e9cb284c359ade1ea4ba344f589ea185461a86d718b130d619e86d72e6a278610b95be89eb1c3c0e186d718a231646308c3513c21ea410b83570fce23fc90b9201113a04fc0a3836f082a1064109825b07ae0c4c1f08ab10e66531427984f50fc1314619e86d718a154763d487a718f53146ba387a90f4e35ca625c7c90f6e1e240d0973b0eee0d54b96861107a214f41eb81d903b6080409e973d082930ceb9c87c92e5e1edc38796c709fe4fccb708c331a4e3514650857f0c2a17a41ab9167242e08040b98167027a07740eb854329be06740b08e6c986730cc30a86d71a4530ceb70974f18a2312c6238c330cc615fc2f4835718921e1c310859f2a395d3e13287e724020dbc1ab86d7192d5d364118900ae971b645f05749867a5d1e47f889d2cd15d163d487a71ba55d0e36b86d917655d0608881dcae5b0d9c1e2972cae7f15fcb2854ad9206198ca56573da8560dc240ec8731039599630188e72cc95ceeb4883d30b4e094ab9cd6c72e615cde2b794e70a3157a62c195e8a64b01bc9925735995658f462c52bf89e24afab99c4f10a555cc62f9955aae5f13fcb9752d986ae167c96c572f8f921cc43db572d95625cae19782d0ae530ccca7756658f4e5992b93c77f2791164e0768592ae4b1cccb215723865e5c7ab90c6e117895c7e3e687c4ae3b04d40b05717867a5c5aa8cd5190c855c6e3c787c0ae33046411980ed0b2d5c5ea5291a50e660f5c5585713867e311a46ec8dd22f5220e2748882a94b0cf4a525711842e2842b87c3d72bed5c36b14970b80ae076ab84c59f0c4247dab81c57d0eb158b61aa962cadf347ccb7ac38907995b1e20196c6986f0fcc61b56f384ba3072b53c33305195a2e12b96898cda1a42b37c35706fd59a610b8418998b3314303564f8f4e4a3ab04d6d703320674b04562983ae076c08580baac1350a48f987912cdd50de33694368ebf4fa443d836f0ec61d7c9eb54ff8e5602c4a7f56078e560074058847f240d57e619d82eaab6b0d5c3c0837caa430f3c1e8952106ce1a1aab6c3390825554609e820103b95266046809301aa038ca4c5521811e007c6ce54899b9a0f32343c6872b694d7e04780292d21468608c9230957f185455f519b82be0e728aac7892e0d2afe3018621157d44fe0a485bc9c435af428a4d4d8afa5942662c1831a8d327633287350ddd2a562fb85b8926f17dc2df468781ce0b4228fcca3079e07e40eb44ffa7e613fc240846d0a3e1f243c487b70d0e551cb7687790b6e5bec1b48f8d239a56d466296428a3f2a5428f84ff08f611d463485f7247624dc659813d193a17acb548d4c9b3b0f3c1e880911b9936362ef8c74993b04f491d8c9d2d5204f46348d4dade2363490b4c9d98d256a464cc61b0c2a1b7c6ac49378bee164449b8c9d075e34d42be9154952b147c27f847b08ea115c64c8a949a67023c04883d0998b039ca90874a993317dc91d8cb3027a3314abf8c98998b1f34b788d9c993332fc63497130f4e593c64c4cb38b76319e3b79706952b31a4b4596e11a9a350c6998c4d26be349228fc4ff090211b423d840f0a3e1f243c495472dda16dcb7d8f8d233655b4ada451f89fe120423a846d08f6147c20795e518d217dc91d8a952aa257e46e687a70bd65aa43d98941114a21ec9058cb3227e16ec2ce8c672dde5c22659c5df1b69319e20783d719892a5691d840f075e17dcaf285170b2231a48a991551c42319c3d98941114a21ec9058a95154a3734ada802d02c232cc89fc13d06e236363b48357234132ce81b923b081e16ec2ce91a1196644fc662d6f3080e581a659c3d706f60f348f990fa952b2a549eb4c678c361854b7a4a958f021dfc6628cb309e232f228fc40f2bca13fc236847b0a2e120423a8457152a3734207859118d217dc6c6923b0f4e52241d7957f197e454c8aa964f0f324f5ca6a851f126a04f49ac8c66abcb035406f823320ad56d66e680332b2f0674b48523badae067491d557f8bca17b46b1523badae48ec0cc815ea9135be46e75359867a5b6a8cdcf8d03ba075ca46819d01ae00ca6e6c36706d2) (q (ReplayFast.packedGroup 6 0x1edc39885ef154a2be427a935f0bde17c491d8aa50f961edc3988c33080a13fc1eb9331069609bc62683af0402436c5d892db0d8e2b8c2de96c529d51b1e27a935f0bde17c45528c3309fe4fcc3e587b70e1e1dbc2d889350f7e1b6c36352dba5b62452998c4f50bde4d7c3e587b70e6217c45529331079e073457ccc330f962be427f865aa66313d42f785b70b6617c41a5826f18664d7c3e587b70e6248ec1d78aa507ae101427f93310f1e196c10081cd03a60f4c2a482ad09d21b1c9e38915114a10545d890daa66313d49af8c3309fe1f2ca4381cd0cb5436e867875721b54c1630b92dea33b13c46c94d2f80460b4266bc157206d1b6e39997372b8a1b6cb304c818f6e150c32d418fa60a063a638c8bd11a530e63c587cf0bea1e7a619c40703320f3a57cc405079a0cbc3e249358f961efc32d8747043d236e202941d07991b6e3e584ff0a92073c32d44ff8b1a161407844f589fe13d436d88db1bc230fc36d88db09fe2be45898b0f126a1ddc27a8de106c2334c3c0835529aa04f42de8c331b36185c61c8dc898671ddc6194c39926a13fc36d84f511b637841b08cd30f020d54a6a813d1626068461c9650926b236c27f86db18e21b6c46d84ff1b6e13d46f0877f1bbe31fc38b835729aa1e64365813d126a37743c7970726b2352a57cc6db11b613fc57c84f5187e3782638d23b19a530fe2f28db695f31b6c27f88db1bbe1e9c63f871709ea3784b4a8db691b71b6c27a84ff11b637ac58f8af90c2a4fcc6e94b1f8bba370257cc4ff0db6236c6e084ff09ea1b6c46d8deb0efe4fccba28c8727ad236e57c88db0ee25c1a46dcaf90db64fcc27f8b1f0c2a236cb048cca91b7236c58f86db09fe2be49f987810c2a321c6d785dd0f3224cc48686db09fe0fccb8383cd0f1e0ab464e8dd0963f2be4b0484ff15f2321c9f988db0db617ac3d38b1f1a5e4a3c6604b1f8f4e31e438b928f19952be646d86db09fe4fcc6438b1f06c20d543bb8c3f2d625a3c30a8ae30f022bf457c8daf1b9a17742349536987f1e9c9e18b3f19812c7e91d84ff190e2c7a59fc3572c3e4a3a58fc4ff0db64fcc46d87a7163e31e461d8c710c2a566a58fc8db09fe1b6c9f98b1f2d1e18543c083571a8a36bc2ee833d29aa460c09e96c6963f236c27f86db0f4e23fc49993c32346330258dc20112c702540ee48db89fe1b6c27a8c890e2e1e9c46d8c37030606846ea96a32339241661985bc91b713fc36d84f51b86236c3bb84ff0db613d464487170f4e4fccb518355242e04f42dd85d91282482c6ea86210c0628440c1820103ad236e36d84f509fe32249f996a31baa1e9c38b894124165cf49988dc28db713d44b1877706ce0da41b088db120a37946408cd704ca2c7c58d96170bb21b6c2dd85b92abe35ea482c6d509ea531c46dc96306d20d9c3bb84f511b624142ec85bb0b72052c2f58b43167e00cc2f484651b11241646d896306c22414b318c3f0c2a333cb248c7a987f258c46d89052cc60d841aa84ff190e4fa443d836f04ca547461f490591b613d464789632e9e1ddcb4396f11bb61854482568792c6598e3bb8a7eac97055c702561f8bb2598c2dd555f8296119401948db8daa236a8fbc355242d36ee1eb949c91b7198c3d3896306c20d5427a8dbb187247dc6208c7518fa1e1c46d51f789ea258c1aa83610f4e198c6dd877718721c4c1b483670eea1dc413282250fce099430a96a916162c1c6da8cd115c61e1c01984690b7a16e409e85f706e621c40ab887d07021b0c13c97511bb1236e310859f1256236c8fb4dbb89ea198c38987a712c60d846dd8c4118ea1e1c9f9961f18f936ee27a86630e261e9c4b1836106ce0d543bb84ff04ca08943f3861527e636d4b548cd115c609d4b9683af2d55258e4b1964b1902099427a8de5247636ec3bf8cd70bca557ab38c7a70c2e5c12b31c13d242d592e36a964aa89f19dca27564b92c613d4a63d3f31b9e198c3d38dbd0b3e48ecb2553c988d216f2998d6ef0c0530fe9478c3ea5b35cbc3014d2f8efe479c0c193c8933b531c83949638daa258a482c2650fce1a16482920106ea0dbc09e87670d0a16f24b1d23b1a5e13d44b181831339258e30a87a90bf25d3c4b192d904ca31d42cf966292c75d3c3b2866312c6371a96cc6150f5217e4ba787e72ce24cc24cec4f51a5e18543d4974f07a60ab44ce86632d0e099462092d918e92676ba78c8f133a3392b43c6150f5213d4331974f0fce2504900890b0dde5a1cb1d8c40ad0f1ecc434874f05d534be69784f527e6376c3318db518fa5bc4ba782650f9a0fccb0483cd19a20ab4b9a890f0dde1ccc3e24d6388061e446b1566b842e055c7ff4d2f9a5e59ac27a96d703425d4ab35c4f52e9e59ac0d096f118fa376c6a48c1d19a236d4b43866306725cd4b6d566b89ea0f3c9f983d718fa352460e8cd12d0e59aa697d23b1a5e4fccb434d2f89ea0ed427f826f1a5e07340d09085042e3522697c13d09ea0f3c1eb93f31a9234bc66857278bba5c9aba9c6d918395d4624a86bcae9f1c843898c8ea33b46743018dc2ae7b354c38b87a707ae469419c8c2aa5334a642c05731914e1ff2b63c9352db55a6639987c6a2bf0c3c8af49578f02255ab32c2ad0e661bba4b1d6f12cc6198c4b18ddaacc71f9c4a1891911ce180c668564b99b25cf4b25559b8bba) (ReplayFast.packedGroup 6 0x26e4310862513f61774207877b00d601a42ba8799126224e443e88d911fa175c24383e506ae0e04a4e86a304f609f44ab87ab0f5e37c4a6a83e70072224c3fc807702e6040432543e58ef617743c88799126223642eb893310e6103c50b8f310d321dec03586a50d460f943b587bd1c191a66036806b1c061a643b543e580d601a4351876b1c0e37c41b783e50532213ca414f318f9a1e443b7876306b2280453f89650c3a53449e149b581d2039c37a874a8aeb26e431186210c4a171c012806f00d601b480d8791142e14e613d89b4804b01bc03580691cd201b480d87cd0f1e1dbc07480e701ca017c01280210c1618343db944b035206c47c0874b0a2656ec28d85390a6a14f4a9c90210aea40ec8208f31202600f408091329f0301bc03580691cd201b480d80e901ae005401186e50a121bec39487250b2e408405d827520823cc48098101006e0b7c97a49fb8f1227ec591c791076126464dc80e501ae01ac010801513220534116820d028a3e024fdcaed00d61e443e68a2f16461edc0ab95390e5e1cac4fd900e96471e44517878f167226e407480d700de01b40358ac90b2e15f48a490f9206a0dec352913d0f7a45623eac03b0faa4e5a587d44100ed26e658789b8962b01bc036806b0f265ddc3ba83a6961f2c3c3708b22961f2c54587866d00de01b4acd4b0f8db22c3abd4c5f32a8d2c563678b14af4f4fb41639680a7db1ca49f657a5865e094ca8457718d66598297dc1eb25f534fe3e68d3ead8302d49cf49358e2624d2ae2c7132b8956363e9958cab5f1cbcad755d58e025752946c72b2519410e07c9042a1971c9c865517d8c3645f2a1ec7c9287956fe396977094371e9c50d45ff8f5217fa95bc321256d476635291d909690b9e17396c085d356fc94442e78f5a0b9c17496cead8323fc3f3889d24025b0420c4345868e0d1407857a38c2e1f9abd0c7cb0cb550f63c487bf066a50f2bcfc04d00f95e762f78658af371e3c3a487c0a74b4e943e2579982324a02bcbd22f2f2b480c944579384525e32bc8c14529a95e3e280860aaf1b0ff41fd80f0a4971f2c1fd87c10652492abc5c7110e3636aa7f0cfe11dbe05a481b578980a201fabc3c70715361b02bc2c08d01261532bc1c08f01261842bc0c76f0ee204eabbfc67108da1a32bbec17302ce39822f6c5e50bda2a3abbdc6b10ef15de611381dcaeef1e4c35e451f9b9a147abbac61b27855dce2d385ab035d147e28f8032aee319cc134868eaedf04bc0ed55b981b656e2bb6c1f5035d5dae019819d1b39550e15993e685d70acc1754d8d9b1a320a7d9cfb31d1e550c72454bda97a1bbabb4c47b0a9d55b612e956caecf186c79b4d0b8c2a5bda67fc46d0b5216f267eccfd1a16185c67f4cfd8c2a186c67e5765855a4d5abb1c08f01220f4a74cc0931d315d8606a80e1069154860cf9520aebf0c8c19487068b2703642c9568f8cde1a3cb47975d80ba1a328dbc043236d5d6eb1b83b0a77707f40d7519d805a4eea7cacdb5233a371a74cc445006539467378fbf1ca205b47ca4e6f9d3239bc0b990049d33059c0b48e98aeb30cb416b57578dd20aeabaac4510a214e3e1d1938f073d5d463b986928fd71fac1b7573d86620a3a0cbc19703ae07dc09d556daada50ac94157358a0a151a8e6c5af0c161834289819f23995cb60cd860c8a3f05240ce851eae0b048414b89a6adb71dbcb7356c78f264c4c3bc55258e460bc26a6c61b1a990a5e14b8ea32a4a4302a45c359291555fe2f5957ead8b097494156b187465aae09a8778ad2b12bc2628ed8ad1f19bc38592ab0d1d4c4e1b1968e9d93015c9894297852e3b22b47c36500655a1e09089a6acc30ccc147429785460a5c7575651a30200cc0a485baac3f02d42a54ec9a1d2549476455d386d61122aafc78d2abd04b6096812f0ef11e861d587a0ab371e2c35e555f86ca0e7aa63d4c721d20a847644849847a2122a9bcc2504f6378aa6cc21f01e202a4a6c55218b5e1832a8ec3d92699531e14f82a91d5d507616389cb0cde1ca416387070e1615bca0e95d30a21521e2bf857d1ab150769af866f0e520b1c38580930e0e02d4ad78ad30a0e0c24194826906a2035c08b8033033a07629b0c7bd0ef14d7e39491d6a6b30fbc9b053318e5246c296dc5ad0a251a1e29a87b6859313d434387d30f6e1cc4164960925b50b2627a87d30f6e089c32e853f0b721ddc1f982c8a5b713d42f884f51a6f1f4c1138d36a59b34840ab8c96920b1ddc57181a1120947f62c490db8f961952697c731263d1a1e36a8686990316a423485b8989736a42788dd895f3099464649058eee4e3462586108d8f15140ed46878d8e13d43e587b70e622be416487770b7616e457184690a7e54840e6865c859313d43e5935f18660f3448282c9065e1f043b785b915c611a434349059a5e241257cc4f50f961edc39886c715f21ddc2dc853f0ca92be6203840509ea1f2c9af890500465a4462681cd0b7616fc3b7846f15f131363e5865895f31e7c55249058f9613fc32a46c789ea17c42f78aa50f961edc39886c70ee224143e149358cc61bb2482c9050eee29fc3b887cb080a101c1e391fd126a32040ec49358f9649d449a86db0f7d24163bb8f8d120924d62db81d30a911b6e2b792cc8d8f13d436385f10bde558c3c794ea8d8f13d42f8935f0f96))))) (q (q (q (ReplayFast.packedGroup 6 0x28042f98121141228bc2d3877f046a182c3bc846f29ad017e10c82411372177c310812100d601a402f863b042e54d45388a072a5628d42f98a850efe0a8c11a817302ce1354736405f8432090406b80e504660304afa8a072a5628d407485f300bd03a6037806b00d239642e68e9280bf1eacafa89531372188453880d701ca08cc21485df0c460484037806b00be2a148c4877f054608d4499816908ea21cc8008a772506171c12d83e48183086406b80e5046610a44dc82410bbe1884312812100de01a401080150182173c2e681531d2654a40b48fb9029a16dc853803d054203a41d7952b047e03fc95382e914bd08fe0d8806f00d23a4c073802300ee1fd43fb8825249e1ffc0c89245209e425c0e882cf1e9a0b6405040e98be6269a060c21901ae0394119842900d601a472c82a10432035c072823300de01ac80085c70b9601a472c8e01137210a42ef86230242017c074921f113e226c40f823f02f6051c09f80c100ee1fd4927827f050603242448b0e818301ac700823f00d23964037900101ce017c06280c101fe03d413f8ffd1e4a213417e87d91ff210fc1b6876a81d301a403580d701ca08cc72c806f2002048407480e707ae0c74afb869f0fae040407f80f520064a9c7fe8f250b2e4e0c4c8442980de01b40358ffb0b9a4242120c241004a10a4b839279140110a64dc85df0c42039406b806b00d2008400a82331ca205342148217146a4fcc538442980de01ac21442419372177c486802501ca035c037806b00d2551c12082331cde0a8c5428217085340142e690b085471dfca69424180d601a43e692790f8628bc20e877f1cde534a11ac5d929a604f4a044219804a26e407280d700d6177c10c82352a9641240b690bb046610a420e87c28433278c09089b901ca035c037806d00d601a402f8219145e256c93c952b150a08cc34c8a5f042e04f42db87ab05d2401c74d9095216642ac944829d01fe17240a985d1007a10e4438823f161d08664dc85df004a12ac3bf89331272221c47e821905461f34b8387b70f862804387824107ae1eac9eb89d50aea4d5c467861503060acc5068a170c1e142451542a393c626e407280d7075e281c119866a843324cc43989b90242039406b806f00da01a493c952b0466213c09e85b729a628d44a8821704320dc41ba92a71d36425485990ab06ba0a8c21c87d4925719d49f6484f80d654ec4278fc102da3e5a427c16902e6401a34cc9b901ca035c0358233150a54ec10b8fc102d2401a326c3770761192638d8f3c846b01bc035903922b617148a640258f120094326802515da177c4dc4025804a1a64427823513c624ac3c8864892f31dbc53f4649945e26e407280d700d61922495c699046a278c57642358d3208d43c48aec8c9308cc1d7966a846b1e2434c8791004a1e3c59c876f075a28bc4dc8621160e039c072806f00da01ac495903121ea0dec324840d14fe55cc11a909e925701b403585cd2ac24062486c06f00d6452c2e69036909f1e245424699804a1a643ca877b0f22281c1d783572dc654b234cc7910ef626e43cc893b114a1e5401280e501ae01b40358069042e487c1198419075e3a3c8478fff053a266a324c06f00d640b42e6913a843324ec452893911fa08643248107083119ae10b90a48ba706841e7427d910e15d2120c72f119e2832012c77b13f626e43c787910c9a1e6449988870f9a00943b7827d0482182c30687b709d2060c4da87c507ae15d45298a0127b22964394872513b259245264539aad21f121bec1890c0509063bd878f0f221e6449c88fd126221f4499824107ae1ef433586430c8a041429c837d0f522384443877b0eda284c500859f22f60d649ab892b09d21bac156870d14550df63d488d910fa2384443887300be0d5c1be837f0d322b84529859f22f6180c944928326ae174c11f843d0ab6011418b912c8d3305b403780691dea1a947814539942e2bfc1ab853906f919ae3bd806f0c2a285c57f835722e20df2120c7cd0f1e1f1433586150c361edc1208aae8cd719ac3e6877b0f3224e447e86450402561c219466b8f9a1f143c791d701d2039c394874a8c9b1e3c4dc85dd0c9a2b8213ec7cd0f1e0fcca4a87c501d2039c3db86f70e9500964dc89fb04fa0092326c121151a1dbc07480d700de01a42ec92290c9a121e0908a8d08ea1b1456d427d8bd61e443bd827d0cd61a640ab89651e62121a34cca1312f20d5c243466b8f221dec3b880e5004206ac8f3866b06b21a6424389788d3318840ab8a1684fb1dec3c887991266221c3e6827d0d32284c3108a168d331f343bd878f0f3224cc443827d121a055c56786150d3228fc1f994950f6e1f1415686f70e660904573919515551a663bd87ab29a24f5a335ca3f0c42291213ec7910f1e1dbc53f860b0c1a1edc0c189b50f8a0f5c13e857502ae28022bac359077d121e2f5979087cb21cc1ac9283251224ac01d813f0d4610fc9978012804b27ec3c7802504fb2b8436889ae804b1f343c8878f137227ec3bd85dd0c4a1884311827d144a2bfc1ab84ab293a24cc49883d710e621f43e2838107ca171c01243e5881e0f9418e88d9024203a407385d7047e1dac21f848d116222d445b889524920f9c140928304c219ac372874a87cb0c7403580690f5637c41b783e7053208e4ac8889284fb) (q (ReplayFast.packedGroup 6 0x39a47d981e700ce158410d883f107a209c3ff88eb1176028412d8e5704ea0abc72f86d31cca0c841898e73046a15ac54846d383fa0f240d642af86320b74732841b046909d60f391a90bf218aa12dce710306096ca3586d284b317bc3e982010cb612642d8862d01ee278c25e803f0c62103c51580851ed251ac12c81e1043620fc41e88270ffe096c98c80a301420abc1c88067117609d476d84eb8bfa3b821c8cef50bfa3bba157c4eb1df61584777427585b20edc18682af04ea3b1c2fe8ec484eb0b3c01682530722058212cc0f713c63da43168a2b007e12f404287d3081e18c47448e831d0a079c033843d0436210441f87ff01420b6455787dd046e096473b82750d161eda515c1730c5b08043e9865b0c5a07840f38a3f1ed23ea2316c7d301ee278c25e80952ef208043168a2b006e19642f785f11712103c318821b10821fe437080769457080432c8e530bde16c424c8b7f1c96173471d8f691c7a271ca358a4d170118b607b89e3097a103c3188a2b1ed2291451f821b155620f471d8e5311d615842e6862c955712dc522cf690946126456d4a2b8946126407b89e3097a103c3188a2b03c2086c41e88eb1556271c7f491a91fca15745224aab881e03dc25e863113c628ac0f0821b107e209c5709107024e06442fc91a915552b8620780f7097a18c44f18a2b03c2086c41f8827138e46a45558191155f047c93c8160955712dc7298a4d8bfa3932522c5fd0c5528ae2518499155d12f625e8a4d148a128c5708499036a06e45158aaa947f079c0f18f96945706e47b484a3093205b425b8f8e897b293452284a315c2126410080f713c628fc0da81b90fa6392c71e8f691c76078c32c8e530b9a12f45154ae78bf206aa25ec4a30932392c729856100ce0214318841b22c2391c57384bd10252b9e186830f06220c547228e431caa0f2412586f705ad2b863e9820114cd2b3e12991f486874ae41a14a3f84021f4c5338a3f037206d44f18a2a947f278c0d88a450946293410087d30cb216c42db8499159e2b848808a910a7e03bc07685670c1606b40d5802d003200bc51f813709060f3439682d095c31f4c9e74adb9c9605b47c74acf836a06e4557ce3d155712dc7d14a918f6e14fc9b44a7189921262522c7d304022914533c5b70cb1291652291b094b31c7438c8c5c948b299c2dd85ef0bb2278c52c870f037206f40da8a4524f24f5c3c0877f195129be06c80ed0b29299e10087d30b62196252cc2010fa629642f8865894b3293429f81b9036a08043e98d61013e318c32c853f0e52294c6c48d611ad616c493c8cb102ae182c6ba84f11f4a3da47c84a538ace5bf2526c2010fa6196a50bc019142d29166f78dfd02da3da46fd4a3f805e00643938725090528d61af83be945728ac7b48f9e846b08d4bbe8e46945708047d949e384021f4c02889e3022a19742f7807e944b02240438f3a942f00bc2414a0d806200bcae94a0782ce3c4a4fdc089061e0b6c43549e384021f4c02891ab00fa136432e49d9915a201a4eac115272126e6027827304da26d6396868c935f1e7c3da933b06a1266e5cf821716ed2646125832b0519256eace804f01b647024a9c113252d254665181f703ad24362b6844b0941233e9e0848d1187003400891768a5314a417842198e4a086244dc5650e79224e284861090bb1884a05484f98d61b845da48258bb2585a13ac05d04e9207e30e8a10901b1dcc30647d58e4e509234cc50f0c15098e13192828cd7017474c45d18a6e50522e7c8ff0b972274b8784148b931eacb02448980e2531a243cbf90e6a2fea21fc7110e36301a214c3d101221edc393872f24090af616582c109e90aee0fa808f0232496a083c1f50351029e21e855b00ce022c0f488132552231493787ff09ee4a840c480a6800f1ba418a855f0a42001c16e8005000613e415d885d1185001e29082dd0dd20c54083855f000e02943fe8859114e0af40c484fa87cf22e400943e580c220321b6d23705210bf6048808d06062662141c51d24f909f62ad843d0915096e09181e10321090621187b6847f07c499f423582e605b47c442198cde1c1a0a9c57d2435017e13e889c804b017c4dc80e501ae01b40348219004a29bc11982171d1e423c15089ae804b08644dc805f02a62bb42f5802500d601a43e682412a2a3f8450987b70e1e08d4b838a3e846b1e044dc85eb02422a343d5928f0c2a186c5678aab08de08d210cc05f02a62bb4012823f0482096c10c81530761096e1fc83b084831f344dc805f02a62bb42f58025027a1f0c1f983f9147e284c3c094d2847f054c1da421980da01ac1d38b150eee2b8424385bc82a7017c09097a9151903062ec954680bf0304aa389b900be177c0ab80c100be0ddc03583b1206d030602f80c102ae1f2401289e30f860f5c4dc86210f0e04841ab837f10fe2204443889f0be62a442d3860d030615d451b9707243e299a074c0ff00ed030602f80c102ae0ddc036806b00d20ec44e78e6305424062060c05f06ae03043e681570bb2009488c949c8183055c2ec8377024226e407280d700da01ac0348233075e4ec47ff8e63203204f42db8357042e081410a902f150a00f48c4949d054624cc18e887307ce0dcc44982992665017e09080251372008401182190c42090402f95dd2e0e49e45048a1706d6) (ReplayFast.packedGroup 6 0x2a44046808f0d3a1a6c00390609c5338a434e869b21c938a688d869f21cd28a634f8ef690af0aac05380e101aa0d441248a1e8557029c1c880e101aa023c336977704f228a419b834d06a21cb412496372aea274c53182570556215c9414a2989d63e9404883a5145238a45a189d314c627fc19d82b31d7d38a600b802923da551c1c2826d286e16c4b4440a7814e1e8e3d18e2787e634ca053d4ab014d295ea9e8e3e814f13ac0534a2baaca28aa053c391014e295c51483f31c4d28a604680911451389e00b802904da2564b9c89fe94af038406f87a3081925660468091024f38ac0938e2705b638b2093c2dd05be3a82053c3911f4a024c04680830122023c52b84eb1cba25645198b43151234cca598a631c520f6473f8ec11c623b947658e65056a0acc15b80f90ab610f40f48127014e034c3f084f11056026c0c84e5d8722038401487891cba19b4b334e5d95623e9407180e10e9538de30e93be9c5302440478ec31d6a3a0a52bc08d012234cc04c8a298e5a0c1a1c8c4eb072123be07080df01321032476c7712af91b2678586831e2d13ae06a801723810e96048808f07490e46048808f11de0e441d2c4032cd90e4647784eb072228a4364869f06ee03840468017012200a404791ed051e09cc74e8eab1cf238a411d82df11da3ac497d83a5057123b61c588ed1cb928a60708017012200a40478b2b167a295c1248a81051e27241398261250639dc74f8e9d10e60ee414f934a91df13ac1c888ef0d3e2cac572869f1452037c04980270122059471b81571cbe39ac2ad843d091a22dc92486d922dd38de36e89c891df009c06f80e100520a5447781651cb923be0708029052a23b675d808f1cf207a40498eb7087a156c01580170b9a17f431788ef11da499c45e848b09ee128c254851b09063aca275c4eb1cde024404791ed1c6e0ea41e8896c9c6f47b435f80e101aa023400b80910052023c139835106060eacb368e851d3e3afc50282a5133113ae71b80931db6023c73e91ed271a13ac5854e37872239bc71b83a907e625b249fc93f25d246f271bc0911c6e3b140478e7b07561a5c1bb838b1cbe049c9aa8ec69d8b1f2435f80e101aa005c0148351075658941398e85811a024418182fd0db22cbc4f982b314a10bf64e682fd0566267a71bd54701c200a471b92510122024c762808f1d0a1a5c07080d501063adc18b823d1df607b42b09177053e4abc7684e378126023471b80df01f63d3c77c841d24e939bea5a8b349c5738ac74f82e31d7d1afe3c786751cdd0e467fd86bf07213ad61dc8ee28723023c7418093072138d6049808d271a2c2c2788acd0b12152a35fd1ed011a038406a8017012200a435f824904e63a9c71a8351060538d60468e3501223b0c16f976113320a9476746bf8f161a5c07080910052023c14686bd0eea1afc1e9896c8d7f0384014828d1d6a005c7fc80911d860a6c35f927122dd1afe0488ec3047a023c741808d1c6a038406f82df0d7e0ae41db958e9ff73fec36186cf13851b2659a86c913a5400627894be8723183c1c88b0a9ff72724070801700520a3c75a829b1ff309cc7534a558e5629527f4c5f328413f96018802f06d51b0633686c09f7f1c543d3859f09e2246448786ec95ab11ec56a928c9f730c2418595bb25c53ede2d6860a9f5b3eb416194889f5b00cc0d38d9c9f5311a4282939e9f4f19bc01782c706d24fb49ad83d30ade069c2884fa58122024c9ad4fa38e5a1204ad64fa1858e45ac184810d01713e76339826925193e5e396847b016a4fccbbf920686bb1e9c38893d682830d740a083709f23187447f4f8f8a06151a7c4d6ad2cfa31fa7c0c2270cb13d362a093b69e97045c1854f3d8e321c6c6c744e5821e04242724f3b86b23cc615983c29e4b19d43834f0383ea351a77ac6750e7e1c1a777c7a70cc6279a770c3d91dab1eac8d246c193221b02744c12d006539ce1cf83a303fe5ac40af4e7185860f4a737c73f0d6d39863998b369cb3006c9a14e578e5611ec3464e558e5a48f2729c3b51ca31cfc59b4e4d8f9248d2723c72d0d1d390e088822c9c7b095c9464e3b88f616e2706c73f2c85381e2848a4e9c071e3c39f86b8800f441488490ed000e3d6a1adc35b06e137f601880290046006ca444dfb84864eca6f8c05b0b71182630483d29bdf1cac34a4c07825604bc3064bb58a0a11525cfc69f063a491a52dc56314b52dde21292ee967303d403b4aff865e0b5a570d17f07b24a1a56dcadb054a0a6c8744adba19e0a7c8604aaf8f9a5e343e14aab8caa046432c4a919522440c34d910a95231a7c34e916894cf299c0db81b31e95299e79f81b9209928ae5158f1893c7278c7864a4d803a01f2522cf1f1f4e06d47df4a3f9f4206d47db4a2b9f7206d47d149e39f3a06d47d644a79e2e3c3478c8563047210e425391d891d725a44758c2b0d8630ba4b4c6e10daa1b2c61348eb8db21b3c6f4486f966a09944ff484392d203c210dc21b108621ba420d54502f205b481b483f907e05e40b6902a907f39840b78ed4907b0a4c147838f246d18b60158482897b036c2ca42af825a053213ad1c92765096e35e97290d6d00fe3e9820114ce00fa12cc253059d00fe10087d30cb216c42f7862d01ee278c25e80952ef200fc318840f02ce28ac10080850fa6196c24c82591ce2))) (q (ReplayFast.packedGroup 6 0x1c3708ac512d9281606f80d51c4e08ca4f9c0df01aa08cc71380df01aa08cc93c809893931ea43d58a48933f267c55b86151565267e30b861b15e925b679b899e92bf1e541da49598bde16ea3d1c017004e0534046895f135a26640a2809f1e250de600386d514f50bf600386d513e5007e00f8006814f0ed41d0401f8dc20bf2003c7a3297e1e8c4b6899520ae1e8c1bc896d003e298c59386150f52029c003833712b227fc38b890310ca0bac12e89d292b30de43d18b270c2a1ea450f89d310ae1b6459a8f370cda1cb4b264007814e1b943d1896d132a0de400f8a6306b22c9c30a87a9011a02440038ad306065e2c7c68257027a4dea003c7a312da037c06a83790466007c0038017005227fc04c8b372386274cbb8826d030a2562053c7a3014d007e4ca801f0056005c0478d9d07e657924b6c7a306f22c9c10680df01aa06c4116896d0362009c00b808f029a05147cc496d964e083406f80d5036208b44b68027002e17f40a681451f8125b60d88093011a009c00b808f20a205347dd486f8c424b123d1c00701c600ac25080e30056001c72691d28dd70b7c16e8fc686f3001c071802b06f2474c61c84a08bff1ca4511437986f249e42ff40a7814e2d0a2ffc96d07ae28141bc85ff16862a2407080d5012602441d28a6310de1bac9c68b0b10ae272456686170f4527260038093011a1cbc9cf854b09922a02437d38d16160de41d28a6312da0f5c50285ff168627244378a8093932a2407080d50122023c4ff834f067a0acc83285fb291525b650283790f26558a375c9ff069e0cf415991128bff1cfc4e4437986f2029e05389d286f3281400380e301be00ac0138b4323a62bc40b28379137a26549c68b0b0bfe0f5c699809910de1baa2ffc9bd132a18642cf8a330bfe0fcc5318099031228d4437920d0c0d21be71a84f115811bae049808f14c625b40c490768bff023c6998a6312da41d21bccb43151228cc3c3801f0056005c047878f0f964e34585886f0f821acc1bc83d91b3a298a1bcca8910ae038406a80930122023c57089ff069e0cf4814910f20e244bc87583790dd617fa570c0931a66298c3d186190c2e2654566846f2d8121be54487a71466215c1eb886f15c2469419b94ca95c3185c3db8ac18e5e2b32437c9ff067a12249a6861710de573c5664a8195521b8c4e94a05800e038c01584a09393024c04894fa92ab1dc43ba86b690af1c643888b351f4a2d0a3d1c7ab011a024476a8f37066e095c18144898e3a516a1eec2b315c1061e30e9630814b12dc4aa4007800e038406a80a5030e0f741a894ca87bb1e8c244818701aa03841a482a705520184049808d0106005c0488029011e09b41ee90cf21aa41648698f5321920a3c1c683890ab610f425b80f50d2e4034868848d03d20c643f24843828a3dfc7cd47a3830e12243c687a323da0e241c187c907ae038c07080d5002e024401497630f6e0d44421899904da215c7d2951f05fa27243a58e2890af267c1ac89c3140a0dbc438927726ae0bf435f86c31391210e0468017012200a4396827306051e8e0c38489011e0244b36899f0f1a009c00b87a3029a47bcaf247a3934a037c06a808d011e1e8c4af81d523de08ca3d1c0df01aa024404781b1041605141158f991f5e0ee47da4489a3da061c1d543dd81c2035400b8029069209b40c2418784921e8a0c2c2a105520a9c85f40a581c6038406f801f01aa024404780a514c60e941e9884311da287a052c0a5030a26f459389d3014e2d0c3d38007054e03840148187051e1c4436c86e3166a2aa4ae797671599061e00389d30542029c5a18185030e274c50f87930db2547c59a4187876e018407180e101be007c06a8093011a02440478843296625b487b8f5920be43d4871901901ea00dc2ad843d056e0ad48964185800e274c0c28a8913a6029c5a1800705520a8403080e101aa024c0468083012200a404781872cda298c244834913fe0acc870911322223d7c887828f096e156c21e80f507ba0f6c34b92688913038406a83510911061e05289d3014e2d0c00382a9054202340488029074a298c0c394ab06060c1c7c6872d276512260468091060e1cb4737418781c20354048834913fe0acc8708389221902960528a63074a001c4e980a514c6389c0c2c0e301c2037c00f80d510860eb41a88488814b26544e980a71686001c15382a90542038401480a5051e0a343c98e6f2a9a06140c382ab13fe13ae38b82eb1f0a218a155c72d2361061e544928310e221cc93b889d030e0aac2ba839187ae558a155c3b90825061ea6095b6830b26544e98b270c3a029c5a187110e661eac3718aa91206573c3f697031599054630e87ab04225b42053cfa50db22cd2052c995014e0544052808d004e0244047905d1eae42f40db92bb1f910546049808d004e023c8628f5d20c606dc95d8fce814f0234013808f1eb6418486181b725763f32052c007011a023c05294c11e71029621e855b056e0acc15a806101be020c013808f01ea00dc053900122f2029440087dd02a2057c7f840a7830a061c3f040078556215c0538391143e1e348f784eb0492038c0708fa50e96001c514c72b1c55001e01480e1051e038c06a8597000e27245408b1915820cfc2be8ed2800f001c5148ebc9c575264548c4712f09001e0488e290126) (q (ReplayFast.packedGroup 6 0xa7c57a8f1f090a3c748d58f17087212cc34f83110222470497b80351e161b2411c934095eb275457a8f1c96270ca40888b1306a13ac678983310712543c8e14ead894612fc24d84431e2d3a861928f11066605663a78f22801f0c94788833315f9002e0f7806306f60024459925924f6003c14340098012002c0ac4e9d850e2064a74485983c60794423cf05072e3c52358c0dd01b2036c06a86b11c4a045472e8af11e391ac611d82570d663c6434b80f301ba00ec25b82a700ee4ebc3fa87f71e36216435888471e220b6ca1a82670dca1b243ab84451e3a14cc28946b182363c7435885550ab23c643598f228d63045c784811b1e3a03cc06c803b0d2e022474e8f1925d63a8418c831b1e2a3c8c35586b11d5a596c7824ead872e0594755c1332d553a86030816d11763c140f081e51e0e3c541cb94309d3b046c78e803b098a2b8434b87f5249e3a747868e9f8d662b1274ec23b062e0a641404e8b82da3892742cf1b121a3c62422c16d10893a0e2e688449cff4bcc7894e7d9e3a514c08a84cf1e12389473cc1791e3d39de2ac8f1c9cdf3c4c9298f0a9cd7045478e811315e1399637282d69cbf469c78e4e5d80d2044c0784e4d81120c644594e4586220c5c78892e51e1d38fea298e358aae3c82718c44b234d38b6224943e9c573c4c714c38d1e09389e24694330d2e1a7c7918f0d2cc22d1e00d91c0965f3c1456fcf691e0d28162528f1700a2128c03f46578ea23c420aec24b04860c0c78e855500ce0b6456f8f09020a195c18487b503ba05744a9c41b1e2521160b28f0482bb092c7878089049a08dc0168f15079a10c40ae831903524aa45028f068caf092c12189530605093e01482431e162d1c125801b00fa093c26686910d922f9c9708f17009213440188b2f1e1e08dc71382d904ce211442c865703f207d478a82b91e0d195e78e8f1f1e12190432b8c1e9c4f090c125801b1e162d1c03e824f099a1a443648f6717cf3c3c7858f1106060b6c5f34b47849e092c787825701ba044c788830305b62d1c26686910d922f9e1528bbc968f00c48e94b2f89a62cae8e980dd00f92c662b08f20962710947894afd8ea23c8a57acadf15e31d5c7884ae1820201da56fcf13158a0ca408891b4958b1d347914485822212142b985d9158a13740404ac580a2470a256c4b1095a12947128f1f237e3c5a0aec1e503de07ac7848f051e0e0e340ae4ac1871a3c4a55ec991156f0e247894ab380ca204c8bb88c5002213f2549c0dd065a54c2529c0891e0127ce2998a52813b1a744f980018002002c04e4a918eae3c72544c1df02c52a0614d91e51e1529ee003874d0e9e3c747888327125d298e707857484374c2c20881e50435297605481dc947b1e9c51e4a51a1463a3c0b88ffe9493292416f82db1e55292679382dd201929163d59216947b1ea43d58d10946755ac76b4a2394463fac2928f1c9447149c28e8f1a943f10e4a194a05a4de0ae24f9c31f054220224e6c5710941272630e90b69387270c150829b1d45270e86082a71d5d26de1e981fd079926ce8468e8a935b095c8b5498f931e085c1068b46931f2f9c1058b50931704dc0d44185931e06144c5898f030a3a824cfcbb117d1263e15282a705363ab24c5c29f1d39191610b90090c89261e0a295c09307014403e497f822602024bdc7152ce125de108922e92e7017c209496d8f4e4f0a2ffc61b2e2d17b62be864a86f31cac1bc42fd928620e40e2401f9e8e2912003c01f000e1b7c36585ed12da0bf42ff938d130e009c00b814d12fe267c0a28fa512e6263c4c595cf0f4625dc4c184f10afa5bdc4bd499f930e17fcad4497f92fe26660a295a8930f02340479057130e267c30c861d13323d1a4d2c475283653224cfc08d004e005c047814d130e186430e8a4513334e3457a85ef1525261e4b9898b2b9e25dc30b938d12fd25b62f680070d961b5400f8b2b1332261c4b695a8930f0234047813d028a07544c349998e1e288ca50496da71a2694046808f0c3207644c345ed800e1b54013801705fa05342f685e515bd17b62ec93fd0bd917fe3878ac506f311ecbc242fda0ae007e00f80070daa1b8436f89c313521cac548401f81be035400f822b1366007c9c6820113320de44cf89a50c2e1ea42ff8ac512da0bf24d2d27f000d17fe4cf87a90c2e13c417ec0070daa1b2c5628b2f16565b442ff833d05f9267e00386d515792666003938d133226b44d28fa5000e13c44cf49ad935a001a4ccd38d000e26644d6c6e1136d26660038999134b1b844d649998f523e9400f80070c2e26644cfc6e11399266638a800704021b844cc96d1134926663a78903242e2444b29496d9206485cb6889110ece1d3c376401f92da089c4cf801f002e009c0a680070f461b7c0a289728f4717bc9fe401f9f4a005c013896d044e0534003879501aa02340488029011e47043d1975b084a532c136801f1fa23f147878e4505520b8c4cc47a381aa005c8e0802712da089c0a6938d1c92272421094cb1fae0aa43d149c981263f740488fd3011e3e7c6998fdb0772292451e84f114b9267e4b68227271a080400386d5158a261c57e94cd028a1ea4b5a9217245e0d54bb18a5092db4e341008007133e28144e4896d0daa2b145898abd0bd65c5a4b6c9f3271a28144e4899f011a0244396830904ae) (ReplayFast.packedGroup 6 0x123c78c890d070e3c7401a8f0d00ca077c0758f1b144610ec2c088d511a6234445588bd11760a0c27c831706223c2c3728f0f1e22091417982d0928b123c78c80ed093d205634b848f1e3200d478681df01da251440a849b2826110c78d8f17011600f415083e4928b00d424c8f0c902b1a5c763848f1e3200d478681df09963c5c150803d07ca18de0458814891f00d4786848f1e0a07fc78a831d070e3c740fb8f09020a18dc71284b10aaa251415087d68c6f2e7c1c38f1d0aaa123c78281fb1e0e021c0ef80351e1a01940fb8f09020a07fc78a831d01a623c445992671e42135c78f85c10c6d123eb2d848e89af128c26c932b1e2d123e1c38f1d091e3c240828555006a3c3403281df01b205b471284d71e2a07f47838087128a3b8c45992670922128c0404ee3928a0e1c78e848f1e123c8431d8555006a3c340ef83111e223b8c251913109213b8e2478f0902da25fc7124945806a1a7c78644d7870e3c742478f090aaa041401a8f0d063a1a7c005448f870e3c742aa80351e1a2c4c0fa81f91c4a3c1c7908f15020217344a24387806a3c341c38e251df63c4454083871c4a093c78484d71e3e123c0b78f04891f3bec78883871c4a123c01a8f0d01b207fc8f28f151e16470418e8239003a3bdc14044d79df63c441c38e2509b625fa247c85511723b8c1c38e25006a3c3425184db09a2135c78f8f191e2e1a7c24785c11e413bee1c38e25049e3c2401a8f0d03be0a7c18881031dc6128c2688f190d3e2c644674ef78d2e1a7c8d68f189dc70e1c7128b9f81b202025bbd2cb1e110fa620783e8870f00d47868b77070e03f478481f71e0a3c840fc8f15173e3c6407680d9257a3b1a5cfc37b05421a7c25b85cd173e0044932438796ee00d478682a103be0e1c78c869f096e233c24cc31d1dee3c521c3c0351e1a0a845bb81df09323c6c0458ee3050a3b1c7918ef71e2a3bec78296e5005e0e1c7894efb863a0dec69c869728d13bde0fc81ff049a3c22772d3b91e2d3b8e2678ec6813b0a8418f809c9d97094c16b4b779e42158478c855d1e36126624c8ec6968f05b47844af585ae14641db9362902b243478d4237820603fc0a7cf09049e389201ac03501d62bd47894035829e3b2c11b803487ab2adc78a423781b22d1a0a7c14f1e460a14712414f9e0a03ac0a7828d2ee20ddc78c80351c4a05b47848f1303ea07e478394451e423c5411b823e806b3c1412780351e123c440b78f1f13aa2a420a7c0d9003647040a78e25049b05b4782414f8486092c787824d029e036478481f503f23c1c1ea8f151e260ee45bb88149dab1314080855707c920567878f0b1e220c0c16d8bae846f205440d926f11723b5411b824304963c2c78782b905b20b6ca3d8f109dab0a3cbb886971e32158425b8ec49da3134c54cca9900f93b2e06c80eb2a21053e0a78f0501b203ac7658e252382006c560828c9d97053c78280eb1e263b2c1c6959c829f03ac7688377029e3894142816d00ea3c8c7848ecb03ea090ca4094451e425dc434b8f19047e17342b0881b11721242768c0d901d60a3400d824323823b2c712414f9da20a240a780351e220a94785804f04e619b44dc91ab15213b4606c80eb168e0a3a767c34d1e213b2e1538f0a84133c7c06c80eb1d8e38941278f09238205bc00d8f051e260824786838d0519082678f8ec71c4a093c784816f1e0a07ec783808703aa03648e0804f1e1601440ef831d04721b2414d8ecb22ee08245a9968916a93b2e7638e2501b2470400e80ed0d2e1a7c2508f189d8f3c7ca2c817903ee3c22761c44d0b790a167618f0903ee51641428f129d8705e47898f1f050b214407582851e1a3b0c7828af5871a2bd2428c5630ab2157c78c8f1d1e36126626791c6850b1a74150831f03be0a1478281f71e1203f404e84a3096e12fc2628f191e2e126478e4285863e077c0b68f0903ea07e47838f15010e0dec1428d3910a203fc44a92b71e213b0e0b68f091d863c4a762c5cd09213b0e06c80eb0e9e46d47884ebd801a3c3c249869729213a7e179834c9c4f0ddc1464abd82020f92314d1c11c491176003845d1e2a18a455e8f0e9153092c4c88ac100691176189832108b918a6187831b08bb3c44791811b0ad64b8201ac113064a0a3c8e087931e0a093c7848859003a00d402780510d923c4c1c48f151d7a3c5c78e84b9049e3c2408280630226020474f84d31e32155421c8e27116222d493388a911e2393422e8f0f0a36288ca8685171e4217e431d85cd0c513a7e78e8e9f09b93af61278f0913aa3ac60b78f1e95eb0a340168160935f045c97c44858aa610ec27c424f935e093c78c8b1315ea3c7c2428f1d23563c4c97b91c30d92006c00c92fd1e0a1714758828f2cc20c9475bcebb1e453ac6b448c0e935f3c4c5898eb102224bdc78582a51e2247ec5bb838f0f8d093e5898111049e3c4c97b80811e16134c1528f1123f610941c789af0769093e1278eb6949b134452691ac849f2c4c2b8824f2ee13ade7918eb71d7a3b062b48ebf8e9a3c7275ecb13000e04449708ebb8e9e3c4275bcb131d6203ac076824f051e1ad43e34eb586f6491442a88b90b8a123a589cf0d02222c4c791874f1e22479404091c11e16014414d8af51e3e1d342538eb389a23c72589cf0d02222c4c7888eb31e3202042688a909d67)))) (q (q (ReplayFast.packedGroup 6 0x34c459881322ee20ac93388c50d461a9c8de819104fa13f427b83bb0b8e1b9c97344fb8aa204c478380c509f51ac60f68f208c83083c03e8f0f0aa203740638f1501963c340988f07018a009c2b4931d1e323c8c27dcf210d4a07b4529420f818e3c540658f0d026204d40a7862b1e3a159c309820f1e0e053c78e85671e363c842fe85691e461aec786814f1e3a15a478c86a51831083e14f8f11270a3c4a03ec0c71e2a01f4789838b151101f62a880dd018e3c540658f0d00ca04c47838087018a006406988111166204c415924924ce23141078f2309f615b42b38f191e3a1a9403e8011096a0a7c788895306a101f62a880dd091a24b403e44fb82623c1c04380c50aa2032c786806501a620ac40988c5041e031c78a811f005a3c6c1ea82d7076e46f4790407d9c4a128c03e43d59e36154404380c500ca204c46286e5165a0f542fe8f2087ab1544017801909fa13ec21e843b0a363c6478b8483099a132c4698e24841f154408f802d0ae215bc78c8f211e3617f48de843d07a9031e0658f0d00ca04c478380870266031408f802d07ae07ac063862b0d6220ac32085510ae215bc4098f191e423c6c46285fd237a10f41dc820f09f91906358882b018e18ac0988f0703d60f5c0658f0d010e04d409980c5004e00b441486970d523c6442488f11e1e190437287011e423c6c2b085fd156523c60f580c5023e00bc11e83b914a645bc0ca855b109a17e478d926f0a321b9415f484980160a7c1508f111cba3892414c0c70c5604c47838087018a07ac0658f0d00ca00bc09981351052204c46286b110560f5c08f802d1e42212478d85fd237a0ee478786410dca230627e843d0fb92126783936500ca1b9438088491e1d20a679085610fbb273478c46b1805e04cc09a80c702623c1c0f58087018a032c78680650c56034c0138021001615440788f210aae158478c86a91cfa53f2315c021004e002c079814f01e215ac78e40c782623c1c0f583d701963c3409980c5023e0084013802d00163c8c35880f3029e03c478e85690ace3c647908f1b0d4a17f406389171182226c4a3820f8dca190478740c7829e3c7479085671e3617f4063882b11e2064431581b10c62083c8ea8f088d633c8c35881311e0e021c06281eb01963c3403286b5102223cc9248f210d3a0f5c0658f0d026604c4062802d0016226c37286411e1e4ddca7046b58ac6157c74246b18f1e0f5c3e34559805e0084013800b0aa215642b185131e3a3c64af4934e8c830f3c16b40cb9582032a31bc6ad0d6a1de21eac4fd076e39921cdc00b02c50c5e78e9453022a03267458f08818b0c5c79180c90e7e0314186802d051d0c5e062830d005a0a341908f15156e0312065c02d05190326062830d005a0a3406280c91e460c841ea40c9818a0c3408f802d019215ac2b8856f1e3a3c647908f1b01960a541bb80d1062e3c142e6823f23a209f218bc02d018a0c340658295026204d41cd83971e2a5e9432040d18962281471240cb8e8e0326062830d0042009c016800b01e2032416b8f0f06323c5414786b11cdd0326013830d004203140178019005a3734064828f0d565dea064c02f076e0314186811f005a04d42d781391e0a14647838f1b01921a5c3598f19127e3c82064c29508065424b3640c5861a00bc00c8021004e002c786831f063a0c4418b8f231e2a3c447878a231e3a03248cb8e5d1e12389431b8dcd07921f74a8b8f0b0e9600ec14c8f210f7a18ec065869701a203143bc86a91e3212c49d793b51e36146ca6b47dd9e423c3418b8f0f063e3c8c3808f1b0dca0c7478a863707923c1c1db83111e22002c013830d019239747128021232e3c245118f1d01a2047c2fe91bd105e231427e84fb087a517478c93b91cf118de78683111e22002c013830d01923974712831d1e2a00848cb8f0901e20c5c787831f1e4600b416b91f5068e10341b28945019704d412640c99e1a0c7c791856f1e3615c478c843d1e4200845118f1d062e3c3c1888f11063a3c5406880cd01960324186811f005a1d0c16882d705e60edc1e48f0b1e0e08e42fe91bd105220bc3ee88f5007618ac712863b0c6d288e18f8f23001615ac72249458f7a1bfc3bc48d3801639fca2c48bd83e207b459748ab82be3c1240ac31f0b9a1a9474e464186323c3a2e1cf1503de3c140f58ade8987002c0af40e9853a03a224cc57100160ca40038e5c891f0cd408992ae870f0ca49404285a5fa3c4a141c31b2ead082608a8080806b002c18683151cba3c42005c0351c4a002c251848f1e3203b406c8a98806b002c1c38f1d091e3c6407684c309763b9478f400b870e3c7471a83871e3a053c14182851e12126471282091e2a07fc782800b070e3c740a7848f1e3200d478681df01b205bc78f84d3101e25fc785925f1e21082624c8e25091e3c6407680d91da20822005c3871e3a053c2478f19006a3c34076808b010e032478d8f07089607ec0fe8f051e2a3c8400585c323a6134c78f4499850a3c2424c80871e0e07ec1264499870e3c740a78283006a3c340ef82a109322022142c3871e3a053c14180351e1a077c58981f503f238947838f15010e0c74404829d1e260a1478890811e45053e0808105029d18de1278f0885071a5c2478f19070e3c7440a8e25049e3c244a284cd09a63c5c78f86410c6e) (q (ReplayFast.packedGroup 6 0x4f044618492802301cc0088f2300ca3c14010802700160ca431580c900223c8c0328f0503d2021c0078f1900c603142a8856f0ad6204c78d8f211e3a22e4068407380223c8c0328f0503d2021c0078f1900c60314788823702b2204c45c80730ade15ac78d8f211e3a034621e85cd01a2122a039cf11046e019478281e9018a021c0318159102623d40398f0d01a60dec78a8f21001e3c640328f050b9a004479181e9005e1eec31785f90bfa3c6c28c813b8dea1eda069c00f1e322c6478882370275004675d8011001e3c640398f0d00ca3c1419183271e1e3c5411e837b102a3c82008c00f1e3201cc78686a500ca3c1408f8021004e002c069801101e6053c11b80c701e23c74788837b0ace3c547898f211e36106c99c893e80233aec0328f0500e63c340088f1306f63c540078f190ac607a4062808700c6204c45c881111e64aa441380d30d4a047c017800b083610341db873d032a1b942fc95331c4a0d449be80dd1e3a14649688f1a8023003c78c856300ca3c140f480c5010e018c40988b9102249240398f0d0d4a34e4143829f002208e4788848d1e16128c03a91b91c49034e0078f190ac601cc78686a500ca3c140f48087018a047c1bb80d3018f003c78c80651e0a047c0108027001603cc0a780f11e3a159c79093551e3501ce01680c700e608dc8a38f1080e7031c0ac802d00e604ea0acc00f16323c6209dc00f1e320194782808703d2047c06280d3acb64962063c183001e3c640328f050042009c005813b0666031c2a88555062e03c2063c065001e060c09d83330c563c140f480871e32018c062811f01a6473c063823f1e4104eebc089550d6e1dcc09d40cb8ad23c7204ec137027218da007c0651e0a003c03ec1f11e41003e13f8f0d001e3894150802f004e0194782807d06f63c54062809d0d2e032c0078e2507360ddc0058f1302b23c4420d892f1e3a053c5298f0f285e3c1c0439177101208e42518f0b1526474a0acc00f1c4a032c04e8697018a00bc11b829d02b215c48e984a3000220221cdc327065a3c447878237053a294a13fc09d00fa0ddc01686b325223ada007c07d06ee0194782802d07363c541bd8f0d04fe0a34268800f1e390e6e13f809d0042009c00584971cd603c419a83271d6d09fe01780191655032e065827f1e29032e0658e2500fa0ddc0328f05005e00b41bd8f0d051a003c72f427f819638942a8802f0042009c0058e6b01e20cd479191a71ced032e2a8807d06ee01947828021004e00b4005945902da21447848f231ec63c341bd8f15066a38fc078409d805e128403e837700ca3c14017802d01de15442b48571052a3c8478e8f231e1a07c40a7849d1e0a128c065809d1c4901f603e85691e3a03a62b88ac480fb00bc03e91d280070a74074800304fd01f60328f0501963894a2c84cf1e3a38d403e8af0857f0a840008d388197093c2698eb11e1101f60328f0500c6031401780cb064a0c9c1918f0d1e2a3c3c0f7808900fa22cc0a78f1d23a6133c26894591c4904c640c94e0819701947828021004e002c064c0f11cba045c06440c7805a389a03ed27b266e5382039c3770521019601780731e460eec3ee807d00e63c8c1998f0d00ca0cbc787801901b60ca478880c7248a0ddc1cd40c7853a18a2032c07d00e63c8c1998f0d00ca04c478383351e2a0cbc78783b9047a0ca47888237018e03bc04380c5023e00bc426927b24de209c45982bf032a156c37280ca877701f40398f2306663c341978f0f047a0ca47888237066a3c5407781311e0e04d409980c50d2e1aa478c829f11e220b4140407380fa1d3c7888323064a3c3c78683bb109a01cc34b916f15020a8471240738776213403e874f1e220c94786806502623c1c1918f0f047a031c04380c50d6a4aa41ea8f19096a2a040398e2487ab01f4077802f09410eee0988f0700fa1d3c78883271e2a0c8c78783b9064a3c3411e80c701de031408f802f24de209c15f81950dca1ba4065c5f90a323c6a063c1310d623c1a03ec0270042002c03e80f1018e3c24a2983d51e4626bc32b40c789f63c6c1ea8f230196031c35a855903c319d470140c782623c1c0f080c709f63c6c1ea8f230776009c010800b00fa03c407980cb1e1a019404380c5023e00bc01680d3102220ac4798a530e7a3c3c3728af4818f031c78c84fb095b3c6c34b890c818f0f5479183bb004e0084005807d01e203cc0638f1501963c340988f07018a1a942b184ac89f70f5479183bb004e0084005807d01e203cc0638f1501963c340988f07018a157c27e8f190d4a12b62568f0903c213ea256c0f3049e514c2568a5b1c4913f61ea8f230016031c53d8f1489f7021c69c837726410f561dd80270042002c03e80f101e6031c78a80cb1e1a01940988f07010e04d409980c5023e00bc01687bd0ef23c840f6820f1e3615742fe80d3102620ac46291bd076e0f5416b8f0f14a61a5c3a543d58dca19d446043bb804e01f406588491e19083e37e936480fb031c78a80cb1e1a04c4099820f00fa0eec14f8f111e260f4c9b743bb81963c34107807d1e1e031c78a81311e0e04d41dd8f190ada15c479086131e363c8c0f685fd0dd20f5460d43bb8c823c740658f0d041e01f4787823d0aa201940988f07010e031408f8df709f63c8c2b78f211e3607b42fe80d1087a) (ReplayFast.packedGroup 6 0xa841538f0d1e163c4c490838f24a61f1a007c1311e46001c01a8e250016003c786831f02ba4b8c0788f0f00ca0c9c044916f1e2a49ec03980631e0a51640f7837b10a20afa039c0351c4a131c78f8851272a3c82007c23d02623c8c00380351c4a002400592e10aa207a478c895501a63c742b3845d1e363c8400789211e1608fc0b28010801f00d4712843d001e22d444a808b096e0c941bb80d10fbe03f40088f09072e01cc94d40d3806a389425b80070012053c11f8f0b1242090c3c98e2d1e2e034c01e88b90ff62b820f4c325000e002c0f4423d800e00d4712800b047a3c340648325291e3c2c127823f1e3224bc0638f1c849f00d4712800901fa00441428f08849b48dc147423f806a389425b803b0aa2002400580770fea22bc79084911d8a38ac741423d82623c8c01a8e2500160c7c0ae92e31e1e01948b7924f0fea08f478c856303c508f601a8e251d5a00d47128077007a018c78b94590886132c24d415d863e001c01a8e25001603bc2a8815d03c63c640f4c92f1d7d078e25b87d682bb00d40324131800e00d4712800b001a0ca478e80f1029e15442b8856f1e323c6c79092d1011622dc93392490e8e03a49d7803b1e16523c786939522de3c54787874328ca0f241e2951681d300d471282a1054e3c34a478f0a806b057434b8e6b006a03a478840359cd6057434b81311e3200d4791800700d2002400587571e3a15ac8d580f11e2e0ccc197833509523c347878f1513aa0a7c0f1415d9cd604c478c815d1e1a1a7c01a8f23000e01a4004800b01d23c443ab829f1e3a15ac8d580f11e2e0cbc19a84a91e1e3c544ea81e39e3e3ad445540e982623c6401a8f23000e093c7848069001600340748f1d1e36053c2aa84af087a3c84246863b24ce23542c0945d032b01448e0415d82623c6401a8f23000e01a400583332cc239ac078856b1e3a05743ab8ece826300d479184991e2204c408a8a90826300d479184991e2215c4003824f1e1201a400580f1061a0ccc19783351e1a3c3c78a829f047a04c434b828124f621b4ab88f0b0eae3acc4074131806a3c8c24c8f1102622a4201ac0350d2e1a6c78c8ebf026304545264035806a1d3478e91ab13aa3c7c0988f0d032a3c2c14d84a6832b1d3478e80351e32158c8d58f17095210e424688b7249204c478681150e9e3c440b78f0f150245ba0b7c3231d3d04c60b783c1006a3c642b1874d1e3a46ac78b84a90872123445c811500ce093c78494911e1e0c6c0ca8859102608dc7888325291e0a3c09895bf06990656a488f0f2b16560c78883031e160a9416d8bbe82df00d478c85630e9a3c748d58f17095210e4246926700ce1ccc003824f1e1201a4004800b0d7605bc0278243006619dc35b916d0f263c1449089912482078c7888f0f1e2a08dc726416f8e6600d435d874d1e3a46acb44813111523aea098c74d1e3a46ac3648f0b006a3c642b18f17095210e424688b124de0454003800b1e1e2f9c11d92e1064a159c78d834d05b20a0a01acec1000e01a4004803502623c4414f82a51e1a3c2c02782430066110c22789b8826300d4003800b02264b845408f0c806b001c00580351e1a1d3c788811325c100d675d8f21049e3c240f38565000e00d4034800b02264b8c787916f14a621540a788991e3a226c3748e311e3503a62b783291cb9034e2aa84a5265103460f881f3108d031e07480c7001652ea064c00b25c2031eac581171e123c4c1c6824c80070c44004800b0ff249ec001945906ee0592062c66f0d2501ce1f48f1480cb389400880638012130a008c0fd1e1208dc788814f1e3a002c789842524ea5162007c4b72865003608d83868013003c78c8b191e4200b40048f0d00c60cc471380091e1a018c19880651e0a07c40078f190b9a00447838139026e031408f802d047e206c45c807324b20224045800d1e1e3c6c24983c90d2e515c14a870307321de2039c02d018d018e0048f0d005a01cc03182371e220c94063c0c70d2e0a3a031cf150192003c78c811f00ca3c14039823f103622e440b80091e1a07c42e680111e0e04dc03180c5005a4964726800d1e1e124c1958697052a1e441d040c9801e3c6408f80651e0a01cc11f881b1172205c0048f0d03e2173403180c5019249647268ebc819300447838139046e3c44192883d0d2e031a039c0091e1a0ddc0168ea1051900260328f0500120dec0698f14801301cc788800f1e32032479186a501a2019478281f10b9a031408f80c700124962069c0731e2203241bb8f130836590c1d940d1801e3c640328f05023e0c8c1938f0f1e2a0dec098823e819301cc78880651e0a07c40078f190b9a004478380c5023e002c194862b01924964068837706f63c2478a8421022e10340ce822a81930044783802f005a02240458f0f01923c6a068c0731e220ca431580651e0a07c40078f190b9a031408f925902da281c1bd8e25091e3c52039c0651e0a07c40078f1900c6031400c823701a238941278f0900e63c8c069881302de22e478f84d700fd034e016808901163c3c78d80d302b31c0457f4073846e019478281f1001e3c642e680c50d4a0a7c03940d380223c1c0078f1900ca3c1408f83b707923c541bd823f112e0f8a068c23700ca3c140f8800f1e321734062829d0d3e01ca064c56f0e020b5c0d3851880e7))) (q (ReplayFast.packedGroup 6 0x2aac115865893b3345430e8b6e93930f6451a49afa0963fcc0b68e7a92a702cc0a6494d942e16f24a5c31d0632438a4a3cb71042e2e0a49fd4d70c1524be0c1860c925b187490b49218e7e55e248bc40d0f8d1ad608c86b490274c8c40949098a0a3eda175c71705d52266016889885931a0416448f58bde47f2479c61d279518ae267862a91e31f4c7c048d383ee49d2462c037167117462b385d091871f2c26b438d83a60e32460c72526e122f60428a24916f043c7a648b58c3a5b2a455c71d294922a638f890891371e2c35c48998032473244bc7212b4d22561fd97229107186c4fa486d86c65a9242cc7d329b521562218ec28c5715a4315485182163bf2424c0592441211e0a6805b2831211632e87b50a8d14ee02b84450a76120a260c567098120be197870127b520b63b795769057548c8a4482982960524a27481d8e56162440dc4710a8d0cc619882929033083410b8b788c03190c4418600902f08444e445ed8c3617b240ac3d90f49204e8c784f490135af43a5480389d24fd23f2c183138d1f7e43282f08fbb060c30847d78be648aa12ac28904a91e961af94c28e7b17c40af8129026a16ea373c13d2e5d1b26a0c89f327e91ad62b580108d67179466b46b18b4e59dc99a46a78e3a57e2352c72b0a0a11ac2a6467f8ede1f1a32bc7432bb9190604f861f23220bc2317c791271d18ae32792c2895b12b45248f288c27045c11943a387462eca1c3c157070d0e8e30997390db231741d187d10f161e7c2db96888c530d641b946138c261e343e491ed04921e7c5d99347069606141c285b30ef1184e3ba877317661b6462e943707471b3c62f424d87420e8c198824c8b8f423c80c816d1d5d170e19882948ac717c43d2455b828a564a062c7250189116e021845b13b2028a2acc0c90ee6224a18dc067063513f603186b88957177425544fb8bca2a3227bc2870cfe47fca7244d78f1e1d1c3df44c388e237ba25ac9eb207912b604a8a4920160b8c80f44a781f600dc84992d089374e1c8e9449981b64daa249c78f0f85124699687c2891f159c288445d8aba51421f4c0ed28fd0f8e0ec805303ad0f5602c805503b5053e159814e878b0b1c7d3941d2c350eee394942487371a349b88671240d0e66580922e872f04ac0d5438f80a658ba1c6c10b00a602e21c3c14502f62074866437b8e461c7c63c432b8e160c242b794f4863f0c7c36186cd17ed0c7e5fc86d7184d002eaac800a85ab00c416782d5065e476a18dca1f0ac61f9218bc04f00fd0c5654f869086231ca4163830885b711f42de42bf8416051417442a1828a485a143c02f003a0532142cc830afa31aa141c621290909fe2c4854e84fb40d47ef81691db9093e38d87191b2d08fe0fa8e4282d73f840b58f8b02ee398a0b5c17102d6392211ec7d3165108de3c681e99ed20e820f1c84114a106461ab979082bb4c541b7414f8e223272098c72d0d2503a63b7923881a7472cb6940d18b7613542de40cf8e520b1c38540cb806619f416680c98a124dd2063c0d723420464335854a80fb1c9c39784f480ef151c2a68073821e02da032c72f2c3d018e3ba876d073d00d62ab81f31175004619a946e800b155c07d85210bfa0644417882b118a200c27b80050145002ea758d7e8013043417a94668007140c39391368003018c7828001006a38940018f11022e2d1a001c0631e0a000401a8e250eae514c5a340018002018c03e8f048003019478e807700e63c6400480111e1a0c4401a8e25053a08dc0018f17007a12ec1f28001011612b2001c0c71e1e024403b80731e3201bc00480111e1a0c4401a8e25053a08dc030800b0886000c459808b1e3615b4078832f1e46032434b80010946471a064c0111e1a1a741e0400380e63c6400191d300ca3c740398f19001215c457e40c780ca3c7403b80731e3200240088f0d062200d4712829d046e01840448a5311661a5c3fc80c71e2e110c00194fd15f9000e01a8e2500120044786829d00ca3c743fc80c71e2e01cc78c84a30996000a063c03d09762b82032c07700e63c64037800900223c3418880351c4a0a7411b8061001615a4032800701e20cbc7878089018e22cc52987f90d2e4ea48d78f16818f01940398f1900de15a4005800701e20cd42e14077806a3894031945900c63c142a880731e3200d47128f210aae3c74267816d16ed01ce03b80cf00e501de01a8e25001208dc0088f0d06220a7434f81e280e700240088f0d062200d4712829d046e01cc34b8b1903c501ce00480111e1a00d4712869f0782252c790401180220ccc032cf230e9e0022008c06d0016004478e925d1e3601cc0328f1880e7004478e806d001615a4039406580ca3c82039c00701e101960088f1d00da002401a8e250016001c078856b1e461a6c18a88bd12990046004833715e100260048f10801f12c45704009806a3894004800b000e003c34b80e900223c34064948f049e3c2c01d80651e321a6c25b8f2300ee15bc3fa8f1b1e4222bc13e8f130b9a38a47414065864a00d471280c701950046007800700161a7434f8f231e320ca4992400f806a3894007806d1e1a0a844e28f13001e004407392ae802300d4712806d1e1a0a840378f1900d60044004800b1e2a2c5418e945903c615544228f131e3a3c242129274801f00d47128131001e) (q (ReplayFast.packedGroup 6 0xb7c67943498f521eac67887630eb61e5415c8cf30bd6535409e85f724490b7e3d487ab19e2169c3d38cf90f5e1eb49fa8b1709d233b471a852a857300543d582b919f61ea467887cb0f4e33e451c87af0ec61d6c3d685a727ea33bc58b84e90a1a17948c48ced27d2535449988a5027a289446485bd08ae14ac2b994cf0cb61d1410093f10f890ae600a87ab14721e24b2185f10d690a663f7864a82ab0b0c05a8155088e11449cf4155802a5dac01983c92edd048600a89cb14fe0b0c356406f8f1e124c3df83d70e660ef43b386ee80d719d439f87070f6a5132034d76d03b901063d4919e804b010416f823b0142201415c4023822e51c2010ceab02bd005600a9547004a17c400ac12100d601a401080150532008c504816b03c605540a640238532008c4e783b1141201bc03484e308ea26fc36289c506922c5240dc47501890d261fc8120853b1c7c509429980465a1a0c7c7d324d9008e01186e115490556113802481cf1c54525402380460092072c3b10859035e1d88d3e81731ca4383406d8e56206a011c155024246c409080b9031e1cb4011841b162a23aa011c1210fa6008c03680690309008e00a80231cb502e61a480b912ca0484113806b00d20ec42f781e2817321041d88155108204844af8015004206c40a6806b00d2051405c829d1f063904212816d1f5502e600a81210362035c072930901710396090802103620394036806913421ca407381a928520bdc0c240e7802a048401081b1029a0004073806d00d2008cb1b82d705320c0a4d0d1b102410a6621289e30532295a4afc015004206c40a680230f4609ca420c1b100d601a40108015029a17bc0b5415580da01a407380d7069a05540c2429d80da01a47e18e41053a3f1a41fc729263d0d26326818f8bde048400a806b00d205ac01081e3044e0532090c023002a063c090806d00d2035c073834904da06120c7c06d00d2048407380d706a2063c4d0806b067e257c1da8841136629dc41f484181ca035c420823292bf0484036806901ce035c1a8951b030917d62fc8510824304844d3802512be28dc2fa89ce946f551c4af89ce945f1ca43db495f92be063a509c7a92f45280605a872f0615210639695e68b831f2cb8d44fb81fa03fc953418f8b8213ec4d080e501ae01ac0348a0903c605ac420822b027a074c0e681b1031e039406b82330f96268427d806f00d24334439889d09c6105423a83d7092625a20c7c06b00d205ac09e884114020edca958e3f1426179481b8f7720f64a9cab7818f260528060368021145e4a241b88a0106aa18ba517c06d00d621ec439893b113a462420a8a1307ae0e722e0c4fb0b8228262f780248b83268453e84fb01ca035c036806b00d2078c0b58841046608ac0e68aed263e1c3c2e08a2f073a20b4a9583d72452183452f8ac9160e1eac98245c180d601bc0ab9031206e170481c44fb89f629f455293b1027a0484035806903c61764546877f0546535451b83572a56282227dca7d154a04844d082011872282427d918312762294b0b841904ae0cdc5424c3980d601b41ce83d702424a545464a8580da01a4b824a7da37629de2f88024934329dc53e86cf134129deafa8a77150a30e40124a778d9629f43c7806f00da1b54a8f8a769c9b0b341e94e4980b65c2a722c729058e2cec1e887750f6e1eec9f64e438b4e461a71fc77f0f02284a4aac7750ee21ddc35e972912a90966382870b065e096271ac57f0afa33b2718c279070138b6395847b202d38ae23894549c53090c1484e278ce248f42368692848719cc121868e9c4b5964aff8dea9c07023cacf4df79bee1b54a854df7aa02542c36c8bfc9aff577420646ab8d560c5a64ec08501163d0a4f5c3cd035d26e6044808501163d92448c5ef0b7d209e8c085bc8b8b1714894419383d64bec1dc8891104e064a4adc7cb2f351ab62d785ad006512d64f584b51bee3cca355c04f2382036ca408c9d04861ab435589b88d5b1ab44ad804f2382036ca4082431afd37de29390449aff553413946ad809e470406d9481193a090c35689b88b8b448c2e290269a731d3c8934cd797860cf45f64c9d809e090c23a827298a31c6c2be8c508d6b1f2cab186590d6a195262fc7b50e1e100cb6a96650f81309e067856f27d92f9e02a8272977f036406d92630f892e7e394867d058a1c1a5bdc2c7261d262e0fe83c713152de606c80ed0b312dde1f983cc968f01a40268e889673357430f8b848df31dcc37c86108dd71bac0004b2f88c65cd2187c089061e22ca595c11b0b312ca6abf85df1af92c663e6952e906b20d40e54b13858e0862580d4610c3a2c0257ed57f1ad617a46de4af5816a1cbc9034af195e236943918c8895e31c8438f8c6a95bf5d3c64487171bd52b165498ba6958315bca794ab78e362502559c7912ac524863b985a70b52248428c4a998b560532549c6d916ad2a4671d877325192a260c1805e942b1e0c50a4a8196f6085c5d04a7b90e6294a4bbc14512ed285638c8a1492ef5e544bb41818bd20602526d75f26f918b639f9136802f005c316465f8cbe293252dc14516e1294e44e9119243d04c6336813080bf017c20a48f3860602544794a518cde1de2526c457026129262bf8e36944b05145b64a2388ae095c0984a1f8ade1442503c1f90921281612b957493eb) (ReplayFast.packedGroup 6 0x3cdc94186150c3621dc6918d1f10ca24442d38ae304b234ac33182b305d61d3c37742059c7e39ac38c8e5b1a4a29945348ce71bee1f2402882d9231e1edc3948d1f1a56348430d857d0bbe23fc8b392c5123e081410a862318a21b64b21886b0e660ad4a564e6b9c7e396c37e82171bee1f2471f8e5b1cd61bf43c487191cee185473c85a70d0a5d0a73cc6d917e51a1638c86849cef0144737c8ff14a5096644985090e4e067c35782589cd737dc0608df71c7e396c3e4918f1ccb1b645fa8bef0e32014410b85fe9013590ca1e880927e9397e50684828d0b099454e8685113d396e71a8df69c8317c4aad4e3f9bee1f24a688d271c6a35dc10b8cf500a235942ef85ff1aba463c62e8a9d113a21ccb628bf69c6b1e248f7495b8812256a711c7890d6a590a70ec3d9042e48743d24e15a84e59145004e0b8e7e4662702d301060925467b489509af335e42ee8d669c071af4b738e019fca126a6ffcd9d043e4bb40784df384160e1a413c3d72349005600a88269b9b005470146ad802a1ab235ac0150d69212600a8848905300544144315802a0c526cec015299d35ce00a944e8cd70054335400d802a0032008c015002135c600a8fac99f30054b634a9f802a2a7a557c015155d33de00a9488868b00541a24c39802a5e325c3c0152f252ca600a97988577005415d4b15802a5daa28fc0150a3d2c1e00a8e9895fb00549ac4aed802a594227fc01509fd2b2600a931295630054a6c4905802a2412552c0152bd12a8600a8dcc951b00546ce4a85802a5b0a52ac01514a929f600a947888f3005423c4a7b802a445253bc01528bd297e00a919694af00549de421f802a087a078c01501e1161e00a8586806700540194a51802a4602525c015230928e6397931e946f0844aaa4a25867e3142504c20b0831196647f891f0cb1278e35793ec939f463c99182c89397183496d860e938b2394a1d49bf8416051480e49b3835a183a32cc65918a1269e39791d69343005405a942716625b0415d81da92cb104c156833715a5257e27494c4906b00543c788c3155d208e3979424865b0b5c57f832d0f81206605a96c103b613a4b6e48058cea5e1a37ec6d917e91bee1eb84888da71cbc05a83088cb30cfc5fb44fb8daa34b21f0c57d22a10f7e1639681019d0e8e00a81a1149e143c6ce4349890253742de40bf817e28b402a80c485bf5d7c9524299962e381c3b9817f8a120324369860e82f708442be829882cb1dcc3b6860b0dfa50ea0a1c6f70f89032e52787b70df6272a028c1650cb201442d383a30b7a032c240834900ae500c3c485a72c8657dc4e393f50dfa262c3bc40518cb20e8c91285f702ca196406582df0b4e0e8c2de80510f961834b128f69075e37fc70281691be5032e32c83a302ca1e9c0658349028636243c4880482870d243d382df1a562a8432c83a3244a17640b287af0ec61d843ad87ad27d21e6441187f1126220d446c87910f1e25e46578d691b0a2e1c0ab94c307c2082c0bd85d50702175c0bf83df0286158413d84fb07c90d263d3865902ca257c40c87c90f120d240a293f3170d257e32c83a3244a17c440c40cb802a19642d383a3244a4e340b280cb0e4a19bc67f8dcd0ef21e2498f85f68197059432c85a7271a0e8c2de80cb088a4fd2065c0150906224c0d380ca925708442f64835900a059240cc7a71c49201600a85a70b7a4e3467f84812df637340198779034e20321d1c659103221043c487c9027a0b7c0b287af0f5a20142db892b12be01640298349018a432c18883a312ca2dc46928d271a3e027c106883492cb1ebc3b187ad06e221cc5298b831aee356c04f820b106b099441a495f8cb224ac0b2962b02990d2616f87a70ec634ac1a48d7a925719649f98164900b19640b293f30cb2169c2dc805b02ca2064420878905be20144958611034e211a495c0150b4e16e49c684450a123734528967e900b08bc3d38d691af620142ef8e1490831e242f887ee903304f432c85a705be05943d787ad1032471c42087cb14fe1834b2b96251ed227d42ec83af1c3a388c70285cd2b5235aa420c65902ca4fcc00a8659271a169c2fb85b900b6059440c84451b9a14ac16f87a7045e38544a388050a1259fc33787790f224a2c705820b259920669fa86588d5f00543574805903235ea3f7c015271a1ad4a1d46c58e7e24aa32cc7a90cb235d43708bf28cb3590c3d487a71ae61cfc6b886cf17e514ae5948afc85bf05943e683f30f8a52543d387a90f6e1bdc6b982b9a8964fd20b2c7ab0572339c3e6816519e614ac100865905be17c467d46578e7e51320b2c7ab0572339c3e687a719f24c8c3d587a719f205943628cfb0cae1eac15c971f19cd1b163d587a719f22ac439f8cf70d9e2f5232bc73f0d9633da0b2c7ab1c6a18c42c887ab0572339c1fc8c9107fa14ac3d48cf1041a2db4a9081651c12055c677452b8f560ae467387cd0f4e33e416f8cfb2bee14ac67993230b2238d432b841d1c3d195e3d585911c6a384a295c0150f560ae46739279192228e43d38cf905be33ec3c48657155e57dc1148cef2642055c70042df8f560b7c36a8cf485bf1eac3d38cf90e4a0ae48eb8ce685730ae416f434994f60dc216fc2df0f5633cc1a48cfb088f1e243e48a5285bf1ea43d58cf10b4e1d8c4398371027a16f422b88c90f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5240fc621103d2536afb81fd138d251e8c381ab072e25323eec4e90fb924b60288c590b4e2cfa489c4571529237e30b8d5a902313c42cf81892be2181a37ec1892e4d13ee46f8606840b0accae241f3842e244a08ec1f309f6187408e8df7040a396c37e43eb841a177c1c341f383e60fac27d80510ab513ee08e8b850db22d220f9c1f31bee047427d881104923ab2408c5f11082488c75044fb9cb607cc6fb811d07d613ec1248051195a08340a287b3107607140c18811192247dc8f34811828a0144a4b44fb84922d7a1f5c1f3042b1c3c8eb41f387d6551c0f98a64840b2e1430e86191aee21046b741f387d6551c08e84fb040a085440881f30c3a1b546be41f38a5607ca10ad4771021081608e84fb0f9608141f5894712be08543e5811d1aba0816102892c92bf0474a3b8b84928f1f2cb2b89f4925b01445c28d8314d23594105877f254e4f5c19e8b39231e3172429c791072113ee7358d270e32339c08e8b7107d6014452d835909f6214c4968d2490a729ac71148119b0635dc2f58cf4842b186410a46b58d6a1efa342d5df0f1e1ad22e7c7cb0b4e4894afd860c8aef186430f8d5887d704742ec8bf707d6349c5b884fb0be23484692820d0c3a1c640288a110bfe188468f96432bee348c399829927ea257c69543eb94b20fac2f8811d0d0a1f240288eb1041615dc74f8619231e35b42e78c5a8aef082c2bb468587d617c408e87c914b22e0c4a385771d3e18548c78b8116b2173e2d386848aef01442e743eb9d6617da0f9c719076e014436a87e7128623fc5538aa31afa480447e889d041638dc9198187042610642bb81f306262044429920f07d53ace3e58eb314b2357430c861f00161b543c78d751ac250ec10585a7162e4fd48c787331b1213a463189352c822a726aec7190f96014447f889d041610541eb8d5c9d670474a3b8a589cef0a1cb134b7d8c2e2df26c0c78f1ae61de252cc11d170a36043e48e77040b08148c78a589cef17c46bb861d1ced36065fb8eb31aee360c08e8b850bb201440058eb51b021b1452c4eb58c3a08449f48e37114a1d5c20c4eb39b0604745c285d900a21f2c6b2877f04164a9c19e8c5d231e081459c93d69d63084430e85cf8e32173a67ac0511b062e146bb8d65042218743bf93c30eaa4a9a5fbc11d1bee17c45fb8cf52e96014438c86d9131e2fd430e85ce99eb2db45b889471692555caae4bf799ea349c5c28bf7057f0cfc15f4ead96be18746564e9d8e7e3a72755c2b3278d3a865af861919553a7e74f861f0c3a356a74fcb830c362df274ed1db23a61afa74cccfb1a5a0f646584d818e321c446c04e898f8a07e49314e838f1e1cfc3e34d5d8926002a506c0dd01da08aa102c71b0e32357208eca0d2a8e081408e8a0d19662aba73fc05706a532ce65981cd1a8d2836102811d07e657dc5064c5f96320fcc699880903b206641a24b238f22317a506c205023a2834557cd3f16465c1a506c2270bed20261f982ff05f62c640e783d0823b37dc08e95468db748942dd85ab00d104761028df70db62abc0ec8a0d20ae04740a587890b6605243ea87cd2bee49e473f8ca3277603742828809006635cc91b8e02993f4e742184aaf941a16cc08e82051bee537c05586db20ae208c0a58789266a590cafb9279155e1d1c1b691ed08360d1a36dca0d1bee081408e88230b6e1f54111821d2736495cb21943d2bee271c36d88ef0ad61522506c11d1bee1e2410287cd0f6e3e3474181dd03ae02c42a2853d002a00b46514347830a0c7a08ecdf72a8e08146fb8a0d1d12415c0a487cd0f6e16cc64f81d9023a10d43c487cd2c8639fc65183470dea1cc208ec2051bee3a2464f81d90be2164450685b320ae4d1cafb8e7f0836047264fca0d0b6637dc2f88e89029604f410287890f9a1edc387805129be0d4c21983fb07f253bc13a818517aa2fbc5fa8359193d3a2e20e95f69d0b3a1474585210a3a3dba745d1430a4e3dca744c2051bee1f34506838d0446052c3db96432bee107421091bb0b663a24398874311dd3a26a1e878907763b2c9a483029d0b3dd48a88525228928366fb8205141a169c2d58e8303ae4eecafb4e83840a37dc73ed5f7083a47b2506c7890f9a1edc2de8a0d03ba015c2418353089239f42194a0d8b7a3e341118a0d03b639fe3c487cd2c862abcb5e87430e8e328c8ff9210941b1e2402b8483141a57da73ec3f91fc9328e65187c291df0fe44778c389cf71d2c3e24dfba776558a034c06903b5328e9fa93ba941b0fe4506465994de503c25ac1af03b108161028df70f92396c40985910cb2349c6928d1f0afa12d46238d29192e34943e488131a3e186c3db870f00a25ae225ac7c9102634a468f8d251a4257943db8ca3259a177c94584b5208d34a620195f6896b16dc69387890f924b34945903f0d861a0c6949015105237ec18086bd238e12d2651cd250bbe4fcc6518d2303062afa732d42b1539196672d82051bee1f2440987b70e1e1964aa385d90f92204c7324ca383b6328c0eb82fb2c3919660288d771aba186c32c4e778f121f2473b4e799f1a03c410f92ed21b538fe310921a94d3360c2f28d6494cb13ec693486bac76433412b8259827a3852053c36108065b5c7b480a6842b1b546ba42059bee1e2471f8e5b1cd634941028c4704ca339c38c8a6b00a2) (q (ReplayFast.packedGroup 6 0x2cfc5ac846d150909e600395810cb204f41eb8cff0b7a120458a412d91321f2c461878f1e3a1b7c13c892d0042047433680071c0604b43bb85ab093637ec35b8333043e237c59f85b503ad237e2ec85b1026f5a2cb0b412d8dbe008408e866d1132230c3c78e03125a5b643bc923706d604b409b970d0b7919661ab87812c2e3c44a4e829b14b509e649686df1e3a22643c79707263e1e3c92588c300421e5408e96d9044e1f4c3368e0304f23b141eb83fd11be176459f92090b9e39e4240865891bf1e047884899939624b436f8021023a5b6433684f50f1e237c2d38eb31fca22641b592372dcd237e64c88df1ad9272e36f869500a23c743c089cb27ad3afe3708f1893971b7c37085e517e124b649686df023a5b643368ebf0aee1e3c46189ca9d7f24b436f8f1d0f021a5402880070f1e4f5c2ec86b4967f19b4b4485bf0b724a8c91e96da925b1b7c08e96d91d3e3c7434a805112861ecc466887b1d7e24b462a8c6118b613c4b1d8b3f12353afe3c086df023a5b6474f869500a24f5c08e96d91d3e01443d9887b2da63afa78ec6df10593c6e62a861718b13c665a4861f17dd19660a486589e23526cada4ec5876208f24e5c9cb1d66262e4c5956284e31e3cb83406f856601ba052c0a504e1395eb4a8edd096e452272ac72b263d37ee6fd819b09212cfe12b84572d1120b601097208d57482476497788d2b1c4438e8c6089fb1c5caa142898f2a37da010c4fd0f22008439288c108ea3c62010c4fd0f2a395c23a80210e5a0b84346877305120fe478d42898ee616f403183b504db1f34b11402189fa395c23a87950d2a008413683f90812102ca408791233a48f41da815f105a2cfa136cf110d2a467423a8ec480431e5427e8e570d2a11d43c8866d233a3c7472a83f90816100c3bb83b500425dcc31782890d564a8c13687a307aa08bc7d94f1d9e220b8234ac4752d121a5434883f90ee63c6e1da80630b79395e3c884fd1cae1cb478cced11dc9395e27e87911e323b94768868b233a3954336923d2dce4a8c2d391f32daa0a24136805500d2395c78d86df0aed3c6e27e87911dca3b4478c868b0cda48f4b7392a30b7e176472b8c691e253b4633680072efe3b443464f199e3213f2760c72d2b7e3b3c34646898d123b0278ccee31dc924fe3b9893f28753c5e4e687be9e2b11aca2a44e389c6547a789c2570ebd04d609a83a09e231e447854f0f80aa01640ee4f0d81d6008234ac7910d2a3c2e3da87c2933719b4a8f84432dcd1b464c786d113352fae3708bea9e131b2c6d343158292052c18a4ecf88da3b3a72ac66d2d121a3472a8b3e9e0f095c77d4f058e56130c7168ebb1e03095cb424efd8e5638b46f781491d89322e388871d1915369e388871b1b4d20762388589103a23048f084dc88f300c423c4efb8d221dcc2dc424da8aa38b4031c76d0eea1dcc126812902be03ac0ff806297d71b2c5f54479805e007491e872d08f13bde06d80ef0b2d3b9636f95489dc719b43c980072d12120423696e91d592cfe0038b3e9da35b9c1448ecf8cda12047564ec788f6164275ec01909023af4762d77f000e1a343b9876d167d11e60038479153e1a32031c673051e018a761c4cd0d56547a4cdc20b13353b062d887789d7f2fc42ee8bf49d7b001c34a868f09022a7a75dc47b283638ea41ec325107908c606e80ed0461379e3c8840b0f85138e35584e29b4336846f34b85803202ea27bc7ab17090e7e27b82ae82b71e4c1cf83a10516056c9784eb7a3d213d47214eb38b4e1de2758c18912f53ab65288cf89d4311dc273804d0b7d100620480f087ff0ffc20080f088e7145c23980b3240d39ae95a84e09be3110cb724d838ee620a42dd41e986c207a41e74be7860a2f9c1834b599be216ea59fc8490b791bf62b4849a89fb1b5427e46418e46190227ec96924f21b7c08e87930dc22d6437e8b3f181e2fa43bf820b0bca17bc3f78c170f52186427e4d7b8f96589227ed2a70eaa4f5a193c793064e0ca427e4b598f2a2d6447546b58f961ad26bbc71b14252d6637e8795000e37dc461895b043e17bc626450b8c165e3cac6850b0a1a589a37ec6fd16b135be1b096d7080635967b483a69abb100cac24d5b85125dda693c7490e8e03c237ed2790df9345e5718b5f829200ca37ecb5f0dc21bf45ed8be90bd6085c60787ab0dc21dfc25592a712660cdc3aa833d10e65dd45de92831a2e300a692c1490029345e12b8a008bff1c6c2ff4b5f8dfa1b845af4cf58bba303a5afc4032dae56140c18c172e4e303a37ecb590dc22d4c37e8cf512d21b8438e8b5f0d8a2ef267ac61d0bd6266237ecb590dfa2cfc30e86e116be2f6c3d58c5da786303a5fbc5eb1d692e163d38d1696fb04f431443f787ee03c237ec7951bee1e5437e8b7d11d51bf65ac8b850e521bf25c2cb8b0c3a18549fc8b9897072b243bc4b7d83c22a6c03546fd8f22001c4b48b3f0c5a1afc33a84950dfa169c284877919f20d5423b94190b7a176409e94d52b521dfc79e46fd8dc22f6c60786fd182d2d7e370871118512d663708c1e967f1b845a94b398e4e1652553c1bd05e115de2bb8b7d17012a8e6bd861b1abd00fe0e2803f039129ae05a81d894d333cc30d8cec94cb1f4c9424819827a2062408c6190566204252dc15717e129661f58bf093eb57341d3495f942e) (ReplayFast.packedGroup 6 0x4dc36a806f01d21e0432c879927ae0d7449c87531ea2321c6ef88fd0c9602d4aa895808cb303a409b86d50b4317ac61f42818f1e1e9c3b187550bb23704ab181571b7508e643e815729860e0411c831d050221343ec86670b421daa157c677092a118c2d68bb4826f1b84365812d087e03a415784752d12095c09b87af08bd04de09682af08ea573c36586e1087e03a409b85d928322e442f5973e826f04b41578475026d0abe09686cb0dc203a461084750bd60aba21fc711185a573c21f454f8f1e153a074c12d0d0a1b84365812d00421e542f783b101d21acc60844dd8f6a0c12157d5812c2e04f412b85bd0ee61a420c8c8c30f96577c3a48d9c81d3058494585ab0b7501be0c8806f025a1e5436882af032204b42f7806f1d42137437086d501d22d9226ec5ef08de508491584e709ba47849698844855f04b401087950d961b8415788eb185a2f4423a87a70e222e42157c6d50dc2064409685ef00de3a8401080e9055e303c3ad85e50cb11d6e5b38c9913311d5627197448da323ac4c689a4855f3d444a98c8681d317bc3d1866d01d20aba32cc781251e0d743d484e31835153e3a486b889c71e3c3f741918dc21b2c037812d00421b440c8854f0cb2369c27146d1832204b423a866d0d22095cae784ed18d21b84368845f825a11d437080210eaa2f3422f8c228eab17ac3af4191804204b436a875b0eaa06445aa4755990e1d4c4d387548eb7008409686d503221b847a88c29183e1e9c62e454f88ea573c39591f1150a153a037c12d00de1d6c2c486850d961b8432c475b80de04b401086cb0dc21b540c880210da21df478286588da311d401095cf2d1220b412b96170bb250645a5419196c22e2a037c191025a01bc2c48c690d0a008436586e10da2138e23a8bd1185a117e3d38b9080df01bc0c8812d0042117c2ec87970d96138c23a8f0528321d6c3d487a71bad1d6e6458b9112862da466a8cb9187a338466688cd1159138e3658c8b0daa04b4010879520aa336c6ee8ba3190a1e9c5fb95931286477409e88cd116a48946d0445f80de064409680210d961b84645845f08ea138c5c88bd089c71ea43d38ce1167e375a22fc6d50d96008482a964f19b501be0c8812d00de573c643802108be176491586d512da5d145fb445f832204b403795cf190e008436a89990eb501be0c8812d004201bc37086d508be2d442ee8b4c88bf1764634878f08be11d4b4492392832095c27187770b7e125c09e859706ea036443d8eb7147a1eca22fcbcf08be1e9c4c4445f8bb231a42b989432b26233409e922510ea117c4c4cb1f1bbd117e4c48d9b08be37224c4c5dd1b1e36bc456c4f1116921d643a8c7e8eb72e94b278b6680df0644634812d115a1b540c88c690f1e00843ad87cd2e0e13dc9478941187633746499277121601ba456c4751e265a2222fc09f09e22622009c013115a117a5a5cc051696185c5a74c058c3e18645ff4b918f664a3c1ab887b0bb23c1c1b74b61980a11bc5b09421245604f4ac08b912a052d8660285d916c256040a28b9c980b334c30e8b6697ef4a3c2ec8bf72b252d965a9861f180520969d28432832304b40c88b6510490646096882503221e540038c0499431864ac94c998bca3302602c8eb0b1e20d2412c19129721b543708825180a269c0c84c058daa2e2c7a8819100423014947896c980b1b543d384f704e241524b6ccd319ba25b46604bf7827a50825f5c56b1afd064609681910da22d9639689a48da304b44b486858bde001c3424191825a0084368872f0322573c2618e2d1d761df47804191825a1b442b980210daa1d540c885d92a0648ac5b28b918c3a18646e44b658da21b5409680210ae61d545aac1910bb248acba29421027a1b8467a87e72a0a334a0c8c46f16aa2d846698b9d197e06425b0c6150c3a2e6459f8b6696ab2d54669964f1bbd2d564cc8b9112da2e923aac6d50eaa1c446ef8d51174a37042ee8816967f5024495c13d2b011b463ca812d00423bdc49595bf09da0a445f58f09075e08bc368937d211e384484d829f0d9630845fb8b5492573d4401086e10daa1d6c2ec8b8b0ae6540c67a8db719a6366c6ef83570f4e485c4a1813d119a48946e4859f09e22d844bd475b8daa3d44010892b0eb62cfa495c6d517163d449eb87990f4e24e46ef8d51174a368c47e892a96c306dc2964b3f8f02334c6508eb516cd1dfe3bf87811981254e237872f2452508491585a90b56254c9034a85921a39aa53dc46f0a9d296e0a6803308ca00524e5c1ff0f85068e017801919ee2a3416081a301e124fe2678454925b19947df48df8f561e9c5ee477d8efa14aa46dc773227e2a7a416c82d0c3a187c65b48998442196a416cb610c362d92412ccf5183d19665aa861f180914ae3bf8781198504b60968ee48847067458a81db07a6075c0548651084653e453d428988f63bf213cc76d127d04b609686df000e09e408e866d0e5a56fc75e8e472efe095c5768825105909e636f82892db23afc0968289004219b4adf80071f462944396977f04f21e3c461877923a6255213cc12d0512008436f866d1c8e5b643ca825704f214acb0b427980a232bc6568ca719521c549e1412d925a1b7c08e88991e3a1e3c46187cb025a09e43bb88df1866236c59f85b51cf109e633680072df61de41b482790bb2))) (q (ReplayFast.packedGroup 6 0x13fc20495629cf33bdc9be4e6b8ad61f12714c2f714c930366068c130bbe3092708cb571812027c5e14da7867e369a701cda51baa13c46f54dfb83c225a26f3d1c92715377e1ea96289bbb1d143a180f086bf0d7c7984dd78db230226e0c6d918610cb6129832c9b771f341fd979a9b4f0cec6294da389d24d6a6d0cbdf0db23462477c5a704f223ba3c2c7851736185c5c647858c3e18646cc44978e3a1c645de4495892a125a32ec5870cb91e0e3c28cc70f06338a3c2c7850f0e37124d2d401134931be3928e288bd717ac2f28c6e981b17ac2f28c0c9b3737845d382111aa5207e108881e9b1f0ff40d44d71918201ba6a8c7cd01d603b41fe8e7a9a4b1c7438d8c6a980301a4600970c99ef1d3c1754cf5975618746f24c69858e31a2670c71127a533765ae861d1905336e38887350cd13356a73854c997f2e9c30e8de0873318641cc45c98bd2172265cd43d0e9532de72b811c995b2ea430f8da89847308c6f54a678ade1efa382c70b0e0a1d14a314a3f94ce28fc000496d9f26550214ac2950b8625b2653c7ab0f4e347213bd19904ee1f0264ecd1507b2336264cc477281108d632c8053062102de11a8fb11d1a05a47fe403ba40e014c03980b70a8e0374af1400f8076003a649c6eb1f890e761ce83ce85ab1abc16a803299172acc3a9898d08124f144d948cf919e151a643c6cb19b532162be8e369803015c600417f82ca2c5c0bf8760895b1e3c256414382860f325e6c727263d2a065e68a8098ff0dec6cb4c6987a626dc1cb4c5d81d60b444db4c499b1235842788d7486bb515c1ae4c3fae5a03c2256c67528922a6c35c4127895a05a40934c3da2c214d43054c3b8e3a1c64644434faebe0d3a616d431138d308e68c82b3191108c611895ca984358442a64c05a71a1ab43064c0180d202ec06c81ae97ef06842d6850f0c210b5616a8ba297a341cc7124b61a2e62d825e6c20d0416353a5e4c71b0e3236925e3c7430f892ed63d487ab1a252e963d487ab1a192e8e2839374892f125c33a9578973b0c0c18587291d952e4603a8bfe9717141c9ad4239811a024c06a80e304712dd696e8b2a96d3027ca924b67859637325b2c57f0af63002031c66d00c515c62b895dc96c335842be8d7c961b2c345e94825987220921cecf6907392d56393854c969b2d34757469da1f605c480c469b8d361a7434f914e8d3743d434d90fe969b43d425890f896971c1c38480930d5d2cfe06d80eb04592c7e8b084ff0e612bde963822c905720ac57b95671db92c3ea349642961b055c6094b079b7a08345ca4aff82ae336257bd141094a3b5a55cc08d01261522553c1190b2d2a16194874a94ef5d340c04a55a3aa572a2e4c57f0b9128f6240814b2811236e1bc847b11b526964d28ad4940f16ac65149a586f211ec3958cff240e015400a8f9d016e0374087851923e1266601781a8931b1e44a1d498b8f624a7c19c825d154d24264848ac8931350e46b98cf88647280436983231d9511165008ad316620194122809100ba11143358b152a4257ba4b6c3330f81255e486854692a7115c29845e795aa11ec7ce826b002917862f385e11b7124be49794609257167cb2a48ef8f1e0f9c3bc48cf921a137a45ac71111fd18063108600915b1c64614487584ae04f456a484d86763122422d4271402008c369482d8e5a4c7a3f8c47b16611f6623a85f68f5f0204a6f93472e811eb62378b308f432b5494687978296052454f47618ede558a3afcb31160e019224cc49914ad065e0b081630266065a246c48d0416580c6a54327a71a06420d1c02703450c9619283268eb70fcc4774121a71a0482107c773041d1d563688a5487cf1dc41f347538f96379a368c6711e291ace0438c9c8cef16a49e446018c2a1802334c7a7294d0cae1958706846f0ea411b43998f560e62063c0ab018d199e3898eee8b9318742e444a780c22c3a229c7cf0f410e6e395839a8437148425341038206086a002c1ed0009083e229820e8cb31ca47d046258f563cda311c7252d1d17566998d708a5734cc67b44f794de058a246cb75042e2e7222fc14516cd016e00e80b300b6481a21fd423138d0f9e3bb898b0c190d7657f86ba863b087c0eb42818b6a1de211cc5990a91084e203840514ed04de5039562825b001c23a977f1d7a349401940e9844e5de409581d880df03a4037812d0dc204dc365843f004211d42f789a528323bec3958bc91796095c5e385e50c2e1d7a037c13701d21b2c010806f0512084c11c8cd519723384295861b06b908e6109813700de0a2409684750d961b8421f80e900425a2412b8bcd178e186c3af4213826e04b423a86cb0dc210fc07480210bb23beca0c825717962f3430a845e826f03a437086d500422f3a074c6d501d21e9c09b90550502377cba284f70f5e1d8c3b087ad0f021b84365812d094617ac8d18dc127d224c40ab88a50fe223642ea85d706fe0e043128623063a0ae446782131aa103a609686d50d961b8409b80e90cb208e423787810b421e6449888d9094619dc30a86b31256055c30a87810b7a50242ce8dd315f62bdc2ea89570bae585cac086230cd2199c2468045027e0f9a359cb3f1b5d08e62d087810f3224c433b861b1b1e368c55d8ab9047119de3c0879912622c345888ddf1b6e08e61ab96172b02011409f82388cb3) (q (ReplayFast.packedGroup 6 0x1c9427a4cef8f925042654c145041a5e5a62bc717056652f49444bf186723f424c3c20b130d2dfe12b957a910b22149ab445388a6359c3678bf0951f0d8475f8d648d1b3bec78a4453823a114c3c9866d20121d1c39f868d151e0d8424d86bd23e65b52547cc5720121cfc6b48cef17e2262e19d8fd08d1b114c3368a8f1d81114e3468c5717e240346b584531a42097465496d310ee219435382ad0f161f443cf833b0cda40243a3873f1ad23f446778b7712aa5b949dc923d0d21114e62b8bf106761e2c38e8ca920120144207845304ba5b4ca8e887710f621cc67788650f66227439f84f513162dfa346cbf10e5a19b4804868d2b7e1b846b5878b2d4e266a806c6e117e140268048bf0a01703bc9dc5009ac861b846b550078ef20b0c7e24fd184ba0bac98a96c4993b32746a74c4f9fa22fa419d8c4e92b7230c3a9895b01e1211e2d392250b9e58ac53f884689630ec45fe8e1109614016135826900652ec65f48217183d267e7c482171762267c12e8c4e9d873b0c82d4c01a44a16ec2df85ab18010b4e27a82d2a00720a42de4e919d2212a425f8e929e3b1f341f98f1c81971f2c0654f9dac9a45d2296c0950a59345e39595b28d4b02d43528b138b4e179c7ce8d16936f0a643378b13058e56bc5d1852b15422cec4db918726c1097e12f8bd2a0031f4c98d4ffd84ae1892700ce0123a531c62f7942091b7236c94645538aa631c48414ffb81b603642064ff984ae3af22a9c5530a3a25227f8c039275d3fae1e394429bbf0c046ef4fe183f257da78bd3871e2d3f7e083860c909b0cfc4264e91a14e12dc7484fdd81de4b527edd4e72c4d3f0e0ee8fc303b5184e30980eb25353ef64c8958b06053dd6a7385109ee353e4ae54c5d98ba06acb484e2f9f7a3a5c0b4900289633dc471784b11ee93f5ea3487be9fa71d5c8ac4e738ede39ca2b0d0f50ac243f27e8c33f067a2ef2339c6731f8a532212ac2c304a93f3e184802306153f3623a87970d1932e665c96429f935244b9e83cc9f8f486431446738e5a19cc13486929f8b1dcc7d18a509f8707d43094fc18cde1ab6ad786ac9c7f1ea471f4135826a1de27dfc7c9231d3eee39291b09f6f1ea43108ee4903f1ea440f4fb58e6622aa7d8c6650cd13e2e2d38f8a9bdf11ec6f74f8bacee5b7a34cc5a70e4a19bc759869906922b22610c46b08fe2b2247bd2030395201630188f710b91bae2378b312d8215cc7c546358e7e2012319cc210b210b8e17186350c664222171d08b0c7e437a000c0010dd60b8c7e84855850e21524a8d26b12a13ebe0a28b5c846f0d841f682372c6d3eb614386769f571ed421a4fa1829639242de4f9faabe466a7cdc50113653e666f1861b1b51115628384549933052c64c4e738ee61ddc7394f978a0e5b027c9cc8115da11f40a585be9f1b0d849f14f8b89d2342a1ffc36108064f8a0d1c3ff034535e63c8840303d12d2e5a5870b0ade0042183c091011a0c1a2f0c5e11af13a363a987911d193bf60578efc9f0b1ddc5ac4a99a4522a64a104f838e4e5a5c7c187dc88c71c9c28384630a8d3e0e39384690a0e151a7c0c873110e1b9a7bfc0b12b6109fe237827e9eef0b143694f6f8b6e07727b3c5070065116e07a845a9ec7162c918450b8ede142a7afd601035d3d760a5973a9eb74b242164f578a8a5a4a7a9cefb10913d468ed9449059a00ca7a7c9bd044e1f4cac68859106a16144124efb806256f2373d2890dce15d23eec7dd16290e8e0d083a302963924a044b859df62e140d74f4d9dea26440f047098e4209948c945038e4e0b1c18880b3015a2e8c0468aa10a5626dc1098ddd0a061c22330c6612ca91f76166852a895b1cfc25645898b125682284c7dd278d0f7e1eb8c3e8533142414c83de9e8f1f2c7a1c7530f2237743df4f3da7c6489c8b54cf98cea33e279cc2791e6f0f9c7594f318bf246ca643c021190d1a662d386989e5750747cb42558cf2095244cc7d31131083e2b7820e974719ec5d1424d88f609320adc36502b53b461708ed09dcb1c6cb804473803a11ca27dc61909f50c6e254831a9dc73b9477146ab8fa61aaa6b7c7911add05560488154977f1f2c5df49999332589a793cebd1bf53c8e2b793f481d303a4790c2ff236123963a587c30ade239278fd6352bb937ee3ca802100de23ac6fd899100d53c7616394949e330cec3204c3f8e7e170232cc9bd0a1630fa11ac2c70cb23b2c11a8019003a502478a87752c322cea78ac0cf184e1442789c095110538a63e987b707da38a4a144f1186760bc2217c3b1085d3c267f294e69e0f1f2c3df93a30cb53c169c685a7131a2acc782860b081215bc10f4f05931a2accbd08409274535961b08d65079d19762f7865c8f2f1dcc3cb85bc9e035d442dc4efd8032052c0344b85970a03a277dc22721b109561b18254862b1a443b983150b7912d63b68e4681d3089c07484b49def29bc0d44a078ede281a211caa115da00cc2db84229ddf0b3428f4ee588ea5a2276bc72523ad1f7e3ef887686570b1c19546ad81920b143568b169d97196402b83108a5f187c29749f593ea0f3a75fd4912de918e631c841b07993af6abd806e9d771aa46d3c0a509c2047266bcda719ad22b638888ac9d6f34042788d129b1b5084a4c8a508bd717ac6c64eb58e7e0862750cfa51bb9100620584009d1b) (ReplayFast.packedGroup 6 0x546297831d02a20f5c3d584170c4a1ecc12b888f2eca0c222acc559027a4a24438887324ee22744b293568ab302d4a1381db04022a22297c31d02a210241eb803f1aaa1d7c1568885185d0c765d4815107ae00fc4df8d5482a3576c3c88529167a1d0c3a281510a5e105c18e87190e361d7c6f48da92ad21bfc16295af179a0194b60846b08e2308401995cb23161de218ec5290e8a1d0c399803f1aaa1ca41ac87ab167a18943d993e72946485c12b88a50306247c09e8e15063a36a46f1857d0d321d6437f83371c8e0c2c6f480950d0614c2297c3590f562ea420b855927ba060c0c48dd90b9e4f4490b88cb027a06dc2d394090c22224c22b84e90a5e36a22e7c529167a1c6438d8de91f8236a22acc7ab1112223c93b92010f662adc94492830e3236a409e82570b9d05463a2803f1aaa1eac156815110222ea45598de3030e084438d805f1b52060c0c485591bb120463af830904ae105c31243098a521ca401f8d550f562cf43698309060a02a419b8f471f3246920a8c2ad0e8a1ccc2948729167a0ee420b81510ebe189434c82571bc60c243e580a91e851d7e2948791007e2cf438c871b1bd236a43378b8b0da62b4cad78ac9200a1de494d918a8d3314a431294a304ae247c36983051b52197619b970282a3105c01f8d550f2214a43d58b3d1752558c6f1865d1bb21a646f487190c4a250c0a8825710720cdc479465d807e25dc6aa44178a521ca498f8de31f324fe420b4529807e3554646865d1bd21c8457c928310ee21cc43287ed113a0cf454e86252a3a104c67183d72bb61ccc3ac800b0a5218fc6d488f51bc5197632e8c8d0e3a3c8232ecc8d007e355419e865d1b523e6430b8dd90b4e18340c18973007e35541eb83d91566338a32ec72b05122ea430e931f1bc518e610086e68b9f2b546f4455b90f61b9a284c72f154a3dfc3af44fba31e36a201fc7cd007e50447e444178c2a37621f7c59f12310ef62e785ef00150dce159835f082e225a086c61d028a483c10688f6807f04345d48c8d24f2338c01f8da9013e30bc112c71d09f500fe01f810d1752378c93c8ce3044a1e9c5218dec844b323438e861d0ab500fe11287d3007e1624aac8d86807f08946f4803f1bda198c3d38af924f2338c1ab8c8d021a2ea46d48cad013e0ef46ec84f11152115c22c8d871b8a1e0c448859f027a485201fcc8d24f2338c086803f0a12376201fc10d191a2ea493c8ce3007e36a404f8cad07de346c0c488fa807f0fbc68d82251bd22be493c8ce306ae04345d483731bb2062431c969f007d18e60a28ba886e7043464692790a12338a01fc61906e621c443c920b1072181c0e4803f09d202545aa43ef8fa60fbc9918da887df04345d48145021a32345d4927919c60d5c1128de915f2027c30f87d3167a0dcc43b887910ca20e444b81c903960ab40c1820107a20fbc1f8865d0015089611291b089f75b4c12e887710ca3c42112c2251bb237142cf927919c60d5c3e98c8d021a2ea4392872b1bda36a4278809f1aa2204468d8639186e08040c184fa8c7334fc61b83f3035610cc01683690c710896646810d24f2338c11285099752169c0bf860d1b5232b40c196ae877b32340868ba91b52027c656927919c61f9447d4225991a37b438b87a70fa6043493c8ce3263632b4806410d844a3234086850910e249dc76082250fa632346f687df077a346a284d0011bd249e4b1e8ce2821b04346e28de924f2338c1ab8225191a58f4438887d29860f5c762410d9b5249e46718357044a089c6468fbb1bda142444488e3077a346c80b813d06e221c443e8dc524f2338c1ab94c307ae04340c181a12025405e0eb93f31b8a060c809d4b71bb1300639187e68a1349e46008ce2844b32341128da924f2338c28490131a36405c6f4963d240235dc6ec83f30745405e76b8508a02732341128da90e463e6493c8ce30f5640363f38c01a4025b4c6174509991a08946d487231f32378c93c8ce31bda13d43d38d1b05664f9c0c19593027a30040eb85d9040217fa112cc8d044a142438e927919c627bc6f48af92c7a189443d8d1b0f66381c3d48dd88a1308946468ded24f2338c38b87a70fce48044f7963d1bd108966f186151bb24fe46f186151bb21ec493c8ce31bda13d468d822513de37a2112cc8d05660d5c2d3866315f20894444890f0a120d7a804c6210c2a250c50888e704024b62790cf210c493f266f486d9185d368e1568da30c0d1a9e12e86a69e4309746174ecb8f4e19a43b39216877b0d641598f3b077a060c1eb810c9d831f4c99147dfa6360b246f4410d94ca089c0eb813d03b2043404a83e3066e1f4c7608c8d01761c7498d8de904ca1f7c1ba4ec194ca089c79081d8900b177c40245338a6646a426085911cb2285ca71941698d7302412e8c6a992710ec292845d2e62028a093c20d0c3a192a000c1270002324a74bc01b26f13a4e74984b7095e3a5a749d0af098a3a4a1f6c4f5073b50a416683611ca23f241f6839d0f222a3a1cec3ed06c20e7275fc14b14a135ae63e8b9b0e3a0514b5a96b69ad35a8458acc2b04ba322223fce5508065b5cb6a8d5d033a11fc58a82cd058613d223fc47f018a581a58ac72b153e4b0458a4d67abb24a22195c72d0cde507416380c50656032476543338cda1e2cb73959d01de0ccc8e995c89a43)))) (q (q (ReplayFast.packedGroup 6 0x1c406c926b0b8d0aa615488c48b9f1d5c87445298a521d5c87c455b9ed2417a294c1151d5e046484780d90b8e05cc9358fca8a2316dc7e544fba0be3da480c424384865a9a23fc7c9102511ae0ed82ad2bd50e1e944887124ee0d643698a01055a0cdc1e182e903060804535433987b2156211acfe1046505ee0178a17281214420a8c66519b50196032942714d604ac047875500ca509c535812b011e1b44802406580ca05440a4817b0cde56bc7d290051eee00ca0bdc46b1f2d05460328fa50bcd032e0378d5719ca0f6468e406580ca1cb432987f080cb269c51494f900ca1b44589851880cb019408c80652d8211c42cc403f82a2346c19c80cb175205ec6ec87a90c3200fc3e5931f231e28bca08870f1b8a36a46f68de9142625042cf8663121624645918ce2807f05ec6ec87a90672032c5d481511a3600fc6aa8b3d1bc608d42ec85391b5211fc01f8d5501962ea46f1817b1bb208d42ec881f1b8908d619c80cb02a2346c59e82351b520e1c23fc7110e3237b44db8de8870f00fc6f180cb175205ec6ec86190f5235540a88d1b1282061c90583d7070e060c3018dc4870f32041e78f85151908d601f8d5501962ea46f1821102f6376430c871b0afa38fc6e2417b807e35540658ba9070e36a4656871b02f6176427d417b870e36a419c81511a36032c5d4803f1aaa14a40bd9677046a37b43d3847f0a731c6c6424529870e36a438d80cb195a00fc6aa8ba909f74894423813d1bc60ef6b5a87e528c105ee0658387195a36a419c8ba9007e35541de83d702f611fe6f187cb0bde504400543bd8672054468d83871b521c6c0658ba9007e355459e85d5006200bc52d8d870af60ef46f18591042238dc1178e12877b1f2c1f383cd0a724fd21c3c03f1aaa0ce40a88d1b0b4e032c5d4872f05324c7c6f68de30f4e1c4430e81870f660f5c41d83870bb224bc524813d1b0e58ac16d95f2870f169c6408b590ba90ce60658ba902a2346c01f8d55067232b430e8de31b8a1f2c6bd858919c6361c10585e3070d0e8e17396cc867330bc64680cb175200fc6aa83391412323444e88732dd61d8c4f4425983423912065c8eb0196378c23f8da90afa14a427d81511a360e8c27a83bd055a37b438882590f4e250c46684f12e66197c9fd447f8a5213ec0a88d1b01960e8c27a8ded0e221e9c01f8d55167a23fc3d9847f113a21ec4358ce28a53054468d80cb074613d47958f9889f700fc6aa81511a36032c1d184f5185e0cfc12b83bd055a37b438887a7234a23fc3d9894107ae227443d890b083258ec1ba836f0402338c09e87672b0a509c62586f2877b054468d80cb074613d4795803f01960e8c27d8ded0e221e9c6aa8f99104e0ef227dc03f0c7235521dec0cb1f3236a40a88d1b074613d46f687110f4e378c1e683d10eea0d840d0949f0f66338c6ec88cd10f658ec2788a2312350e8e01f80cb1bc6054468d8d55283a1c943378c8d0e3a0cf41de83a326b60864274873309f636a42be8759123e249c43988c9114a246c209845707ae1a4cb1683cc89f70ef41d182190e66054468d941d191a00fc6aa8e0726362e8c6ec87a90f7622ac295857329fd0ef60658de302a2346c7cc86151c0e37621d1c2ad007e35540a88d1b283a323419e871d0cde1c941de88a11206104c3d483d7074637621dec8651f39048616182cd0591032e0a88d1b0f96589406581211bb20ef41eb8dc50b3e1f2c3d481511a362cf4671878306ae14a41e783cd1866060c27d8c8d0ab60b2c2e78da90e46485c09e8bc71bfd173e3e580cb024237641eb8dc50b3e0ef4671878302a2346c29483cd09f6323415687a9007e355472a8de9067a1c222adc1511a3637b43ef897b1b5113ee0a88d1b058e50446f686671bd10ef63e5861709f60ef2294c0cb07ae1f2c3b887c282430f5c0a88d1b2cc6174a065c03f1aaa054468d85290b9e37640d080cb091232342ad8da90e364b7c10083e30241032e0a88d1b0f4e032c6f645cf8f5200fc6aa85290ab636a42e78de90e3e469431cc33f185d173e3d4803f1aaa12244168c8c8ab714a40a88d1b007e35542448c8d0ab61c4438c8ded283a37a22add2df234a1ecc100833710f6509ca768a008a5314a41dec1511a36156c1de8da88ab71f2c0a88d1b26461f7a294c529147236a2297c3b51ce514a60a88d1b077b185c12cd3f31bb1054601f8d55076e14a40a88ce307b209642978de30f9650442ac8da9082e185c1de8dd88a5f18c401f8d550a5209640a88ce307b215647cc8da9082f1eac38d8ab7063b4b7c3d992770402156a12ccba9007e35540a88ce307b226fa0a8c3b702a209645d4831d0c3a18646f18c8b1bb10c7612c8ba902a237b41ac87ab063a36a438a82a0863b09640a88ded06b21eac3889217027a26947e4425982a237b42948359007e35543d5831d0e22105c31287b3242e095c4528258882f14a418e83b70e5e02d40a88791167a4c7c6f186151bb21a947d485a715c60c8c5648de6863b05446d4831d1f32185c7828dd8863b00fc6aa81511bda36a438a87ab0f6621ec447831d0c724b7a18ec79107ae558c0a88ded1b521c543d5803f1aaa1ecc45287911bc6446418e871506b21eac90b813d27a2232c3da81dd03ae02540c1888327ce1ba41568698863b0804aaa8c2e86131ed40548f4b14b9) (q (ReplayFast.packedGroup 6 0x43e408994df009646ac25184d121e643d40338439002643a42cb856b0e9e43fa007c025211e00d40e98fcb000a43e432790fb02ee003a01ac00521f200948478113256a3abc01a822d0c9e43ec34e8177007a3f2a01ad2b51d5e018400290f9116e43cc012908f03be07d40fc81f720be43f48789019010e05a47e5924d071a43a428d853701fe0c4c87b843b0aba202c22e400fa56a3aba002c049000a00948478113009e03f402b8eaf01f6044c0248025211e013c07e822b00e2030c06687d3081e001402b803521ea0b647bd830105fe43a414b8343001d03f600292b5006a43d4012908f03ee406487e85cd0ae63abc5a6869d0bde114a038c04f00920014012908f0226088402b8eaf00e203ee921965d1f9600640b4815f203101c60898025211e0014024804f0442015c75781010fa6103c01a90f50aaa019c1808f7b21820bec17f807080af4e9c98687e8809f001495a8025211e044c024822d03ee406411780051d5e05a47e5838d134e490a024c03521ea155403380050ae60094847811303a6073c7e5905f00923abc5a68169007240640fb804f046602ec02b81631ce616f205dc1ed21f9015e2078eaf0202021c02b8241270243c48748313298e2af202bc05702264b5c2a290c1291a0d4c17d8071a1d20a5c4fd90e2809f0014012908f03a63f2c0248eaf02ee43ec08081cf20be00d487a855500ce044c32890fd0f6e07b402790f300ae4b5c2a283530176003c87482fb0ff20c3c871404f800a009484781cf20be074c7e580491d5e05dc87d90fd03da19443188169203207dc01c80350ae62d34091808721ea013c03890f70bfa154a038c025211e00143db80491d5e04040e98fcb039e417c09181b1006a43d42aa80670a7a24946ef90e3052e216c9b390f0809f10e4080855507ca4ed4253830d0a3a4eb452b90f70ade1cec87f4049a56a001201ac005256a00d201ec05323bd00d60028025211e01247e5924303a60e34089803503ee4984984822c806b0014012908f00923f2c1c692430e5e074c757803521e600f4089901921fa07c47bd81f503f2417c87880870b9e49cc17a89c312963b52024ceaf004a423c0b4901926fe00bc02489cd00e10126012908f1d5e05a480c81f702c604cc73986a900e100d60028025211e044c22180351f9605dc87d84cb2dca01c201ac38d03a615147bd81f70b6e1a72002c049000a406401a90f30a223aba024c03521e6044c0ca40058b9e3d64012908f022607dc958816302be3da47e58027023e417c0db80491d5e05dc02790fb01fa17dc32890fd000a43dc07d938881fb07dc0b18f9f0e7a484a038c74d21fd0126012908f03ee057c00c8048809f128c07e90f5004a423c9588fcb1eb23da482f81b70b9e07dc0af802700e2058c0898021009e43dc07d869b0d7600fc70c92131f3d013e290821b0d9e013a07ec025211e4ac47e58f591ed2417c0db81f702be047c01a90f30206132c26680fd21f5040e8e390fd000a43da07ec1771d5d03ee194856f25f1037ea548f5280f343ec34e817725623f2a027c03715c21fdc3ff80fb01464ed40d88631045900d60898035094612ec0408eae806b3d640278079004a423c0388eaf00c2149c9b3803505b24e6440388d7129218c43098025211e10ac16c93990ffa43c403880df12960bdc3db40dfa1e203ec04288bb014307bc0f584fa806b0094847936721e23abc03080fb010a044c05081b1236e00d43fe40a1804a423c9b390f100e23abc030852701f6021408980a111a200d61a6830d006a43f2050c9490c622bda03cc04f1d5e43a47ac80790a4e200445f892920861d4416c82dd218243fc8718245105e0cbc16890f70dca121203cd0e90ba63aba027cf590092013c02690c11f961a0c293804300e2118429380fb004a423c40088d5236e16040d881b70c6208fc82f40718aae43f2012c113004a3abc038901902ce4b3c7e5404982264702009d1e528e6430487180490d0608ec00940719ed2009475780711f9605d487d935321e6417c7e581b321fa01e425184db09a643e42b081050c7618e495a8f5880f3044c0404071804a3abc0898078804b0094038820102e63f2c2e381290c5e0582012c071040205e487d90fd02e63f2c2e380fd0eee1dc43ba81031eb200dc0ff8377072a0d841b190f10b6e43cc143802521ea1584786855b006e43f40f380fd036a324c87b90f1006e43f403081fb0142438c4a5819281430214167815905b243fc050832110950096094815f1ed2037c82f81b5192643dc225890d10921ae48608159004a438a143c5b721e600dc03884a313ba12ec8e390f9269e3da487b828720be06c464941ff80e208040b98fcb2516171a0fdc52921e200dc042806102264d7445892670ffe22cc050831305b20d34874410380e208040bc90fb02e63f2c2e380fd00c2175494581fb20be021c0ff90f101d6014c04690fd03ce04a41bb836106c62b240a68437036230142db810321c6252c1dc81931a0617f487b844b21ea15844ee949283270ee404386270325040e8788201059e0b6417a82f921d210b414b841102062f943108be2826704cc9bf46398a4e4a648db45d58b8e04cc0af45118d3a05a428845d38ff20aa2294c5b721e5003e7578297001e4302089c52921d2045c089908f1d5e174c0b98fca8ba7) (ReplayFast.packedGroup 6 0x2abc167816f1a110b3e30a87a906b24f4490b88cb027a40240ee8f951e26364a0b7c16f0afa34020b7cd0b157e060c0ec880902dd097e10687a9160e2a0431087cd231e3b945c640c3827e085c30a820d040217cc2f785d904be2c1c2cf86211f6e2e340618ac484bf17cc2f785d904be0b3c16980d787da035a169c6150f5235043f3965f20110b3e2f784f50be6095c40d8d6884bf18543d485f30bb21f9c900825f059e095c6b4847520ae0c52167c6150f521f9c900963b198e32545be900884bf17cc93c8c5319d65b145f6413f84021ea42f985ef048e04fc64187e72402097c0ff8cd9059e3454b628c24859f1e441f680a684bf2a045d0920f028f49e466c413f8be617bc1008247027e051c5578a80828f36f42cf87a9028e04f42d981490296097cb6b82a9ab26336212fc13d164e1ea405d87e7242e564c900835519b20dd46c08d6f0806588c6bc8257107a1ed41854147964e509c0eb81dd14ba367c0c1819d033202bc009897b1bc904fe2f985ef1b7a167c5928b2104021ea468a83591282097c90582a91b3e485c09e813f028a2e840a382cf03ae08ec0c193e6859f1ea41ac9217027a1f9c900894124ee482c16c86e703ae060c9f3897b0c0e0c6494942a98f5217bc2f9846f134e2a0440c9216848f17cc2f78b272d525a7423782a9134e2cc4032942714d63d746a78de1027a16cc0a4811f1a2a15641c38c9d0f22037a08fc0650332047c55286d3080a09cc12389ea855317bc2f996a908de5a745938c8304d613d44098f5d0f9a353c19e82891bc209941548f830fba133c2d4867b08a90aa61eb8403269a3362143c7bb0e0d09ae2f785f32d525a7413582892d4509ae2f985ef1a2a320c361803f04d612b46f2426b84ca0acc33192832b6e21dc2fd93de84bf189468a42418f521f9c9008943107223fc47c8245028a0e640e2920f0482060cb6b8cd910ba331a122cba110ba2e52120cd0910ba345211fd69d1b9e353c5d08c830f5205141d1422385ce072a10fcaff1b7904860908c408437504436c8de083ff0d5c2f785f32dd630920fdc8dd2e1107de0a28ba083e3244475540c38f52010406192c483df11d446041ed8b4e1834a0496772bf9079e86585a7281202ec44941df88ea35c20dac059006906b64cc81ac8367059c7344197a4f20ec20cac0591239064e03780cb124634720bbd75d0d1d05d61b089f482df3adc68e41698ce21a4a0acc3f1086504ce14b84b0825f44d489c8fd91fe23b4a091cafd0799048612f8cde823f0484089c2c10a11041611482211b76230c0784103a6421f0a080d28b2e3a16f207fd28b2e3a065a07ec7250f6d03ee6bf8b8501eb1dbc32c40a19b760282066c66f019e09a41358fa70a1e00ca061c57309d247c205dc053025607440a640a384f60012050c66d0e4a3ad4a31868e80f302d423586d280e301c46fb8021075a00841a586e10daa2fa45e78c4f0f02303c2f29129254e17bc5d84071869609bc66b8d69076a433a033cc251a9e37946418bf11a29018610f8049a8760cd4ab1403da3ae169c4f7872f0e4e3d3c53f803d23f2060c11180ab03ba04f406d806104de012493c80670e1e182cb2195f709d214d439983d700e22f045de8baf126a52bc2ba407180e22f645ee8bdb04ca0b8ca6240718aea22244459201122218a41328a0b1851019e0378bc318622f7c6b48bd31f8e0d7a030d27900970a4c3c794ee809300f406d97832e5a5e3c0258e5d0092015ea8995f680931c9c024841b1385013e8078ea302da4212024c7cd09260122025c03d04461f3421a843307f206143d7929d076100f6bc1972d2f1e03c4a1e978f2e5a5e0c61c87cd01e25e6c01e40498f9a1f1493c8a85085d00f64f788ea80731f34aca40378f6a327c7d540258bf21462009cddd13c5003e2fc91a8800b009484780131d5e01e40078f5900263abc07a8061010a001487c8025211e044c3278037045a077c0fc81f721fa43c480c80390946133c26a90f50ac243cc2e684390916499c45c88b30ff60c4c4a588c521d205bc4e14039804a423c089800521f2193c01b8b79045900de012908f000a43e4327800f1eb2004c757803701ea044c0d880391ee216642c880ef0aa215a42b3856b0a3643d487b80a3087a1ff445384f90dca275c4d382d28073001487c84d521e6133c87a8439000e128c0d88025211e193c0078f5900263abc07a8085022600e415488c521d2270c309936702de0874878894b001a43fc050831a8073003c7ac80131d5e00dc07a800521f2044c3fa87f7115e1ffca1980a321fe146c2b585968027001487c89d5004a423c00992d31f9500d60a6812f0b71004e00290f923563bca007c00521f20094847803503a6003c05880131d5e537c8e294208027001487c800f0a6e43dc2a1851b004a423c01a81cf20be074c7e58123036205a40bb901921f6234c05d8241270243f487890e90aba17f418980ff0fb5003e007800521f21644012908f006a074c7e580131d5e05a480c817721f6001487c88d303ee023401c800d084210ac3e24039800a43e4012908f006a074c7e580131d5e05dc87d862b21ea13548798439094605a480c8561039e417c05d81f70072021c091808d21d2531c07f84a707ca4eb41868b290d35004e0078025211e00d40e7905f010e074c7e58123000a))) (q (ReplayFast.packedGroup 6 0x50ea07dc0e5189a5e8403d87cb01f61dbc3c489790c16159c61e87b702165e740888bbf0b29044607297a10ede182c2b387cb0f7a12f4472410b80f61f2c3928a2f00e103ee07280492876169c3058f070dea4c7a072d38d0f96039407d81cd0c1a183c3b78a6700c103ee0728c0700f61f2c07d810b026e1dbc7ef410ba71a1f2cb2b810b0ede182c30681110caa2aac15d84050f8a3774364411182161dbc305890d01ca03ec42092d300f6176432783af0b6e17bc0f6882b196e3af42298cb1171237cc696410b81ca01ec3f78049287628342db8f3903ce1d2a07dc0e50f961d4cb12843e81cb03944c68791271a03ec791806081f703943e5962507ce1e4464581651d6503d66af8ced13163152072c0e501ea57dc47540f581ca03d403d80fb01b603740858ffb10821f2c088943b0ede1db430587b7023e4fb43978a78823f01ec038411180f61d2c5bd807081f707e403d938d01f6004419a856f081a293c11540fb83f2039407a807b28761dbc3b6860b0c1a50bc08880ef045603ec08f80b915a60c0c77d8512823f01ecb218070822350ec03d87cb1d1225e411540f580f64e3407a8fdd14bd03d608b87cb2ac61f143b783290c1615bc07a40e581ca4fd207dc1cf0931039607287cb0f8a01eca1d876f0c1a50bc10c80fb020f5bfca0440fb81de28340d08e8881cb15bc072874b0a1e128407a8119022221043e58aab00f60ebc2f78e572a7d03d69c68dcd00221d8430640e58ade1d1472a8a7880f74e343e582b900f603941138221170e041411489b301e257dcab187c50e8a1dbc306939b020e00bc2898589044e269400540e580f6047c15c87cb2f4203d4072943b1e3e1f143b783fd0eb6182c0d4942310b2163c01681ad285a08640bd40e5827e03d442c80fb24f2210479c87bd01c904fe08f807b0eb657dc07d8197085903eebd0811f06524c5a07ad7a10f9603ec53295630f8a0ca408d80f481f75e8403d811f24f21d6c08d818f01f6590c1d841339a12055c64a40fba7ea01ec08f875b10b209e493c82b90f7a475c75986f5043501ee08f927905721f2c07780dd01da01ecbd085670b0a39ac2b580fb136501ee3e584d701da037408f92790572089c7cd89b3017a159c2b7856d2d7a299c3e2876f1fbe1074210802d0032170cad0807b233a3c9c099411f85721f2ca08813f023e051c4d3860b02de03b42b3850d0ade06a4bd087c5005a006442884212eb25624181416f8f96047c9c689a7145e05ba08fd38d2b1a04fc0cd811f07f60ae493c8205068a063c42083b084373f9428942058a162faa0b7c7cb057204fc0a3860b0a2600bc0d4810701b2226441a8824828f1dbc2d78d8f0f8504fe3e5860d0c1e3c7c2d6918f0ade28bc289411f8f962994735834481af085c2ff40c38be617bc0618dcf023e083410b8b9b1a921f348eb80d72d521cbc0a389ef10264c8c63e88771baa344c6ed813f10ca24440b740d78be6030c2f78dcf023e08345cd82171a92080406b94b903635d4c6ea40d78be617bc63e813f0c4a035c689413f8be65bca08fc5f3018617bc6e785d9023e31f409f8d990bda17fc47c87632de221cc1b7825704ca206c6ea413f8be6030c08f8c7d2de636d42f7813f028e21dc43988651222227454e8d490f9a27bc4098dd52646344c6ed816f99ee08120a3c5f318fa5bcc2378b0b0bde4a0c1b7963b06ea344c1aa8cd1027a13d403e8c332daa0fb433b8f6304663d74777413f98fa373cb4e8d6b1736060c0a283eb2d6a33440e5813f2dae2ed209fc2e724f2352208fc5f3018636d42f785d9027e11bc39789a7028e05bc10d811f2d3a2e6c7d687b3028a481c41d9646823f1cbc28d8db51616128c0d88065166202d4b608af51baa136c239802f086e047c53596d7262233441d781571e5a40bc22d8e62843717cc397846f0bde344c1ac823f00ca2cc4b608f6315ea160c77d80b50e5e1b4cae88fb882df269c6a48dcf02de344c10d8257018a37541308c1c847f5a741508b9a84374a0c0ffc873113a555460e416f87fe1b14668803f07d61b0c5cd941d1ba9051e4d38db52de22ed41ff8cd1075e0404b25413f9b9e5aa46cc857d0bda23e4480887329462294689813f1a9210648b383370ec65bc44d6836e827f373c3e69167145e5bc2061c5f30bde04fc0a380c30f9a086c61240c38bde17cc09f81470f9a463cb5480c30f52176450888ff0c4223e42f68d92828f04fc06187a90be617bc2ec81470c2a459c50888ff0ae6188447c85ed04821eb46c940a78f22029a0a3c5f3027e030c3d485ef1a9e051c47f816e828f17bc2f98d4f2d525a74123846f166249d407581f5134204f40a3887302df2274aaa8c24828f43349448cd92dae345209fc0c30f5217cc2f785d9027e051c6418d4f047e2a7444e887311fe07fcb54824704d63364237807d234253e427a96d516ce5b5a0a3c7a90c2a284447f8621113a31d454e8d40827f17642f985ef01861ea40a3969d11fe1f9c47c9201048a483c93c8cd9027e331a0a3c7cd0be617bc3d4816f028e5aa4409826a828f17cc2f78c830fce48040ff814682df17642f980c30f52185493c813f18ea331c3f385ff2402364cb1e89ef1b8504fe30a960a818708043d485ef0be6176409f82170186097c0b78d410c421bac7728d3482df1f348eb89a7145e) (q (ReplayFast.packedGroup 6 0x485c43d835906ea2f7c12e8c4486c73384bc580652d910d7e7c4820d16b50d4e2df804d00690d364c8958b06090d163d4892a86871e9419acf8110fd0cce3e8931a865f1ea465041278bd215fc093432788de320499343218a7e164218dc71d01a50c6619d8b68862b21548e94313a4364b1410085d903ba16fc04a8952861f1b5401f430da1ae0a6c877421384260f32180cfe124e90bfe08b833b2e250be602684e080eb01d460a42eb827a0902173c5df2a310a1e0ce8ba326461abc39382870a550b9630d8ab6836b11ec4d281b515210b8eb5e851285bb3fe4b1d42d39aee0b3e75e82bba40258ca01ac0350b7d0ae68d286250f660cdc12b888f2eca0c1215bd4b9023909160b78244822319b408842b58f6a3f3c0ee400380063a72066cfa50199048ebb1812284f33b0caba426bab063ef212fc4750ce5073630b81cc837703b40dd424d88f23bea123c6791ab509163368e4684830de42f3423f8efa1e0a115c1fd1fd5000e3a0800284371f3441242059b1a16ea0fcc68117a107aeb6c824c83cb1e4c76841cd8e2a5cca0dfc71d27c906f630d949e837703bc5f541b7873a38a491d417b828a1874b5b411782ee06ec5f087d1036e2fd40bd8bd508a61e2408e8cef24f2475c4f78bb30b222f14081872517de15f40ab8bfb04ee045a0ddc1b717ea05ec5ea8453030e05dc0288e1d178a1e343e4811d19de2ecc0dd8bf3147a3e2c0de861b11b62fba0dec17702f62f5422981b717ea38745e2878d023a33bc02887c9176606ec5f98f8b14a621cca5192890e4604f456a8bee8377177c30a862114a65c44322887305ca4a0a0dbc177135217c4711417b88a605dc0db8bc5037a1f3caf381bb17de0474420817b0e4a2fcc5fc8487125a2fea0dec18702ee1f2408e8cef1a421eda0dbc403036d06ee98d811c836f57dc0bb4187969205dc0dd8bf5030e06dc91181bc836f061c0dd8bf502ee1e245a485d92e0e2f541ac861d00a208340a285ff242e2fbc38e89a71765061e5a481bb023a06dc5f08def17ea05dc3e4878900a22fbc38d9119030d06ee0bb8563169205dc0dd83a9178a06fc90741bb97c22d240bb884117e61f241d5814504165e5cb128bd4836f2d2412b81b703762f14b1d81bf90e205dc43e835708a65c3ca6141bd94b22f120ddc17707522f840a2820b06ea21cc2e541b7a3da05da0d6c219055a45d20bbc17700de2ff20bbcbfd02ee095c0d4cebd023905de5fe8021178a58ecb0b887110e621f444e8df717fa00840d48bd51d7a19bc39281772a7e1b149558eb483532ff45e2878103522f841ec97152cdd06a65fe818f80de1f3407e811c82ff0a2408e417b8f1605bcaba87b50f3e17643958bef0cda391c5d9968908ae55ec34a8bc500a247bc5fa85ff0c3615f410095930a623e1c09e809503ba2d220b7c333247a1cb4bbf41659a5a0cf463141478e3a1c6c63180651ac104fe1b38be6827719bc7d280cf283a19ac4db8fa6826f54dc66c40e78cca039a08fc065136d045e159902482231e2c4cd869081431cfc3c780390141025e278871503125e5c531928903ca21dc43888791222482c93b8839231a18149ee81c90eca168c2d282b5056e026c04b86ed0aca1f82087c71d128503e607c872104ca0cf4178810f06ea06e40df96e0821f21ec43987b3113a06f454e40f984ca1c84431886910ca4804450837506de2a743b181bb0f65011e13286630e2e0d6415992832b6e267443b8871008e21944889277112e0bac37786f326ae03e40db85250642157c0f5925482175be46b240cd819a0caa083c64f1ee103ee5ec80fb0dc25ce468a40b980f602e4bd48d1481f7008468a97a900f5039694680df876a018a05cc6e117b101ee67986e317b101861d6800480931f2c03d804927ea51b4a04404980c223bc024406180f601243e58657064e01843bb810680c301ec024878f271a230c030832727ea02e429b81dc81734fd402483270f96195c3c78fda80f74fd402487cb0cae124c3c7938d00f60c9c05c8e8d1fb658841c988ec8173012406f807b809201ec336878f1e6d01ee603804909c6577c05c85b727ea03941f3814d009a169c03d8eba81cb4fd405c804901bf0c9c2d3807b8092577c3a487cb0cae124c3c7807b271a18340fe849109fe29fc73b40b98f96012432b95df0e921d4c9c6962501ca256c08784e30172301c3c785a7163e037c5ce40e5af424e6c4e340b9822e046cbd04049908202e407297a102161f2c07d879100921d2c09d93f481f70394bd080fb0f960444bce80d927ea1304a04411180f60ebc07297a1021603ec9c6811101e204546168fb2822302e407d80e52f4201243a2876f020f182c4f985bc81731f2c3e2898d00f650ec3b7860d285e1db4b2183af0c162434198869b007e01bc05c8071131a01ec3e587c528761dbc306942f0c160394bd0810b01f60864083410b8ace15ac4e240fb81ca3134bd08c0701f6042c0bf81110bde3bdc4e341118b4e042c0b280fb07ce04443c4877882231f2c088810b0c161bd407d80e52f4205fc1c7938d2cae00345bd807b02ca301c0a6834900e1044603d810b02ca1f2cb21898d28761f143b7860d285e086405c807082170394bd08c4d02221614085876f1879044607d80e52f420444a1d856b02150446bd0876f1cee182a085c0490e96) (ReplayFast.packedGroup 6 0x181c3e58617231e2b2a041c109164a07f4584820f11d2223c04189ab14c1020e084808314622c940fe8b090c2a1ea409c89fd041e239c4a183ff06c5083e043860315dd07f60848083146207f46ae8a6083fb08dc0848a87027227f4592808701121eac4d5843b2b6e221c93b813d04ae227470a82e5159504e60848b2502722c2430a87a9046e2a1c0e7c0850112073a09cc109010e022409c8a612b6e09744e841398212020c6ae8a30810704245928083027227f40fe8a61041e186c30a8acb161202d4a028fa90342052c0a483a2841f04240458089041e2d043d3940716660194565871527c1083e08481fd14c2507459986c50d860f020fec109046e2a1c04387ab06720f6451a8acb24ee0b9209cc109046e2a1c0428089086e0bbc43b4109846e112c08481390f9211fc0fe843915e507f6084847f0f9210f455a8617085d073e38e8c34827304240d0813909ea2fdc04187890f921edc37c85a707ee3aca084c1390106021c04487890f92073cb5e81fd2bee590ca1e820f04a241b40848ffb1e12004482582592c264d9212cc8bd010e022437a85d105be41ac832863b14ea0cf44f6410988160422128c70104ed042604180f1010e022445e906714ae04241c589ae83fb073c3e48789027207f413b87012c8507f60fe822b8f921eda0fec1cf04565af43c48083010a0224afb9643287a07f437a840d27263d7c0cf8f610706539c1718ae313121d2a115d6bd0f9207443db853d14f21bd4b2141cf8f1204e40458089045657dc12881d1039e07f4bb98951159e408c7ea816721310946b21808b010e022483481392bee47d41288a9b20c6382c1e087c90f12021c0458f170d3e41fa115d5f70f921e24042808b01123d9413b86b323ea09447be8e0d1ee63c5c9168f7906963ccc2e68f6d109a26c209cc08b010a022422a82590622116c7b286b32bee590ca1e93bb045600b409c894505ad116eb5e825908aa116c45e87891f7e57dc1158f7488b70c4412c95d52c850c4623f825908aa116c3c496bd1c423dd41638311078e22f2188c311283a5e9ca6b868c88b71154042808b01123d9435983c92bed096622a8087010a116c0d082590d66076423f96211e8253e4b8c96fd1e8a3cfca0c84a50be633bc08e445b9f7e11542d3808501121e243e4894d145e0cb44dc82e30f861244a7383831ec1115622a89c70f92115405a8087011602243db8a2f05f63884834436996760b1c1b483d1080e004a22ac7c9039e074405a8a2f28221edc17d845508b614ec2de94090b52145a22dc5910116022484c911d038618fc55a857b152d11562f982fb08aa16fc91296be88ab022c0449099223e070c31e9225156a185c579444b8be2020c711443f810a02240df44358ede1ad2177c865037d08de11b8e3505dd0dce1b9860685df10d421f8b4105de264c11b87d30386187c565918f263627f42258b32886b46c411b42ef846e0bbc21a9331168110d621a845b16664f5448a888f1356115222dc2ef055608da177c43513fa10fc5a089d10e2e0214044825d08b6217c177445b810e49dc79d845587e62982225c08501124f549e68896887f274411b8fbb0db22cca21ac23714ca0cdc043808b010a02240248b0915de167c21a8a611356222c446886511ce181c3d8861705da2b2c4d389fc886b10d451887912e0d10d611b864d04790dce2cf8aee846f0dcc21a82370f9a2c2421ec615085d10deb6989d0846f08dc30a8436846f08dc568443b9c1e26aa11bc7d1010e022411b8a47135656dc444888b04ae48044889289027a10e43ea8ad516064f5457d4439950610ba11bc7d1046e28641f5897d0f6e204c291443586e62c9493c8af3143a26ec04294250386185c55a8823044a27b2215c61d0c3625d21b9c42b06e610d453089ab1116232c4328085011210e4599889713fa269c8be8aca88731f344f787b71596186c0e144358f9a319c2168a7f132510b630e842e86e710b41b984350c3a10de0e191d6886b021421a896b046e259c112895c886b26ac1ac888924025bac4ae4373885a1e24aa387cd24f21edc0e1861b0b4e17cc616843513de11fc3ea832d086e021c04483731406288413295b686e7021c042815715ba29041b98ae8886f021c04280891fe63d5c7944435811602140448a0f155a2a2c2c8857f02ae411479a8925204910b6aa387cd010e475c0e1861b0c3a17cc2169279185a10d448a888f135610dca088823023a283c51d8aad0b2206842bf81571fed10de4f2847f13b510d63e6843513ca27bc3ea89f127aa27da21ad41110461ca455d93d5158510b64ba882312c105ee9f7817a88571f34592842b130210b44f68823156a187c217c1c30f6d10b62158981010a022421694250e1e0514acc442b8f12551c3e692790f6e28742f98ad7185a2a5c0ab842b13da10bc392872716221ac42c88ab504ca15ec80a442f93da021c04484f5017256dc216c25d137510ae2f98a9728221b5c588442194e6012453a43af8ee616ac2d385a9075e3c5477e803287f71b1447543f79f422a821fac3f507ed0f9e05a863316610f964b68e2e80b71cbc02d414da5660c2a013c029004e05321d7c0310e5219f41d7438f81220e3a1d7c2c5071d0e8e0198aa11ce10e56b3a82728727024c7b3438f8e0e287c385414d806657940a6438d8f66))))) (q (q (q (ReplayFast.packedGroup 6 0x31d438e87b3114a2a74100890310ca0cf407c826505772e5471982f1027a258a133cc75067a1c746de84f504ce381c6da87a90c2a5d1a133c4f51b7a31d46c9861b04ce370c13282df0f5236d40d08d5d0576331a16fc33d0e121b0c156806b007d099e27a87251b7a364c30d857d18ea0b9401f81ad0f5236d413381a1198e281415d41ad8c3615f438e88ab120655ec399886504ae06b215dc357067a4d34b41815c8547186c3f382bb2af5099e337879108060d846ae87791b6a19fc3d48fb484bf097418c41b18dc60112006c00d2c8506a636b8044831f463c2c84187a90e38246a6404581ae01140c381df035105d6a488174830f061c02281b1031d093606d80dd156106c641f806e831f06c436a8d45049a01bc362818e849b37246868ba506b236bc25585dd054624cc09e887306de095c1268d9700f205145cc424d8e365dd20d8d4b90f9a01bc36a86cb0cae37420cac77116ee22543c783f30f9a39ea0c7c6cb1ba1011606b8d75030e01143948c1d0db23754170831080f301e43f98e14808b035c6ba8187008a06c2092c0c308de320490340458106376c38896f1160a2c2c16c868109da00fc0c787b31282054443d82ad032a242c6898f2f2daa33441ab963b0d9e564c50d80450476099c09284410fc50656276803f1bb62c2c0c78151055a1c44b7887350e5a0d6431294a3242e095c48f824d00ca06546cc424d828a2e6a0cad31f060a19746e7418f8e5a063c98f80652d51063e12f969c830f035c0c3818f032a2c2c63e8d751a921c74126837303de0ce416f85c1080e10142c380c321b50dce1b982df85be00fa0aec15d22e90dce6a48c7d1616573c39f87470e925bc419c82ef0f960f5c20384890b0e36743c24339ade231f46e784f502722e6a177c78f2ac5093606b8070832b061c06b819503531b840bb4195869601c4010806f1d7a35c41268623075a11c42478ac105dd063e06b818f00e2065475e819518fa344c6a4833d2de613ac40d8dda832b095c0ef8c7d1a263524941833d10ee13ac4328ddb22ea0ab460e8eb50621063e06b8d7518b2348c678833d031e095ca8e80211955063e06b81a91ae9061e06b8187031e35d2043c7cd010e1eda0c3c187032a01bc37086cb01423062188c6cf007d065660e8c7d06760b7c01f80a11bb63f441388d12830f06c436a806f0d9637443c787cd0e7e078435f87c1092a0fcc54d40d78f925ea406b8d232a8e17c408b8d6d030e49e46554187823a01448eb941113de1c3c62c8d590c36034a06bd7a901ae061cbd480510f121f2408e80d7032a356438d857712061fb451291ef1ad906568c7872b08f62e040288c59027235b42f88f01032a16fa06bd7a9023a035c1448d5881af5ea402895470bb217c406b8d6c82731c74108813885df0bbc7e9912a85df1d3469c426184c237aa176c6cf16ad0b963678c1285bf1b3c60e428b9b4a370c6ea837d11ce06f20e0d28310e2480490581c106fa35dc6c941c18382366213bc7910f120ec212cd617046f077c2f04159998e028c60940eb81d60fc40cc815903ae0764214947507a1086eac687d3044e10cc08d8237137a20d473591d71672086a128c0491bc108de3e9979c841f1894a51891f054a1d620dbc1b7076107f667b8c56808f020c02341cf8f9a195a0e3c3550799070eabd825703831c6c312417b87ae17b420896990eb104e67c896ba821b504491e41098a8a3dba066c32b04ae0dd41b7813d06aa090406683c4811719b4145854e81131e9c45a408381061b5437089c10dbe077c08b40878e4a01ba042cfc5286d020e0418145011608dc0418087010a042404488671072072430c84208213020c04380850c3a072441b8865011308dc04589a30212277c04280890e3a0cec176408b8116020c0848087010a082c0a281c11072228caaa89968117020c105833d01065b3c0438085011220cc43081c70f620bb2041c08b0896022c3e4842f0116020c086897d130210ac3eb89710dae1b344c296d90781043611b808312de260408489610c2a073a084c08b010604243e48139021a25f421e8980821b022c09c87c9021208dc042817b15e629cc513883124ee26ac5239625021a28620bdc619038608ac04541398896022a084c08b01061f2409c808b0f920124084817b010e02149078879107205148c78a6d03910426084808b00921f240fe80b92c4a28720fec08b0f9210b40bdc08b010601243e4898102731edc8c7842b038504260418109027226ac44380491302111c0454139828a10ea084c5f9010608dc043842102f625ba045c08313260424045861d03f9022e11b8a870106264c04380850112022c4fe81bf10ce20e409c408b841e2d04084808b010a094441b8831119649dc4d58a610532012456588831649094611b8a870106264c04380850271083e0848237150e020c4c987a70e22250c41c8a2703fb012459241098106264c11b8a87010e02145848619021204e610581c68213020c4c98619010e022c418920b06e5020e08481fd10be083c58492771356298409c89fd010608dc54381cf0c2e2b2c3e58e55139e2cca0e7c7a9039d083e024808283fb042409c89fd046e10fc5434139810601240848b090272482c08481fd1596185c3d48ab683fb04240328b330db2274209cc0830212021c0458aef0b3e) (q (ReplayFast.packedGroup 6 0x1d65cb8cc9028a483c0ab8879104201d40be417f98fe0dec3908c6482f701bc4b4817b0f6a195a0bdc37700de3d344b440df901a069c54f848101be50220b7c3610f22401cb6a41478696335c1d68f6a823b264479241178d9a1b7c01f41118d860c3a085d40d17a501e609e807881eb0b4c57a4051828e1f243db80f50f6a047439294110222311c6958051022e339a028c0f50222051c08e87250f6a50440858c9702f6311c387805102dd042e3c48d6306c2100c085417b823a1cac07a81111a3e185c30f8d2327e62dc2088c14700a205ec088970f091104460a38789023a1cac3da94110e4a04448f78aa309ea29a408bc98b022d05ee08e872b0f6a504462a817b1e36186c0248c5a82f71ed408e941101ea051c17f870f00a25c3c8d2416f81a6045a088c1470f123a7c79c857681eb05fc08b80f502f604743928caf18c21b3c1ab96d31b0a21c443e814708a605bc0ab87871c62044207ac1c1076e1b9408e94b90e56045c07a8147022e08944c58e35041e316a112d725028d071e2f884f4838305ec3da8147022e0474a08872b038245546488c4319da2db404f822483831cac3da94110dca05ec02881c109ea29a4648831b1885070671a814682ff1cb408e417b8492051a0bbc5f71c750596a6f979f03b9051e0bb86e1023a05fc6b081c11712051c11e8d2d00a2059439681c71206250c46589110fda23f412f8cfb2bae189415c813d04ae3a6498f87911afa2d840e1817b0bb248946c48d611aea31240e68f2f08ae04c401f425f83822e240a38051038e240c48881650e5a05fc6b0941d1b12097c6248f2f007e19b415b864908ae26d212fc1c127e62e220e3c17f1ac2186c6be882d02cb08f40b28c6304be07045c48147047a34b4028842f0f661894244919310f633ec1eb82ad038e0dba217c17f1ac2186c30b843c84bf09740bb417f838205fc5c441c184be014408e843f085e362433781c11afa01246ba84530b3e0b7c4388ab7250638f46b041c1823a10bc6c4866f087e097c11e8d2d1552014409c8c630382070c3568d60838308f40288d2d0272318c108842f1b1210fc08e825f1aea5e5c09e824116fe0702217c25f06b20144388843f0541097e67d825f196210bc63183ff08061e44b6a8d89055a10e401f87c302a21f2c30e8d7c887333ec08e825f196210bc63196d505860d845548084885f097c658823d1a5a014409c8d7b1af9097e11e8d2d04be05944c3425f823a1cb412f82b7a63e35f212fc25f047a34b40288f91113a28dc0bb425f885e1c74631423d823a10ec3378441087233ec15b8c630e3a08f47fe928c847b10e467d82b718c608f45c48d61022e5b1498a825e887710e467d82b718c610ec6c44441847a10fc5c44439847a2e2421c843f8c32187421ecd75009235f221cc2b718c61c74028890310ca10f421c8cb0887b0adc6319429055a1a9c08b44379ffa55ea11ec23d02390fc6b1e920107e108f621e8cfb047a35f40a38051087e36241ce8cb106ae073c6b08e071aea18541f89217240210da21fc43d19f608f437294b909e910f611e8117056e35f4631898b0782362430a861b1aea4fe46b0423d847a3eec08e443b931605da11ecd89036e33ec08e94b9022e262c63141b787e606dc11e443981a605da21bc8752c75051e0a3811c885f2aa4388871b023a362408f8d60885b471c360436986ce3932009c08d015202bc1b4819d0332004a215d35701710e061ab815c868b236443e8357068a055c1c086a30bad10a60ca8b1885471db43b882a28823065469f4397808a31f46a48b9b0afe0cf440b42a3a7c61ef49f641cf8e360a8a0d5c6cf17a50656b838195044e073c1f98f030f9a1dbc3b88b7723ce01240d5802d072e4c7c4ac89470f8a1cb4b9541959cfa021c0ca91d70e1e1044b834195a3aa073c1f987cd032a1f0a210cb65022d0ff6b469126839f073c1fe41538e36054a208c9791966030c2fb440d827a575a1fece7d1dae23aa043c0871bf50fde2b7829e878b17dc36d42dd87fa3b12169c44919a90a7e7848518846f11bc2a441a5834a351a0d9c1b3022d04ee11b8d3d04b20b4c6df83c5007e3af412b826918220b74661806f2b060eb40028d71053e04eca8e8d0685bb0f141fb425998e60f1412c803e846f0f1401f82370daa36fa11bc03f04b231cc11b82ab1b7108de01f8631061e36fc1fb8cc3047e0b7443d893b046e1e621fbc021007d0f16bd484530dc63042169c6d918210b3eb69942b253d09663ca802119861c7401f8ae50daa36fc1678259009236c43d482d30fce364430c83c51726095c3d04259807e1b546df825904ba30421f8c7a926d90f16b0b86df0bb2207422943c18e3a097431242e78c420b9a172c3ad05c90ee6236816883670f9474984c5095e06cc725437380022eb45a28bb707d62eea045c37301164f6cb6a425584d209521b9c73f06c2100c33f9436812f1cacbb440838106025a1a6c0830fc10ce6837910d0772448218cc22f03c50c469a280ed02bd083e38d861b0afa083a172c159007d0b7e30c9277241606246d193dc8577560c1a6426798ea1ea43d587631b6a34240248dbd04ce2e541088a9d113a21ccb758c1281f331d407c8dc305be19bc38e87b3114a2a74100890310ca0cf4715957b1b26095c32082ba85bf114c3718c1281f3) (ReplayFast.packedGroup 6 0x1382026c7932b9e00ec3978a7b015a02cc2379785260e166ca0485a70fae2cbc280890910da00cc09481a32b1201341da80558802056a026c3f5231e0e841d3842728ae137201ec87719ba33d40f88cbe807700ec3eb803d2b9e49e4038403d809a11bc01d87d7281200f43958d1701ca018c20f826c807b00ec3eb807108de50242cd8791007a2cdc7d6839f139a0be2026c03b0f223e2a01dc1fd012e013402a846f00d60de4ae7872b00da233c28c80ef01da057c01d948103fe16f47398e39083e0ed20ffd19d0b661e44424403b8e560de42378d1715aa1e5c01d41fd80d61cac713406b809a01ac0fe4097809a01ac95a809703fb2cdc038404d80aa11bc7f4929d0b5207f402692b52382583c2a4406b80aa11bc035929d0be61e343bb97370a8e08dc3da92b52a9e3c5c26f406ba4f20154237806b09c24784036807080d74ad404b807080ab11bc3938a7b0a8e4ad402a84e100d624320fec46f0be6139a02ac1fd00aa11bc2de876f0b7e1c9c2a387030e0229ec95a839d15361ae40e3405588de16f47f487272f0a29ec0ff801500e2015456a41ff849614ba0fec46f0e4e151cbc28a7b0a0e4ad402981fd245233e40e3c1c709c107f63938a7b00a611bc2a387030e025e1495a85b314a2233c125889b1ca639ca07ac36109ea02d43c88d5d01e9072e0a28b94838f11bc2678956808711bc84e851b094629ec7a484db099e010c747909f2aa6549c46241c39f5a11bc90380b3018600d20e0cc8319ba314c5ae96b5125d06c63b187a7191e355c73283708353198c944887710ca09940fe41879bd632246f08d530f4e0cf409c8217174e0ba44098d1882bf49ac0af85ab0b79060653d854d09b658520bfd5830145047636f805081fb045c02840758e4a090c08e404583820144022825f036205fc0e080510af2070c0c0861b0a36072c2c88e7d035201d407e954701fe1ebc1f285b7038e37d40c381570dc62f2a0e3c16d218d070e0c0817f0a3607040e585911cfa01d407e954701fe01443d78e6d07ca12fc2db903e8363072c0e082b700a1061e0c087d101fa32f46d78c0b06365044636417f8302551c2f881c103021f4403a80fd01fe061c4098cb51b2a362c2c88157290e1ebc0bf8e6c830f061c0c083330faa3efc0d48d0d182e374c4c58c78830f070402886e317fd03f60c0824901f905fe0e08b9100a103f602281c104be014206bc46d09022b2203dc6cd00a101160c081a901ae103caad85f100f605fc0228187044a1cac632404580f603f40c0817f0e221e9c3e480451a9a504463b407b830238d40c0817f01fa1c440d480d70f4e1f243c4807500f6332473782892b4501ee07e86e505b201d427a818102fe0cf438887a7008a128c3e4878907ba01ec7378289038505fe07e86e50352035c2078075199605fc63c81c71b9213d468683d91d9a1fcc90f417f830206a406b80fd0f4e01142078fbf1b2e1c546a681c71b9103f60c087c9035205fc07e8dd3145e31e207ec17f03021f2407e941118f5061e115818082ff06040d480d7008a05fc6678e0d0d9a33320bfc2d9035206c46e981810352035c02284a30f921e2420781031b5e055c0e38dc9264616446cb817f030d071e720818083630b640c081a901ae103caad833d0362071c7068045030217c40ff86cd1b96387468741ff8d9a09620e3c3571a220f64209889f1102530c6d941b1830206a406b840f2ab60b6403a81c701fb06043e480fc81af072c0ff81b10302035c11286e317710896677818083ff06c40c08dc918f23efc3e480d71b2e093cb128ba51a9906c60d88181067a01d460b81cb182a59a445082890fda31445ff41cb9c6a06020e1c4f519f906060c086df008907062518044834f0b8402841818382011207dc3b1082103362c18f8e80f301e41c340c18af6014203ac0750089022695682f5052d01d604486df034e060404482250dbe3524105814500ea095c0ff837480eb089404486df00ea06046a4820b028a37bc3c28d990e365ad40e5809f105a31f2044ce3500eb033403a8225011233a411280450dbe35240d48d450f922dcc2e4871b263634c2044c075019a0bfc30e8211035201142bf86df01f6030440b864b067e0cf447c887301122f5c60b8c1b17724a240e1813d04822ffa07dc57f042218746ea8d13176a03ec187916681f71c7463e871b1b320bac10882e9067e3072066c2251a8601d407d8b97057e305203ac07501990956bd4823c819b099c15c80cd0dc23342066c2b90dc20dec15c822504aa35246e78211146e0b3c44e8c7d10e61b640668dd486f7089412a806f2de2376c6a48dcf0e220114524830f8bb636d215cc0450dbe307212ac07517361b845a7407584ce01d2042c2550109099e0228267056f1b8c60a426780420adc20182672bee5a72133c0450806089415c82ff1a5202246ed8f8d18fa0e5c09c85db04cd0bfe0c08044857323e4022857f08061b8c5a782110c96176cafb8db4856f0114112825f8dc62f92112d2790449069e0d38dd4847b1b8c0284225808a021c03a81c18dc630720bec6df02f9069e36e8c1c82fb077c0284075aa8e17c4bd480512a8e17640be80752f5201440d38b63041a05145e58a77024d069ebd4805107d606063718b4e82fb5ea40288cbd1b5a2e3c907820d028a21e441081811815))) (q (ReplayFast.packedGroup 6 0xde01895cf007e00ec11f803d008a004401385d9006e2e8466c8dbd241e167c1a28870806f1764018803d008a005400880272d3a00ec0318621006e13a403685730986190c71682572b4a23e201bc1fb050608345b540318076009c00880e50e3200c4393803d01860044013803b08de04041a991d707660c62018c03d008a0044013969d00763384018872f038500c667080e5006207dc7d7814507e22daa018cce10f5238ccac9812080572e9c6cd97971a3100a636a8036804f009c3da8588804f31c413f80530bde2a64008c8f5051211bc00885bd0b3a16fc2ec8015007a011401d8027010e1b54037877f0e4e1e6449989311272238443e88fd0052180469d8d0503e63302014c0b91a9636dc40a8cd2804f11bc00885bd0b5616fc00a803d018601a405a8c3a8023004439391d7004e00a40a581490d5e11bc01580b5009a2cc2015c03b08de004439391d707663d8c01380290296052435780cd006204041a7802b008601c4ae78c6f0942335c2e282e48087005409e803b0daa0a2401bc5a1006d00ae00a803b027a176401586d5051200de3bf8799126621ccb06402b807a0a2402c4011804e00c401d846f020200f457a806f00221cac4f79207075a4ad4b6481d3009e078a008c03b007a0054013803108de2bd40378adf009e16e43b780110056074c0e880ab027a040402280430f6a01541d8803680ab2b7c3d483b3030e01547fa9037206617ac2fd963880ab04cc56c821e808700f4013803108de2bd48eb8070805714f414f83f723ae03bc076891680231dbc0188029002a00f401d846f240e1ed4008823707ee1efa008c7b50ede00542c5858300aa1f0c00887be804f052c0a4846f007a010c01397850a9a3e4c1c9839b00de338402740278296005401e803b0e1e1cbc3938027009e3e4a013c02b0132009a027c06f0185010e05a8015029605240468f9305aa00f403783630185005601e804311ea013c237807d1ec65e1440985bd0cee1dcc2d5805b002a01ac05a84f50fba1eec7a8406baf0a077490387dd059a2d2a02dc46f0b7a1ddc33b807d1ec63dfc058973b0b06481c0ed81991b9a08cc1658122809f11bc02188f500fa5e1401e81490296013c7c98ebf0066016c05a84f50a0e118c357893e80b7010c23788f500fa00f4027814b029215341c9839b00de3384092404f829611bc03e97850062013c90382cd050e0da2027c0b503a20da427a404388de23d402186d500de1c9cbc2804f023e1b1402d404f91ea010c0378727009e29ec01d808708de04041d9822f00d60d4c0f1406b80de1b5426788c10d7e016a027c06b08de00ec47a804300de1c9cbc280870fd2013c0808fad076608bc7d985b300a602ec550807707a60f3c38187b90ef101ae47a804300de1b5423788c10cae016e0bd8c86809f11bc2dc85ab0ee65084393978500a601cc3f48f510e7e233a021c043009e00ec07295cf18de0ec401f800502b20bb409b83eb0355013e021803d007611bc0808fad01ca0de4ae7872b036a2694903805301762a848f383b3150208bc7ff80c32d920f4c15d92b501122c32021c8f50d0200f4237804319c2030c2dc9421006a1ddc2d58e9700b63172021c03d08de010c2df87190185010e021803d009e140c8f18c68809f1c9c237806b14f6013c26d835280d71a0401e80531532016661d80c2809f1a0401e8c3b01860c9a021c03d2d3a1a0402287a908de010c393862d0d8a13a461d80c3128616e4473859d198a01c2021c46f0d0200f467080c30b72508401a87771d2e016c059403d807611bc9c6922b2812169c61685ef027a01ac02c95cf055e01bc3c78ce1007a025c74b80ad0eea2a848f18b4700a6010c072804f271a0694a258dbb154a08da072ccdf1bc2370c1f58ba6815b11bca048059007a025c74b806b055e573c9c680ad0066014c059804380b200f404b922b00d600ec03785ef08de502439791d707662a041178042816701c45bb8dbb05a1013e1d9822f009e09940e040ad88de301ca0440978b4e11bca04938d193205244828d80807b01ac02c95cf007601bc670878f055e11bca04813d0b4e4e3401e8c9902925cb441480331092360491b832306aa1ae439987491a4e2a94055854909d20dc4037887710e2244443e8097126a308c378409780de371c67294c307ae52c4065403d80d600ec0378ca700b2573c670922b08de502409e85ef27ea13a404b80ad251200f4aeb40ad992a2764ac9409780d6016401d806f245617bc23794090e5e475c1d98a81045e010c05d89c680871cbcae7846f0302010c74782a7127a4212035c46f03cd016623788eb09860a240f6403ba4f200ecbd483b503d500ee01d927900e217ccaa3807080ab1edc3438543140e076201dc46f0076160c2c589a700b217cc26783b503d635e402a96c10f2223ac123806b012e2b4a02ac72f2f0a0ed46bc81eb1f5a23ac123806b015a02cc02a8032815b091c3c983b503d64e7c04b8303127a24842de4097aa1a0d72035c32526f90166237872f007648aca1089a700d62a6402d85b90ee629340298059061501ae2dc877319021cbcbc280b51f262bd4026ca4d029900ee237803b0e5e29ec95a804d038e233a031cb9519523422026c04d00761cbc53d80b308de4c1cbc28b311f5a018c33a8ead0e7e2e7a031d2b523c2) (q (ReplayFast.packedGroup 6 0x4c132928324022b7c0108095194e03343f3406f8042012402287cb012a34741ac8ca7168600ac0379411231e355c0098dab0c2e105c065895b1b8e00fc2cf8a14812b02543e580d70042323c06f8d57012a4fccb788045018639540588dab19ca185c18d8c3081bf06dc04ac09509ea035ea0880c2812b00849f980451bca185427a96f10f9a0d8c0618d57016201944a08ce51b56482c1ab8095242d030e01080b3802600846e040b18162011406180b2816300843c880491aba037c68e80b107ae03940108d1d009237940328dab0f8e1ccc1078c308167008407480651b5634743c88ca7019a035c6f28363037a575c4738095827a02cc0de88cd0306076c0eb80950402220c2fe815281d3008468e80cd01cb323c1e08c3081af00843e59411191e0e4424440cd8042033406f8049008a185c06b40df8042379430d80d7851236aa066c02101ae379430d80cc81af008402480450c2e03366d580111c49030e0108d5d008a032406186170c2a36ac6f287cb1caa273c00940c980420d8a061c0211aba5bc402296d70306100c3c889412416558c6f280b38c06371a058c3b7012f008468e8ca706c6025a048c09108460b5a056d521008902ae2d38044814b264414883311bf900863708020810f1de461380cf2eaa033c1638608810b0f5499e4021804205f436a817b179d01e62d385a90ee61ca41c783ae80ef50240224073a0061de2037c0d9049901b6500872f0f6e1b4c1618f9300862cc48b0811b07cd010e234804280d706640ce80b50e5e2b4c0a6811280d3182c0224063938e011202fd31f0f965b542018d6f23e6016e37b94f080b3035c344405580ba4d42027c261186100ae15588f10bde396a014c20b028a088a009cdc300262e9c0a28059197e00ac68c80292bad00ae015804500b237840098cbf174e05140278d53010a0ef2015c01300b2378402a8ba7028a013c6a9820b005620141b084032ddd016602a8013174e05140278d5304160124043804507321ea430c80591a3101560098ba7028a337c0728049010e0cbc022401380b634640098ce100be015402287a9009e354c0318de12d46085c47f88f91b86177c42e406380aa0114027806c80b70154022804f00b601b402fc04f00e1016e02a80451bc25a8c1db87a90052370c2068062809f01a43e6806b174e4c8c7a7804f00be01a43e6806b174e4c8c61187b700b6346461d96a327ce103400881830d8e24da035cdc300d20044028806b04a201142cf804f1a3206241ac87cd028a178c531837107ae21c43e1849324f21dec01f834519bd01ae034804f1a321eac02f8c890c3a043c4738dc306fa01142d38b17138e37ac0c184fc80d301ac02fc04f00d23784984807700be2e9a034cd1900de01544d38069174d01be0228d190f561f348c78da5037a239c9af8e032d3501ae02f8ba7081e01cc66f8dc301fe055c1d88b1504de403a02fd27919be0d5c0a28da50c3e2f241d88411148a346202cd2df2d6a0f5c0e281832a0d015602493f3005202949f98d190f56016c6a98251009217e402f83d919be1e443e3873300d632240378055067a37ac4e38a9d0306016479d406ba7e6346402d8d5300be0f6466f87912a42094459a85a727ea01ac6d2807915c614148e4803280df09449f98d1927f201ba052c3d700bf4fcc68c805b1aa6029410087e500bd029602d8d5327e6346405284151f022272052c25100b6085c6a94097863a250202dc05b081e029404b405b80b602964d385a700ee37846d28bc900d629fc68c405b9bc2016c68c806f013300446fb40979aa6322403987d3044e337c1ab8c2b07625b4c218887107ae21f4a618dc280db01b42f780510dc630aa044c02d12bd01b6044806d0b75022651c8da50c2e04f43d48bc92b26103466f80a71a31021e387931e810b30ec6708299179100a668c83591bc22f240428ba7028a0dc443c88fd024e00a2042cbc918763464042928910f223f45e48ce118761ec46f08b351b86177c00880510bee15fc7c986430cfa0b1431080c90089021605a813d00220f1203bc04f081e01cc66f8357044e18c468c825105ba03a46e18a650f0e055c1eb833506fd01ce93c8d5280df2bc46d2861b162a1892036cb35086901a65e48da500d201ae40187ab0c36192422b840d281101a63d5828a80c7177c804405b802613d2027c271009d0166445888f0fda1ecc31f875880ab011444e88871bc21c7468c82d906b2528c30d85a71b4a271c58b818318460f0a009c01300a74fcc0224013802632240298d530bf21ea402a87cb0e3a3784b51974880271b1400983ff1e3a00fc1358cdf075a028c6154055a646369430b87a900a6354c37d80531aa64c8c6d287230c2e1ea419e88ff113a015498f95630ee2050a02acd532cd23782029c0530f1e013a029c7cd07e61f0439f804f807e1b3c615404d8e5e1edc1d28361016a03d4169804388fa108a01ec3a501be05ba01dc3a506c2021201bce810bfa3ba201ac0511fae0292018c6d700a1009e5f18255004e3502014c01100a1009e0108027005234ea013c795004d00a608e806f0f2a1c9475e8be30766326c170817f0275009e36a8d40802b01240224011af5200440ef8030802300ec01380310daa004400a802902f6117a018c031006e1cac008846f0b72508401a877329b9) (ReplayFast.packedGroup 6 0x3e00f8171049e1e2c003800f005a551c3e882490b62255453e8a170a7e1eda007d1ab00c6003c0f281c5046a42b42fe904e838b39d42fe8e94805b29c400f824f0f1647bc2c8823106422de40b881c515ce00b40958205235605e43db879d213e08d474741e59d3608d485941c5803e093c3c591ef16f2390c299806882f300c42464171803e093c3c591ef08ee11f42c8401f82e211d40e2801f076205e20e2c24f03ca1a2c77141718026007c12786850061007e12c8df704b2004c36c84d5099205c4008859709ca2a9c1f48211015616ac2da81dd15ce0714606801e84230964264846508ee1354127800708ae08442dd86bf13e6080c095878f1ae600cc91b86bc8423004c00881b10ae6084435f803c8423004412680210f524afa0b8c2590026093c2b984570ace15a42b581710f261adca7b8df70ee600f400880690042073427888c724161b64091917b018505c612c80130062159c10885b500d215a42db824f235615ac35d80ef04b2004c0088021051a264433c870d007a13c41d881708423093c2b4856b0d7603bc12c8df7051a19e435b876f01a105e61088178849f093c01f807b049e11d4475425988ea3b1a127c24f04aa08f42c8847b063d095626a954684a302ac2dd424f849e11d471a88ea849f38d407e42118ac6001c32785b723563ecc03d803f14e208446fb847b1d9e13da108c02d048e05820bcd1ab02f23b7c11a8a71229505e68d58211045629c476c4171a2a63b6c0bc817121424ac4819424d8c2a185c09d424b815601a2120cf090be901462578050846f13140284235896e0142115c4b300a1089625c8050844712a4028421f897e014210dc57f00a108462638050841f176c028420d8bf214520d7c5f9035d011630680448417183c02242038c2201120cdc19b0089080628780448343068402241ff8b5a01120f4c5af008901ae047806a80db004403641c9873a5822075c21d01d5070671a8234805700ac355407580ea31ba0d3c7a92011064e54781e8826b0d9409a418d8f1e18d20a0c72d0dc6069a01cc73f0f1e00e207bc6c30025026e3d9887b107623fc44e817f03be055c1b092171c6605041ad876704ae3cf401e96d72daa060c15682fd03923b2c9fd80f70406026c39b873909de0d320bbc25d0245045e01d803e80930124008805102ee045c00986dd026505de0c681768133045c04c418d8c320052024c1770092070208bc01100a25b6408b4177831a00440c985a703fe05dc00941ff831a004401841fd8f1a27543cf41fb88b201420fcce9100a107de91b829483e71e2478482e283e347241ca41edab2603920f5d1a50285067e0cf8044804300846eb40138042004a0a3c021028d042e010810a839700840e541e7804207da07cc02101f1078e010838c83bf008415441d380422a02033c02100cd00fe010803e83a3008463541c7804238420e2c0211525070e0108da0838300843c241bd80422d820dbc021194d06d60108d24836300845e441ab804230ea0d2c02119ad068e0108284833b008442b419380425a720c6c0212cf106260108acc830f00844ca4181804227e20bfc021164105f60108b2682f7008457541758042331a0b7c0211a11056e0108dbc82b3008467541578042353a0a9c021197505360108d928287008469a413b8042367a09bc021158d04ce0108b56825300845c6412780422d72092c0211949048e0108c24824300844e9411f8042320a08ec02118a5046e01089fe8227008466c410f8042340207ac021188903a60108c9481cb008462040df80422dba06bc02117bd03360108c088197008463a40c38042304a059c021178502c60108bec812f00845e9409580422daa037c0212f15013e01082c92636004a01ec021007a355c93c8094807b0084059806f012a100c1b08097079a013c3c8803b02ea025c0378095081e00f204bc0210162025c6f240b1812a35ec0374095804233940278bab012a37941f58dc6812f0084647804f1756084420780b1028a06c204ac7cb29a20084672809500260124022804f17561864b7887b310f6570a04ac021009201140278bab0c325bc43e58357012a5e2c1504095804226948c7813d2d92564a037c021081e01bc0618de5012e095c04a8def2f15030e027806f0c62030c00885f70369030e010804f00de329c6e38bab0c3a34741ac8dab2f1614e490b85d90bb604f49fe80508163008402781391755025e0108d1d009e2eac02480450312064c429892280df00840378de50042338404ac021009e2eac02480450c3234740c48359194e250493b89c9077e214c672406f804234741ac8ca7009e2eac30e8ce10541013e010836300de355c04a8d1d06b2329c0668097031a032c058804e80df008406b806f1bca030c6d5861b0f9a025468e8c3128220d8c130862481af00840378de5018636ac30d809501ca3472061c0210f9a01bc6f280951a3a27bc8c7801315be323c13292830c4a21dc30a8907002201140fc85a7122501be010806f1aae086c01080951b8e01bc6ab80d71a3a0f5c1fc834319c901be01080c306c601bc6478049008a025468e840f067a02c467280cb2a3a3b8420982570c2e22746d588732bda2b5206bc021018601bc64780951a3a08041138d57153a02c444f8ce5110220546e340c38042025468e806f191e)))) (q (q (ReplayFast.packedGroup 6 0x492016c009002613a427a80110f52047c30a941f241645ec065401fa63e002427a91d700221ea4005803f003e039407b811f0512073c427401fa63e002427a91d700221ea400581110026005c14481b5003e04940d68152803f4c7c8eb81110026005c00484f500221ea430a803f281a095c40d807a802f00fc3678122802357940d080ab04060da47d082010a3d002e004931f09ea100c74187910806064a004c00b00121ed4b12400b80125b5400582ad2dae1edc05687332bc1002e00496d505861e4401d86e514720132004c03b0dca00441f9840500121cbc05a918f0f72002c0d083c9078e2b4c1698fdd26fa005a005c009016a076c5358a390e5e0044203840507e6002caf2806d029203c48f580c6802f00942a5400b801229ac00883f3147253e2004c009003e004420383f300260ecc0b18017008217bc00580430c9e00b2021c191011a024c7428188808316e43b787772ec61ad2016c3b30f965e74016811502c900b67d98a33027a07ec0a9802d0299005e1d980070f96196cad08655237e005c0c8923f196d007e00883f307ae0024009803b0cc61c4c3d382d9076e014c12680d5003e009c0bd8175029a056c8d28341281a13c496f94c50476081c39b915e803f09343d3859f003e13c43f3804112321884089401f82a61e1c4f3401180221f348c780fa8023011403282ad00220bdc1798043263e0024009803b0e261b943b8878f079e00fc0d0801f01c10116032801105e6010c3e180a90f8d010e699806c80230194022803b0dca010c00884448087280451c918f058634cc5358f0f00d605540218a94802328e48c7872f05860b046998119002201ac02183e680230f3c3b887c7165200445bc404580ca00ec00480c901c206841e787770089038615680130f8a1f2c06ac24d0cc61c4c3d387e7280e13c406a40c980ca0ab400480130076198c38987a70e661bbc487890b0192068406a8617156d03560a983ef029903260548009002600ec389866300ca0ab439986ef121e48041e783550f6e0bec9f540a98012004c01d87130cc6019415687330f9602b41e7877701520112056c7cb0012004c01d87130cc60684054c24d0cd1019600483cd0ee201943e187b5027d01961e687711e160f343b887770012019497f8e05253609d40ee406586521f1a01dc00907f600f2011c6d90245002639691d70e5a4c7c032941d019202b400496d52bc20ab408b801f8e6609347d8803c80130eb401d80ad01aa1cb498f8065283a00f400480ef01ba03b47ee830506160ab416180af0046007c01f409182860cfc06640238f1e04c469386c1289a110c048401f849a0542004c03b0e5a007c004830a803f1cb4056803b01c25074032820d01aa4c7c05780a90b2e03c40cc8407151a05a423381bd003e4542004c72d007602b40708e05283a0194106931f007a032419b947d0012008c08383d7096a039a083c24d0f4e07ac8d284f107c2055a073c7c30f8e0ad4542866d050204c2011c00900460f2c0ec40e1a63e036c15e8405060a084c19487710f8d00ee056872d263e0194a0e803d019200ec07782bd2cf60834083403b815a1cb498f941d007a019406480e101ba0834073803b020f095c12687a7075a042ca068153024a044c2be84f1067e4544a3e912481cf09a412b80ad0e5a4c7c032824d283a00f43d380c9007e0a3c6b786cf021503861348257015a0354396931f00ca0934a0e803d0f4e0324073803f051e35bc1d6810b01c2028c0a940e7a63e1e3c07383612bc230cc69340e786a2095c1d6810b051a039c13c94c681cf16440de880f07f90386073803e81ab1cb404780d501c20c1c6a38350815b068408380ad008a024c3b984510255039e3d3824d0e6a4fdc073415f8d9e00fa095c72d074640147248692820f0684105410582562b9a068d0051c8d0306072809f02a500b600a859f0f520d5c866878710e221f4330876b298600fc331802c81131b64009402d87be00f2015c7d3005a022432d802b0b1a16144d380c10eb63d6a015c7d30112196c0158a6f01831f4c044865b027a00ac016927902c608247d940899c6a04f4015802d0112088406885bf02be193c08280b701824eac13e4105827a03442df864f157204f406885bd0ede16fc327822900561f4c08280810069034611082291c6a04f4015802d0112260c93c816302d6193c2d8827d018202dc9ff8df6816f05140944089aef2089ca6f81d71ed23eca016ce35032d00ae71a813d112217bc01589590ede05140c386b4803f455c2fe9078801f1e2ca8f95c90cda255412187b52dda1de2003c24f003e1e2c8f78259049e007c0e28249001e05c43c591ef000e05e40168a71048e00cc5768273029217cc4228088805b093c0b8802d038a001c00f878b23de05e45648249001e46ac764834b0ef220a46c180d1020e07547b480b70062313a0e2c01f005a093c3c58a71038a03bc2b594ef0d75071600f800f02e200b4127878b23de001c0e28d731052034404485412b9607720e2c01f005a093c3c5825a82f311942348590805b007c3e496ec801f007c12a8a71003e093c3c591ef001e00b429f9425045d00b608c85930459003e007801f02e2093c3c58179005a09242418955089100b6007802d02f3007c127878b23de05e2016c53f003e093c158841f2bed) (q (ReplayFast.packedGroup 6 0xa60208071003e19bc004843706960cf400a800906b20edc30b81d1019a54740ae956d076a054c15683d70f221d4c19c8135035d007e00a80090082213c30b843680170f0409140098012013c005884f019a007c3d487630f4e0054b75803d015a04ec4398129113a1b6451b801302861c9493c80a2803f002c066801f015a1b3c01f86850479007e005884f019a017c02080490252007c0a181eb01a604e41eb8153156604ea00fc00b019a213c93c831b02a5002e021800a80231b3c04f400b80be010401480110016007c05687b5007a005403286170f4e300412e894324020dbc8c988e70ed20d54acb40658c2e13c43d380b11282469448583d71e5e124c01f40298696017c020804900ca0eb470d8943107201d405980b1005204ca03ac34b075a386c02080490f6621ec452807100ea051c044963b012d0226024808d04ba564c08e81270372106203ac7e9017a28b4b1f80db2d120a4c14b406580ca100c02f8071069601d412e80b10266071c04481391566048a044c7a71bf202fc01e407580ca095c02f80710082047403a87a72af600f203ac12700921ecc4528a0880cb017c0248071069601040328e170f662294719813d00ea04740598127047a28dc3d1811e80eb0d2c70b804908060d848c982ad07990196038808b2c7e00fc36780b300ca04ca02fc33708520692027c0090082043c06b815f00be03d406b825d0676013c39f81c304320284156815902ba1d8c8c9404f81ae022406b805f036e08f40f1813d009e15f43d180b8809f06dc02f80f501ae097419d8f1912061ecc0f1804f01be2194452813d02b20bc458d8a9c80bf185c30d80150171013e19d890301a61fb40748e610eb10026020804f007a1e9c004810f0316017c0ac80750172186c3d988a501ae1b6451b8013047a037c3968fcc80eb1e9c00a861709e22adc4858f2f007e035c36c81410025017e02780090f9a035c36c9411002500260048043a4f203ea004c03d012a029400480490f4e010405a8009008201243d387b310f601d448189111286239c05b90cd02a6033c278805f22f63cbc39980430135033e00a81df160203260c18062816f002402080490f4e564c0924095807a029400480490f4e01044a187e711fa02dc04a80c0818f13a403440c183a6072c0f385df0bd9025600487a7002a4c7c39680130cc6072c0a2859f1232025205bc009016d02d6ac9817480eb433404a405f89e256aa027c04f00ea1ca400586c5007e012415187a900821b0c3d9801310f6017a051c6cf1e9a00fa03ac04f021e05bc41f80b900df177c7db404f809e0fec0e1404f8e52013c06b806f040218b40af406f809e005405c810f0afa035c7d2866f00de00640f4805301d24d7c0ac83ad039e0cfc70f8e791c3501be7d290052af5013e7d2866f014501060ce81b100de06d43378075009e0104051c0cf1f4e0804068404f8e36013a019c1d714ba07740cf819b1d4202bc5968b9f040200ca027c35900ea005405a806f036206d4abd94b904ae013c04889e106dd01d638d807500820304094806f036205342cf82df10e22dfc9414075836a01bc0d883ff0d8a3c740a983ad00ea00fc05180cc81831c6c0da806f0e1e0024020931f016a08540278079029a188410b806f036219bc0da8fa3009e0d6438d819d0f6203041ec815300a633fc09e809105d1030620a87eb1146095c47e881b0436191a05ac71b027502b600f800909e902a68ea8314814f08d40288edc814b34a493c80a6813f5a2401f409781820252049ce4f046a3f9a046c0e504ba025a043cef90bfa3bfa042c21b16a101f685c90b50bfa414a036c21b22cd019604f834b034a37e432040058e6600140328042800b1ccc002803d00d71cd4021d5df007d001628d81b5002a185c3998359076e1eac59687250432010c7988a9b131a167c0c6823f007e0ecc350800480cb1cd47dd803c80c31e3c01f401f803e1c94005405f8cde021cb16832a80a71e445c1404f8e36050a020c71b021d00eeaeb8575027a060c2fe852d03a900b642780cd1316043a00fc01f008200ec0088013008200241f6802d00a613d439086d90242013a016c04100120fb4089801300220994b1d8041027605f4009800909ea480414e802c80b7024c10140538db2025a027c3f1005901368438ea502da4042022c3e300890106004804d008234bc038803911d501368d8801e808b089c0ec940f2b19010e07c802680831ed40048727009d004602080090022010c4278e5500e1010e021803f001202cc020811d00220cfc38d834b008a01c41d68e1b009a068430b91a507ae0bba026c085009a0d9c56d807523e6511c1e8404d87a6264456d40459af60042021c0090086039402f801080871a5c00480b300820ddc13d80a500c1010600481c91a6e004600484f502360044005807d00590046008803b80fa002a008c009023e185400884f5073a03940d180cb0b3e0b9a016c1a101563e840d0802d06d22d7cb144011801213d400587b500225b54201805a8023002408f800b00fa213c30d84f503461c3c00887a903da04f41898621019500b60ff82010405007e00480708017002c004931f09ea475c00f8ef50f1e18b439f802d03de10b2016c0090356004c15684f5002200b4132803b02ae0e04089403b8f521854384833d07e2) (ReplayFast.packedGroup 6 0x8f424b802d06be004c7c4402d908600c45a94027800a551c013879b23d9009e0028249001a551c2f98101007200b401391c7062a092c0768033004204142de402d805a065400295470be6003471a80a9007200dca124039800a0034aa385f31c6a295400295470be638d4a12802d00722cac58c4039800a551c1248e350be603bc2b4856b00721aec2c880052a8e17cc3e8872b231e4b741378346805b001471a95470be6003412487d1005a475401d81bb0866063c5ba403b800a551c71a800d005a47540768249020217cc01985bd2846009c8e38021049500ce0029547001a03b42f980ab1c860014b5e8020805b0014aa38249020217cc0198e7d005900e6002829329de1dccae340378e56369a01acea9043e4372019c0052a8e17cc00683151c6a50942c88a550e56269c0fc826f06be0014aa385f31c6a003452a82490fa2040c18a800f809a087c1118ea6801b0014aa385f31c6a1f44007824901fe005c3cd87af001a03b410e80eb16f200b670080278052009c015c21f04463bc2014c237044a014477340279dd640fc0b690a8801b001401190572a8e005c3cd85f31c6a1f448eb8027001a164458c85350a8607647aa8ca2804f001401391d72a8e17cc00b87af0f3609240078e350fa200d46d385711c02317c01c84f4804f00148eb90572a8e005c3cd8249001e38d43e8872d26361c943cb869109ea07cc78796df0b66281c0eb40239cfa0012010c0210046009c10f80871d0d009e8b185fd20f9008e11b8225006d00860108237044a3bb2010ceff043e459200bd1ed0009004e30a806c801f0014a1280052a8e16dc2d885f31c6a1f4412480170f360084009872d0cda4c6c392899b001e5c3427a8779246e02741b54013800a551c00b80131d160422009c0050042551c00b879b049216dc2d885f3142e396400987290cea5c343bc895506d6471c22196e507961c32009c0052a8e17cc2d880170f3607c4010801304921cc42148e591cbe02bc1818b9d20160d72010c0052a8e17cc71a83210042007a009c005002e551c2db8425002500860029547002e1e6c2d8824906da17cc91f87af01fe16dc20d841d021206cc0c2868b00a9007eafb80048023004476c4017800a551c2f982b1247e38d43d78017064200460538010802f3b6400380a6802707740848e7e802308dc8a4400b9c6a0012004c08f00b5001604c801100161f34002941100261b64061400580121eac0028011029a186c02087e72402032cb6280c28023004400b8009000a177c31887ab076e007c09e857d1f6e17fc128807702e6059c2fb84d909aa018c9d08e6c803f002400880490082575a00bc0490012010400f40118016475c008800b00120edc06686d9002652e4392802d0079004600880050c36177c00487ab0082575c09e802108ae186c2be85ed163614c2008c8f90082001430d94a30011002e00280090082004430d8023002e0014008861b0c62002402094a327a2227446595d7027a0304037857d0c36009c3ae82170bb22a742df85bb0196115c03c800a802f02ac06380050022002402080168047528c47c40178c361eac3248457081a01da00ad1c704950046048814d002a054c0a1800907b200143188011037a1eac020820f002e104c44e8887019215d200bc631049a21ba00ac017002203f412b8ee31bed004600880148043069c03b401188ea005c12b80110199005e0048143000a4a0c439889d012259a200ac0210025002e0e6803c800b0014005803d002e20b40098021002a185c27894c50e6601aa00fd1170251005e00480050082007c31282570046004c3969575002d007e002804902461b64009872d047a56fc0964005801600241db800500ce002401e87ab0082005400f811b109e13c430b8ab727a2482c93b890b11963cbc01f878f0196167cb598eb1024e558c35a819107ae17bc2b98a6f24ea00ea00fc0150f9600f400f8009002a0edc30b802c803f002415987ab00824f44a5193e729161ecc4328911113a0f5c43d8029232a1bc409b814309e60f6c0df8a9d04c6253a002c01f001600f40048005023e262c09140298e661cd403087c0800b00f40028009056600ac00a83b72512359c43b83d71222053c01f85c10e6646540164005805600540048041109e0604002928909e2185c43b88710106244490581270dda089c3b286070306011200fc009001600f40098731236205fc08f80470351002e004801f0052055c027800b009202ac02182510b7a1f64019404382b602ac0be813d0296052494486af10e221f440a811300a608040344033802600a4011400b8052010c014801f0082002431282572bae04f4027817d0016017c5178309006608cc0fa806280bf00a4004804103ce575a027c00b005200243d5813b049a2adc93b801700120edc394873f1e4a0ab421583d71d0500a641f800a803f4d7c005c00b003e00a4021c023002500a6005801f0142005a00fc009003e3eec475401f805600541db878f0e7e230c61f86751ca20f5c6b382ad04821c32005c01f02ae01c408f833d0052047c0048043049a002a021c0c50e4a19bc08f83b9067a05dc0be80092a3a044c24080ab00a500a6392866f02fa04ec00483b70082095c38286252a3a185c08980ab04020d24029401f80e20054004801f0052050c30b83c10161))) (q (q (ReplayFast.packedGroup 5 0xc7a010c0330082176400585910842008409e803500ee00c46018c0f1f6e307a01ac041001610842c88021027a00cc9a98a17007e1afc18f403380862304abd8fa500b100be014802a804f01342b580548043005c13b8045008e005c019803b005e002c022827700724d1c2db85b3005621b402591c700420d543ba83612dce019401a9689004e019c10180bb03c2152445688df0062300c90b861b183d019e00b8033007600e49a38277005e16dc2d9802b0042002c022886d0eea012cb738065006a009cb4483550f5207844568031242e185460f4065821a0e52010d1c709361de407180ed049620a40828020805700ac032404b870a18da017c01704ee01140238017007200cc033849d28264d1c017844f0886113401d849f0096092c07681af0041019e9a3802b0b6e0196775823522b900160fe8004801b00344cf4063801a0c04002406185c6001202fc005001a070202ec00d189d016e006861280af3efc002405599720012029cfe100090146006898e809f0034a7c404dac860012025d67300090126aa38004808f1e7c00240458f920012021c78d000901062f98004807b0034117403b801a0eaa01cc0052f5200ec01c8fd9007a3f8c10f897f1c9d00f601d8039007a3f6201fc005001a17c49a2831129f20f9201ec00d1fba4d1201dcfe7012608ac1118fed26a63f8a01cc0391fc6087c7338e4e807337c43a78fee806f0034a99929b07c900cebd48004805b00341d58016804f0a6c15382a51d724dcc1864023961e001200dc00d03ba3f0cadc8b9c80275e249a38076802328fc1118a2a801b0014aa38011075217cc00d800d048a004c3e8918f142e058401397890b6e008c019823d0365009e00280132a8e17cc71a8026801b001400d80132a8e17cc008879b075216dc2d8800d1c6a1f446dd8103009600e401986bb0d7a1d1c58e802d000a5e240c2800703663f8452b837280670014aa380110f36004c2b893b88037004c00380050026551c2d880110f3600cc01c87d1075207dc08185f3247e5e242db800d1c6a00dc0c281b3167e3f8400d403980ba5b7a01bc057000900ce0029547002616c4008879b0fa20ea40fb81030be648fcbc485b71c6a269ca5c85911cfa01540d98185005b106c3e140278642509200dc00500220ea4aa381630be6004c91f97890f3616dc2d8800d1c6a06140d991d514ae0dcc12982d12af60c7a008c013000e0014aa380130be65e2400280132a8e17cc15880a7247e0042009c00504920034aa385f31c6a176401394df268e01fc04093ab1cce0c5c03b801b0032036406e8ae70b7a1dcc525869100260eec65c40138f52) (ReplayFast.packedGroup 3 0x2c027805b14ae0002006c04126a616dc006800f808a010c076805313964d140d9400d802e000c020803100f6002c21085b70b624d4c021801f08060e0c1c5840908920f9401b8061007a013c02f8a57093603cc02a812f286e01740f8801a8013005c00180410016011402180130156008400f840b08060e0c204832d001216dc00a8449001a06cc027805b14ae00040308068800316dc020804305b611ec02b96df00025d0c5de400d800e002600b80ab0086007c1c18779004200240208013001601dc00a80290056018c2c881f900a2052c3cb80572dbe00340074021802e01141c596228007010401980210006)) (q (ReplayFast.packedGroup 2 0x21403e4007802e00040208043000e00bc011800d09360e0c00f400d8e8e0132003c0170002000c020800b0086018c2c88239003e009c1c183890dfa07e435e80510ee601ca000c007002e000c2db85b126a6010400580450086003c00f840307161024006832d08f600041f280310436307a000c5b126a6) (ReplayFast.packedGroup 1 0x168049008208f40058045000601040048001000e4ad49d580051cce02049a3807f0f5e036406e8019003a014457380250022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41183 : (runProg 6 (evenMask 217) (s41183,get4 s41183 0) p41183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h56 h64 h76 h84 h90 h94 h106 h107 h110 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41183 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z7195,(R u1 Z4 1)⟩,⟨Z758,Z4314,Z758,Z758⟩,⟨Z1591,(R Z5141 u84 84),Z1591,Z1591⟩,⟨Z2316,Z6175,Z2316,Z2316⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3575,Z7383,(R (R Z192 u76 76) u84 84)⟩,⟨Z940,Z4452,Z940,Z940⟩,⟨(R u106 Z1758 106),Z5294,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2560,Z6771,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z341 7),Z3764,Z7605,(R u7 Z341 7)⟩,⟨Z1121,Z4631,Z1121,Z1121⟩,⟨Z1899,Z5540,Z1899,Z1899⟩,⟨Z2761,(R Z6878 u111 111),Z2761,Z2761⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4095,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1365 u28 28),Z4994,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2052,Z5694,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z7038,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3437,Z7231,(R u65 Z25 65)⟩,⟨Z794,Z4347,Z794,Z794⟩,⟨Z1640,(R Z5173 u84 84),Z1640,Z1640⟩,⟨Z2402,(R Z6555 u28 28),Z2402,Z2402⟩⟩,⟨⟨Z268,Z3617,(R Z7447 u28 28),Z268⟩,⟨(R u52 Z980 52),Z4499,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1817 u107 107),Z5437,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z389 1),Z3829,(R Z7688 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z4665,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,(R Z5589 u107 107),Z1928,Z1928⟩,⟨(R u62 Z2790 62),(R Z6898 u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z635,(R Z4138 u84 84),Z635,Z635⟩,⟨Z1390,Z5040,Z1390,Z1390⟩,⟨(R u57 Z2097 57),Z5738,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7060,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3471,Z7273,(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R Z4387 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1677 1),Z5220,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2472,Z6734,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z302 7),Z3666,(R Z7491 u28 28),(R u7 Z302 7)⟩,⟨Z1051,Z4536,Z1051,Z1051⟩,⟨(R u52 Z1835 52),(R Z5475 u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨(R u26 Z446 26),Z3873,(R Z7741 u28 28),(R u26 Z446 26)⟩,⟨(R u56 Z1202 56),Z4715,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1963,(R Z5623 u107 107),Z1963,Z1963⟩,⟨Z2863,Z6925,Z2863,Z2863⟩⟩,⟨⟨(R Z673 u30 30),(R Z4167 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1471 u30 30),(R Z5069 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2194,(R Z5803 u107 107),Z2194,Z2194⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7079 u111 111),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3528,Z7325,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z879 26),Z4415,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1738 u42 42),Z5254,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3735,Z7567,(R u71 Z325 71)⟩,⟨Z1086,(R Z4602 u107 107),Z1086,Z1086⟩,⟨(R Z1867 u116 116),Z5499,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R (R Z6845 u28 28) u111 111),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4055,(R Z7800 u111 111),(R (R Z543 u76 76) u107 107)⟩,⟨(R u121 Z1274 121),Z4955,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),(R Z6972 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4205,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z5115 u84 84),Z1559,Z1559⟩,⟨Z2250,Z5841,Z2250,Z2250⟩,⟨Z3324,(R Z7133 u28 28),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7202,(R u1 Z12 1)⟩,⟨(R u12 Z769 12),Z4322,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u127 Z1597 127),(R Z5146 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2339,Z6215,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3593,Z7406,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4464,Z958,Z958⟩,⟨Z1779,Z5301,Z1779,Z1779⟩,⟨Z2596,(R Z6776 u111 111),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z361 71),Z3782,Z7617,(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),Z4643,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1905,(R Z5557 u107 107),Z1905,Z1905⟩,⟨(R Z2769 u125 125),Z6886,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z609,Z4103,Z609,Z609⟩,⟨Z1372,Z5000,Z1372,Z1372⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7042,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,Z7239,(R u65 Z29 65)⟩,⟨Z804,Z4352,Z804,Z804⟩,⟨Z1651,(R Z5179 u84 84),Z1651,Z1651⟩,⟨Z2423,Z6718,Z2423,Z2423⟩⟩,⟨⟨Z287,Z3633,Z7463,Z287⟩,⟨(R u52 Z989 52),Z4508,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 Z1821 52),(R Z5445 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R Z7693 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z4675,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1939,Z5593,Z1939,Z1939⟩,⟨(R u126 Z2807 126),Z6905,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z646,(R Z4144 u84 84),Z646,Z646⟩,⟨Z1427,Z5049,Z1427,Z1427⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5745,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7065 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7287 u111 111),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4392,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5238 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2479 u64 64),(R Z6738 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3672,Z7501,(R u7 Z309 7)⟩,⟨Z1060,Z4546,Z1060,Z1060⟩,⟨Z1845,Z5481,Z1845,Z1845⟩,⟨(R u52 Z2670 52),(R Z6829 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u106 Z473 106),Z3877,(R Z7749 u28 28),(R u106 Z473 106)⟩,⟨(R Z1229 u84 84),(R Z4909 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z1972 u110 110),Z5630,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u127 Z2869 127),(R Z6936 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4172 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1487,(R (R Z5093 u84 84) u107 107),Z1487,Z1487⟩,⟨Z2204,Z5817,Z2204,Z2204⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7095,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3534,Z7337,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4423,Z897,Z897⟩,⟨(R u106 Z1743 106),Z5264,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 Z2525 57),Z6757,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3741,(R Z7578 u28 28),(R u71 Z329 71)⟩,⟨Z1095,(R Z4607 u107 107),Z1095,Z1095⟩,⟨Z1871,Z5513,Z1871,Z1871⟩,⟨Z2735,Z6857,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z548 12),Z4064,Z7822,(R u12 Z548 12)⟩,⟨(R u121 Z1280 121),Z4961,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2010 71),(R Z5676 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4220 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1578 u63 63),(R Z5121 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2260 12),Z5855,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,(R Z7155 u111 111),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,Z7207,(R u1 Z17 1)⟩,⟨Z774,Z4328,Z774,Z774⟩,⟨Z1614,(R (R Z5160 u84 84) u107 107),Z1614,Z1614⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6311 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3608,Z7416,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),Z4482,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,Z5419,Z1790,Z1790⟩,⟨(R (R Z2610 u116 116) u122 122),Z6785,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3806,Z7636,(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z4651,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z5562,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6890,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z621,Z4114,Z621,Z621⟩,⟨Z1377,(R Z5023 u107 107),Z1377,Z1377⟩,⟨(R Z2077 u120 120),(R Z5720 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7047,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3451,(R Z7250 u28 28),(R u65 Z33 65)⟩,⟨Z808,Z4363,Z808,Z808⟩,⟨(R Z1655 u94 94),(R Z5188 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,Z6722,Z2454,Z2454⟩⟩,⟨⟨Z291,Z3644,Z7470,Z291⟩,⟨Z1028,Z4523,Z1028,Z1028⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨Z2657,Z6809,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z424 65),Z3858,Z7705,(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z4686,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1950,Z5600,Z1950,Z1950⟩,⟨(R Z2821 u120 120),Z6910,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z652,(R (R Z4155 u84 84) u107 107),Z652,Z652⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5060 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u106 Z2164 106),(R Z5791 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u62 Z3191 62),Z7071,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7301,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4400,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5243,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,Z6744,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z316 7),Z3689,Z7513,(R u7 Z316 7)⟩,⟨Z1072,(R Z4591 u107 107),Z1072,Z1072⟩,⟨Z1851,Z5486,Z1851,Z1851⟩,⟨(R u52 Z2675 52),Z6833,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u12 Z494 12),Z3919,(R Z7754 u28 28),(R u12 Z494 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4914 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1977,Z5639,Z1977,Z1977⟩,⟨(R u56 Z2888 56),Z6942,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z683,(R Z4183 u84 84),Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5097 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2209,Z5823,Z2209,Z2209⟩,⟨(R u126 Z3303 126),Z7107,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7344,Z141⟩,⟨(R Z913 u84 84),Z4438,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1750,(R Z5279 u107 107),Z1750,Z1750⟩,⟨(R u121 Z2541 121),(R Z6761 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3754,(R Z7588 u28 28),(R u71 Z333 71)⟩,⟨(R Z1102 u30 30),(R Z4616 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1879,Z5524,Z1879,Z1879⟩,⟨Z2743,Z6864,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z555 12),Z4075,(R Z7831 u111 111),(R u12 Z555 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z4979,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5682,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6994 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4231,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,(R (R Z5129 u84 84) u107 107),Z1582,Z1582⟩,⟨(R u106 Z2280 106),Z5963,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3339,Z7175,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R Z7217 u28 28),(R u65 Z21 65)⟩,⟨Z778,Z4339,Z778,Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5167 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2358 62),Z6471,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨Z263,Z3613,Z7428,Z263⟩,⟨Z973,Z4490,Z973,Z973⟩,⟨(R Z1813 u107 107),Z5432,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2616 52),Z6789,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3823,Z7669,(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z4656,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,Z5575,Z1923,Z1923⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6894,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z628,(R Z4124 u84 84),Z628,Z628⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨(R Z2081 u120 120),Z5730,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7053,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R (R Z7254 u28 28) u111 111),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4376,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5215,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6727,Z2461,Z2461⟩⟩,⟨⟨Z295,Z3651,(R Z7480 u111 111),Z295⟩,⟨Z1044,Z4529,Z1044,Z1044⟩,⟨(R u52 Z1830 52),Z5459,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2661 u116 116),Z6813,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3863,Z7718,(R u65 Z431 65)⟩,⟨Z1193,Z4702,Z1193,Z1193⟩,⟨Z1956,(R Z5618 u107 107),Z1956,Z1956⟩,⟨(R u56 Z2829 56),Z6919,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z663,(R Z4162 u84 84),Z663,Z663⟩,⟨Z1461,(R Z5065 u84 84),Z1461,Z1461⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5797 u107 107),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u127 Z3244 127),Z7075,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7309,(R u65 Z69 65)⟩,⟨(R u26 Z869 26),Z4406,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1724,Z5250,Z1724,Z1724⟩,⟨(R (R Z2503 u110 110) u111 111),Z6749,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z320 71),Z3716,(R Z7525 u28 28),(R u71 Z320 71)⟩,⟨Z1076,(R Z4596 u107 107),Z1076,Z1076⟩,⟨Z1859,Z5492,Z1859,Z1859⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z6841 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z519,Z3966,(R Z7762 u28 28),Z519⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4925,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u7 Z1987 7),Z5655,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6961 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4198,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1554,(R Z5108 u84 84),Z1554,Z1554⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨Z3319,Z7123,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3569,(R Z7357 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z917,Z4447,Z917,Z917⟩,⟨Z1754,Z5286,Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6766,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3759,(R Z7592 u28 28),(R u7 Z337 7)⟩,⟨Z1108,Z4626,Z1108,Z1108⟩,⟨Z1894,Z5528,Z1894,Z1894⟩,⟨Z2751,Z6869,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z564 12),(R Z4086 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1355,Z4987,Z1355,Z1355⟩,⟨Z2041,Z5688,Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7016,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4245,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1586 127),(R Z5133 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2295,Z6059,Z2295,Z2295⟩,⟨Z3353,Z7188,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,Z7197,(R u1 Z6 1)⟩,⟨Z761,Z4315,Z761,Z761⟩,⟨(R u127 Z1592 127),(R Z5142 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2318,Z6183,Z2318,Z2318⟩⟩,⟨⟨Z194,Z3579,Z7387,Z194⟩,⟨Z941,Z4455,Z941,Z941⟩,⟨Z1761,Z5296,Z1761,Z1761⟩,⟨(R u52 Z2576 52),Z6772,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3767,Z7612,(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z4635,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1900,(R Z5551 u107 107),Z1900,Z1900⟩,⟨Z2764,(R Z6882 u111 111),Z2764,Z2764⟩⟩,⟨⟨Z599,Z4096,Z599,Z599⟩,⟨Z1368,Z4995,Z1368,Z1368⟩,⟨Z2057,Z5696,Z2057,Z2057⟩,⟨(R u57 Z3032 57),Z7039,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3439,Z7232,(R u65 Z26 65)⟩,⟨Z798,Z4348,Z798,Z798⟩,⟨Z1642,(R Z5174 u84 84),Z1642,Z1642⟩,⟨Z2406,(R (R Z6559 u28 28) u111 111),Z2406,Z2406⟩⟩,⟨⟨Z269,Z3618,(R Z7449 u28 28),Z269⟩,⟨Z982,Z4505,Z982,Z982⟩,⟨Z1818,Z5439,Z1818,Z1818⟩,⟨Z2629,(R Z6796 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z392 1),Z3830,(R Z7690 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4666,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1929,Z5590,Z1929,Z1929⟩,⟨(R u62 Z2792 62),Z6900,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z637,(R Z4139 u84 84),Z637,Z637⟩,⟨Z1391,Z5042,Z1391,Z1391⟩,⟨(R u57 Z2100 57),Z5739,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u122 122),Z7061,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3472,Z7274,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z4388 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5223,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),Z6735,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3668,Z7494,(R u7 Z304 7)⟩,⟨Z1054,Z4539,Z1054,Z1054⟩,⟨Z1836,(R Z5476 u107 107),Z1836,Z1836⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6822,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u12 Z451 12),Z3874,(R Z7742 u28 28),(R u12 Z451 12)⟩,⟨Z1203,Z4716,Z1203,Z1203⟩,⟨Z1966,Z5625,Z1966,Z1966⟩,⟨(R u127 Z2865 127),Z6926,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z674,(R Z4168 u84 84),Z674,Z674⟩,⟨(R Z1472 u30 30),(R Z5071 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2196,(R Z5805 u107 107),Z2196,Z2196⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7082,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3530,Z7326,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 Z881 26),Z4416,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1739,Z5256,Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3737,(R Z7568 u28 28),(R u71 Z326 71)⟩,⟨Z1088,(R Z4603 u107 107),Z1088,Z1088⟩,⟨(R Z1868 u116 116),Z5501,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6849,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4056,Z7803,(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 Z1276 121),Z4958,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1996 7),(R Z5673 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z6975,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4206,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R (R Z5118 u84 84) u107 107),Z1574,Z1574⟩,⟨(R u12 Z2251 12),Z5845,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,Z7147,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,Z7203,(R u1 Z13 1)⟩,⟨(R u12 Z770 12),Z4324,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u127 Z1598 127),(R (R Z5157 u84 84) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6219,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3594,(R Z7408 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4471,Z961,Z961⟩,⟨Z1787,Z5303,Z1787,Z1787⟩,⟨Z2605,Z6780,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z362 71),Z3801,Z7622,(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z4644,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1908,Z5559,Z1908,Z1908⟩,⟨(R Z2770 u125 125),Z6887,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z615,Z4104,Z615,Z615⟩,⟨Z1373,Z5006,Z1373,Z1373⟩,⟨Z2069,(R Z5717 u107 107),Z2069,Z2069⟩,⟨(R u121 Z3046 121),(R Z7043 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,Z7244,(R u65 Z30 65)⟩,⟨(R Z805 u76 76),Z4354,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1652,(R Z5181 u84 84),Z1652,Z1652⟩,⟨(R Z2425 u63 63),Z6719,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z288,Z3635,(R Z7465 u111 111),Z288⟩,⟨(R Z991 u28 28),(R Z4518 u107 107),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1822,Z5446,Z1822,Z1822⟩,⟨Z2652,Z6806,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R Z7696 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z4676,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1945,Z5594,Z1945,Z1945⟩,⟨(R u126 Z2815 126),Z6906,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z647,(R Z4147 u84 84),Z647,Z647⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5052,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5748,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7068,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7295,(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4396,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5239,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2480 u64 64),Z6741,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z3675,(R Z7502 u28 28),(R u7 Z312 7)⟩,⟨Z1064,Z4547,Z1064,Z1064⟩,⟨Z1846,Z5482,Z1846,Z1846⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6830,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u106 Z484 106),Z3878,(R Z7750 u28 28),(R u106 Z484 106)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4910 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z1974 u110 110),Z5632,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2874 u120 120),Z6938,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4175 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1490,(R Z5094 u84 84),Z1490,Z1490⟩,⟨Z2206,Z5818,Z2206,Z2206⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7097 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3545,Z7338,(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4424,Z909,Z909⟩,⟨Z1744,Z5266,Z1744,Z1744⟩,⟨Z2530,Z6758,Z2530,Z2530⟩⟩,⟨⟨(R u71 Z330 71),Z3750,Z7579,(R u71 Z330 71)⟩,⟨(R Z1098 u30 30),(R Z4613 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1873,Z5519,Z1873,Z1873⟩,⟨Z2738,Z6858,Z2738,Z2738⟩⟩,⟨⟨(R u12 Z550 12),Z4067,Z7823,(R u12 Z550 12)⟩,⟨(R Z1282 u90 90),Z4964,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u71 Z2013 71),(R Z5678 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6982 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z719 7),Z4224,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),(R Z5122 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2261 12),Z5858,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,Z7158,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,Z7208,(R u1 Z18 1)⟩,⟨(R u12 Z775 12),(R Z4334 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5163 u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6331,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3609,Z7418,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),Z4484,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,Z5425,Z1791,Z1791⟩,⟨(R Z2611 u122 122),Z6786,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3808,Z7637,(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z4652,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1920,Z5564,Z1920,Z1920⟩,⟨(R u62 Z2777 62),(R Z6891 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z623,Z4115,Z623,Z623⟩,⟨Z1378,(R Z5024 u107 107),Z1378,Z1378⟩,⟨Z2078,(R Z5723 u107 107),Z2078,Z2078⟩,⟨(R u121 Z3059 121),Z7048,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z7251 u28 28),(R u65 Z34 65)⟩,⟨(R Z809 u76 76),Z4364,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1656 u94 94),Z5209,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2456,Z6723,Z2456,Z2456⟩⟩,⟨⟨Z292,Z3645,(R Z7471 u111 111),Z292⟩,⟨Z1032,Z4524,Z1032,Z1032⟩,⟨(R u52 Z1826 52),(R Z5455 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2658,Z6810,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z3859,Z7708,(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z4687,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1951,Z5601,Z1951,Z1951⟩,⟨Z2825,Z6911,Z2825,Z2825⟩⟩,⟨⟨Z653,(R (R Z4156 u84 84) u107 107),Z653,Z653⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5061 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u106 Z2166 106),(R Z5792 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7072 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7302,(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4402,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5245,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,(R Z6745 u111 111),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z317 7),Z3690,Z7515,(R u7 Z317 7)⟩,⟨Z1073,(R Z4592 u107 107),Z1073,Z1073⟩,⟨Z1853,Z5488,Z1853,Z1853⟩,⟨(R u52 Z2676 52),Z6834,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u12 Z497 12),Z3923,(R Z7755 u28 28),(R u12 Z497 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4915 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6948,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨Z689,(R Z4184 u84 84),Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5100 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2210,Z5824,Z2210,Z2210⟩,⟨(R u126 Z3306 126),(R Z7108 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3564,Z7347,(R u12 Z158 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z4439,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1751,(R Z5280 u107 107),Z1751,Z1751⟩,⟨(R u121 Z2542 121),Z6763,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z334,Z3756,(R Z7589 u28 28),Z334⟩,⟨Z1103,Z4623,Z1103,Z1103⟩,⟨Z1885,Z5525,Z1885,Z1885⟩,⟨Z2744,Z6865,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z557 12),Z4076,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4983,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2030,Z5683,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z6995 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4232,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1583 127),(R Z5130 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u106 Z2282 106),(R Z5991 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z7220,(R u65 Z22 65)⟩,⟨Z782,Z4340,Z782,Z782⟩,⟨Z1637,(R Z5168 u84 84),Z1637,Z1637⟩,⟨(R u62 Z2362 62),(R Z6495 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z265,Z3614,(R Z7434 u28 28),Z265⟩,⟨(R u52 Z974 52),Z4491,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1814,(R Z5434 u107 107),Z1814,Z1814⟩,⟨(R u52 Z2619 52),(R Z6790 u111 111),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3824,Z7672,(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z4658,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6895,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z629,(R Z4130 u84 84),Z629,Z629⟩,⟨Z1387,Z5034,Z1387,Z1387⟩,⟨(R Z2082 u120 120),Z5732,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3107,Z7054,Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7265,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6731,Z2463,Z2463⟩⟩,⟨⟨Z296,Z3661,(R Z7483 u111 111),Z296⟩,⟨Z1046,Z4531,Z1046,Z1046⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨(R Z2662 u116 116),(R Z6815 u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z436,Z3864,(R Z7734 u28 28),Z436⟩,⟨(R u56 Z1195 56),Z4703,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1957,(R Z5619 u107 107),Z1957,Z1957⟩,⟨(R u56 Z2832 56),Z6920,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z665,(R Z4163 u84 84),Z665,Z665⟩,⟨Z1464,(R Z5066 u84 84),Z1464,Z1464⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5798 u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u127 Z3246 127),Z7076,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R Z7310 u28 28),(R u65 Z70 65)⟩,⟨(R u26 Z873 26),Z4407,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1734 u42 42),Z5251,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6750,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z321 71),Z3718,(R Z7526 u28 28),(R u71 Z321 71)⟩,⟨Z1077,(R Z4598 u107 107),Z1077,Z1077⟩,⟨Z1862,Z5494,Z1862,Z1862⟩,⟨(R u52 Z2680 52),(R Z6842 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z531,Z3967,(R (R Z7763 u28 28) u111 111),Z531⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4931,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u7 Z1990 7),Z5656,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z6964,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4199,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1555,(R Z5109 u84 84),Z1555,Z1555⟩,⟨Z2247,Z5833,Z2247,Z2247⟩,⟨Z3320,(R Z7128 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3570,(R Z7358 u28 28),(R Z189 u76 76)⟩,⟨Z926,Z4448,Z926,Z926⟩,⟨(R u106 Z1755 106),Z5288,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2550 121),Z6767,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3761,(R Z7593 u28 28),(R u7 Z338 7)⟩,⟨Z1112,Z4627,Z1112,Z1112⟩,⟨Z1895,Z5530,Z1895,Z1895⟩,⟨Z2755,(R Z6871 u111 111),Z2755,Z2755⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4088 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1358,Z4989,Z1358,Z1358⟩,⟨(R u56 Z2042 56),Z5689,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z7018,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),Z4246,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1588 127),(R Z5134 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2304,Z6103,Z2304,Z2304⟩,⟨Z3359,Z7189,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7198,(R u1 Z7 1)⟩,⟨(R u12 Z765 12),Z4316,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u127 Z1594 127),(R Z5143 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2319,(R Z6195 u28 28),Z2319,Z2319⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3589,(R Z7401 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,Z4462,Z942,Z942⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R Z2585 u58 58),Z6773,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3778,Z7613,(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z4641,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1902,(R Z5553 u107 107),Z1902,Z1902⟩,⟨(R Z2766 u125 125),Z6884,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z602,Z4099,Z602,Z602⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨Z2058,Z5698,Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z7040,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,Z7233,(R u65 Z27 65)⟩,⟨Z799,Z4350,Z799,Z799⟩,⟨Z1649,(R Z5176 u84 84),Z1649,Z1649⟩,⟨Z2408,Z6713,Z2408,Z2408⟩⟩,⟨⟨Z270,Z3619,(R (R Z7450 u28 28) u111 111),Z270⟩,⟨(R u52 Z983 52),Z4506,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1819,Z5441,Z1819,Z1819⟩,⟨Z2632,Z6798,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z396 1),Z3831,(R Z7691 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),Z4667,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6902,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z641,(R Z4140 u84 84),Z641,Z641⟩,⟨Z1392,Z5043,Z1392,Z1392⟩,⟨(R u57 Z2102 57),Z5741,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7062,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7278,(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4390,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z6736,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3670,Z7495,(R u7 Z305 7)⟩,⟨Z1056,Z4540,Z1056,Z1056⟩,⟨(R u52 Z1837 52),(R Z5477 u107 107),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2668 52),Z6823,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z3875,(R Z7743 u28 28),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1210,(R Z4904 u84 84),Z1210,Z1210⟩,⟨Z1969,Z5626,Z1969,Z1969⟩,⟨(R u127 Z2866 127),Z6927,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4170 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1484,(R Z5090 u84 84),Z1484,Z1484⟩,⟨Z2198,(R Z5809 u107 107),Z2198,Z2198⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7083,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3531,Z7332,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 Z882 26),Z4421,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u106 Z1740 106),Z5260,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2518 57),Z6755,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3738,Z7571,(R u71 Z327 71)⟩,⟨Z1089,(R Z4604 u107 107),Z1089,Z1089⟩,⟨(R Z1869 u116 116),Z5504,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2719,Z6850,Z2719,Z2719⟩⟩,⟨⟨(R Z545 u107 107),Z4062,(R Z7809 u111 111),(R Z545 u107 107)⟩,⟨(R u121 Z1277 121),Z4959,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1997 7),(R Z5674 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4211,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1576 u63 63),(R Z5119 u84 84),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u12 Z2252 12),Z5848,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3326,Z7152,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,Z7204,(R u1 Z14 1)⟩,⟨(R u12 Z771 12),Z4326,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1600,(R (R Z5158 u84 84) u107 107),Z1600,Z1600⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6231,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3595,Z7412,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z4478 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨(R (R Z2607 u116 116) u122 122),Z6782,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3803,(R Z7633 u28 28),(R u71 Z363 71)⟩,⟨Z1129,Z4649,Z1129,Z1129⟩,⟨Z1911,Z5560,Z1911,Z1911⟩,⟨(R Z2771 u125 125),Z6888,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,⟨Z1375,Z5010,Z1375,Z1375⟩,⟨Z2071,(R Z5718 u107 107),Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z7044,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,(R Z7248 u28 28),(R u65 Z31 65)⟩,⟨(R Z806 u76 76),Z4356,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1653 u94 94),(R Z5183 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2426 u63 63),Z6720,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z289,Z3641,Z7468,Z289⟩,⟨Z1023,(R Z4519 u107 107),Z1023,Z1023⟩,⟨Z1823,Z5447,Z1823,Z1823⟩,⟨Z2655,Z6807,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z421 65),Z3837,Z7698,(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z4679,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1948,Z5596,Z1948,Z1948⟩,⟨(R u126 Z2816 126),(R Z6907 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z649,(R Z4148 u84 84),Z649,Z649⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5058 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z5789 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z7069,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7299,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4398,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5240,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,Z6742,Z2497,Z2497⟩⟩,⟨⟨(R u7 Z314 7),Z3677,Z7506,(R u7 Z314 7)⟩,⟨Z1067,Z4548,Z1067,Z1067⟩,⟨Z1848,Z5483,Z1848,Z1848⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6831,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z3879,(R (R Z7751 u28 28) u111 111),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4912 u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z1975 u110 110),Z5634,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6939,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z679,(R Z4176 u84 84),Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5095 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2207,Z5819,Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7100,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3547,(R Z7340 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4427,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1746 106),(R Z5277 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2535 121),Z6759,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3752,Z7581,(R u71 Z331 71)⟩,⟨(R Z1100 u30 30),(R Z4614 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1876,Z5521,Z1876,Z1876⟩,⟨Z2740,(R Z6860 u111 111),Z2740,Z2740⟩⟩,⟨⟨(R u12 Z551 12),Z4068,(R Z7824 u111 111),(R u12 Z551 12)⟩,⟨(R u26 Z1296 26),Z4967,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u71 Z2016 71),Z5680,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6986,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4227,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R Z5125 u84 84),Z1580,Z1580⟩,⟨(R u12 Z2262 12),Z5864,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3335,Z7163,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,Z7210,(R u65 Z19 65)⟩,⟨(R u12 Z776 12),(R Z4336 u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5165 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z6335,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨Z247,Z3610,(R Z7420 u111 111),Z247⟩,⟨Z969,Z4486,Z969,Z969⟩,⟨Z1794,Z5429,Z1794,Z1794⟩,⟨(R (R Z2612 u116 116) u122 122),Z6787,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3809,(R Z7646 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z4654,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1921,Z5570,Z1921,Z1921⟩,⟨(R u62 Z2780 62),Z6892,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z625,Z4116,Z625,Z625⟩,⟨Z1379,(R Z5027 u107 107),Z1379,Z1379⟩,⟨(R Z2079 u120 120),Z5725,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,Z7049,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7252 u28 28),Z35⟩,⟨(R Z810 u76 76),Z4370,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1658 u94 94),Z5210,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2458,Z6724,Z2458,Z2458⟩⟩,⟨⟨Z293,Z3647,Z7474,Z293⟩,⟨Z1038,Z4527,Z1038,Z1038⟩,⟨Z1827,Z5456,Z1827,Z1827⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z428 65),Z3860,Z7713,(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z4688,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1953,Z5606,Z1953,Z1953⟩,⟨(R u56 Z2826 56),Z6912,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z654,(R Z4158 u84 84),Z654,Z654⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5062 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u106 Z2171 106),(R Z5794 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3201 126),Z7073,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7303,(R u65 Z67 65)⟩,⟨Z859,Z4403,Z859,Z859⟩,⟨Z1706,Z5247,Z1706,Z1706⟩,⟨(R (R Z2501 u110 110) u111 111),Z6747,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z318 71),Z3691,Z7516,(R u71 Z318 71)⟩,⟨Z1074,(R Z4594 u107 107),Z1074,Z1074⟩,⟨Z1855,Z5489,Z1855,Z1855⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6835,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u12 Z500 12),(R Z3939 u107 107),(R Z7759 u28 28),(R u12 Z500 12)⟩,⟨Z1235,(R Z4916 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1984 7),Z5645,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z6949 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R Z700 u110 110),Z4194,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1499 u125 125),(R Z5103 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2212,Z5826,Z2212,Z2212⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3566,(R Z7353 u28 28),(R u12 Z161 12)⟩,⟨(R Z915 u90 90),Z4443,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1752 106),(R Z5283 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2544 121),Z6764,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3757,(R Z7590 u28 28),(R u7 Z335 7)⟩,⟨Z1105,Z4624,Z1105,Z1105⟩,⟨Z1888,Z5526,Z1888,Z1888⟩,⟨Z2748,(R Z6866 u111 111),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z559 12),Z4079,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4985,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2036 56),Z5685,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2962 121),(R Z6996 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4235,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R Z5131 u84 84),Z1584,Z1584⟩,⟨Z2285,Z6011,Z2285,Z2285⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,Z7222,(R u65 Z23 65)⟩,⟨Z787,Z4343,Z787,Z787⟩,⟨Z1638,(R Z5170 u84 84),Z1638,Z1638⟩,⟨(R u62 Z2364 62),(R Z6543 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z266,Z3615,(R Z7445 u28 28),Z266⟩,⟨Z976,Z4494,Z976,Z976⟩,⟨(R Z1815 u107 107),Z5435,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u52 Z2620 52),Z6793,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z386,Z3825,Z7673,Z386⟩,⟨(R u7 Z1146 7),Z4659,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,Z5582,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6896,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z631,(R Z4132 u84 84),Z631,Z631⟩,⟨Z1388,Z5036,Z1388,Z1388⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨Z3116,Z7055,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3469,Z7266,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5217,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2467,Z6732,Z2467,Z2467⟩⟩,⟨⟨Z297,Z3663,Z7489,Z297⟩,⟨Z1047,Z4532,Z1047,Z1047⟩,⟨Z1833,(R Z5473 u107 107),Z1833,Z1833⟩,⟨(R Z2663 u116 116),Z6817,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z440,Z3866,(R Z7736 u28 28),Z440⟩,⟨(R u56 Z1197 56),Z4704,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1960,(R Z5620 u107 107),Z1960,Z1960⟩,⟨(R Z2851 u63 63),(R Z6922 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z667,(R Z4164 u84 84),Z667,Z667⟩,⟨(R Z1469 u30 30),(R Z5067 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5800 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 Z3255 127),Z7077,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7320,(R u65 Z71 65)⟩,⟨(R u26 Z875 26),Z4408,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1735,Z5252,Z1735,Z1735⟩,⟨(R Z2506 u110 110),Z6751,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 Z322 71),Z3719,Z7541,(R u71 Z322 71)⟩,⟨Z1079,(R Z4599 u107 107),Z1079,Z1079⟩,⟨(R Z1865 u116 116),Z5495,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2682 52),(R Z6843 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4051 u84 84),Z7798,(R Z540 u76 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4935,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u7 Z1992 7),Z5657,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6965,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4200,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1556,(R Z5111 u84 84),Z1556,Z1556⟩,⟨Z2248,Z5838,Z2248,Z2248⟩,⟨Z3321,(R Z7131 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3572,Z7372,(R Z190 u84 84)⟩,⟨Z935,Z4450,Z935,Z935⟩,⟨(R u106 Z1756 106),Z5290,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u121 Z2551 121),(R Z6769 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3762,(R (R Z7594 u28 28) u111 111),(R u7 Z339 7)⟩,⟨Z1114,Z4628,Z1114,Z1114⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨Z2757,Z6874,Z2757,Z2757⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4091,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1363 u28 28),Z4991,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 Z2044 56),Z5691,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3020 57),(R Z7024 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4247,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1589 127),(R Z5136 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2310,Z6107,Z2310,Z2310⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R Z7199 u111 111),(R u1 Z11 1)⟩,⟨Z768,Z4318,Z768,Z768⟩,⟨(R u127 Z1595 127),(R Z5144 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2320,Z6199,Z2320,Z2320⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3591,Z7403,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4463,Z943,Z943⟩,⟨Z1773,Z5299,Z1773,Z1773⟩,⟨Z2592,Z6774,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z344 7),Z3780,Z7614,(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),Z4642,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1903,(R Z5554 u107 107),Z1903,Z1903⟩,⟨(R Z2767 u125 125),Z6885,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z605,Z4100,Z605,Z605⟩,⟨Z1370,Z4998,Z1370,Z1370⟩,⟨Z2061,Z5700,Z2061,Z2061⟩,⟨(R u57 Z3034 57),Z7041,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R Z7238 u28 28),(R u65 Z28 65)⟩,⟨Z800,Z4351,Z800,Z800⟩,⟨Z1650,(R Z5178 u84 84),Z1650,Z1650⟩,⟨Z2412,Z6717,Z2412,Z2412⟩⟩,⟨⟨Z271,Z3620,Z7461,Z271⟩,⟨(R u52 Z986 52),Z4507,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1820,Z5443,Z1820,Z1820⟩,⟨Z2633,Z6799,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z398 1),Z3832,(R Z7692 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z4668,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1937,Z5592,Z1937,Z1937⟩,⟨(R u126 Z2806 126),Z6903,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z644,(R Z4142 u84 84),Z644,Z644⟩,⟨Z1393,Z5045,Z1393,Z1393⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5743,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7064,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7283,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4391,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5235,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2478 u64 64),Z6737,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3671,Z7496,(R u7 Z306 7)⟩,⟨Z1058,Z4545,Z1058,Z1058⟩,⟨(R u52 Z1838 52),(R Z5479 u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2669 52),(R Z6826 u111 111),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z3876,(R Z7744 u28 28),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1222,(R Z4908 u84 84),Z1222,Z1222⟩,⟨(R Z1971 u110 110),Z5628,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 Z2868 127),Z6928,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4171 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1485,(R Z5091 u84 84),Z1485,Z1485⟩,⟨Z2200,(R Z5812 u107 107),Z2200,Z2200⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7084,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3533,(R Z7333 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,Z4422,Z887,Z887⟩,⟨Z1741,Z5261,Z1741,Z1741⟩,⟨(R u57 Z2524 57),Z6756,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3739,Z7577,(R u71 Z328 71)⟩,⟨Z1092,(R Z4606 u107 107),Z1092,Z1092⟩,⟨(R Z1870 u116 116),Z5509,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2729,Z6856,Z2729,Z2729⟩⟩,⟨⟨(R u12 Z547 12),Z4063,Z7819,(R u12 Z547 12)⟩,⟨(R u121 Z1279 121),Z4960,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2007 71),(R Z5675 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6977,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4218 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1577 u63 63),(R Z5120 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2259,Z5853,Z2259,Z2259⟩,⟨Z3327,Z7153,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R Z7205 u28 28),(R u1 Z15 1)⟩,⟨Z773,Z4327,Z773,Z773⟩,⟨Z1606,(R (R Z5159 u84 84) u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6271,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3596,(R Z7413 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z4480 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1789,Z5308,Z1789,Z1789⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6783 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3805,Z7634,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4650,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z5561,Z1914,Z1914⟩,⟨Z2772,Z6889,Z2772,Z2772⟩⟩,⟨⟨Z620,Z4108,Z620,Z620⟩,⟨Z1376,(R Z5021 u107 107),Z1376,Z1376⟩,⟨Z2074,(R Z5719 u107 107),Z2074,Z2074⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7046,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3449,(R Z7249 u28 28),(R u65 Z32 65)⟩,⟨(R Z807 u76 76),Z4362,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1654 u94 94),(R Z5185 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2427 u63 63),(R Z6721 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z290,Z3642,Z7469,Z290⟩,⟨Z1025,Z4522,Z1025,Z1025⟩,⟨(R u52 Z1824 52),Z5450,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2656,(R Z6808 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z422 65),Z3854,Z7699,(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z4680,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1949,(R Z5599 u107 107),Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z6909,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z651,(R (R Z4154 u84 84) u107 107),Z651,Z651⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5059 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2128 121),(R Z5790 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3182 62),Z7070,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,Z7300,(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4399,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z5241,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6743,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z315 7),Z3679,(R Z7512 u28 28),(R u7 Z315 7)⟩,⟨Z1070,(R Z4590 u107 107),Z1070,Z1070⟩,⟨Z1849,Z5484,Z1849,Z1849⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6832,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨Z493,Z3881,(R Z7753 u28 28),Z493⟩,⟨(R Z1232 u120 120),(R Z4913 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z1976 u110 110),Z5636,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6940,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z680,(R Z4182 u84 84),Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5096 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2208,Z5821,Z2208,Z2208⟩,⟨(R u126 Z3302 126),Z7101,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3548,(R Z7343 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4434 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1749 106),(R Z5278 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2538 121),Z6760,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3753,Z7583,(R u71 Z332 71)⟩,⟨(R Z1101 u30 30),(R Z4615 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1877,(R Z5523 u107 107),Z1877,Z1877⟩,⟨Z2741,Z6863,Z2741,Z2741⟩⟩,⟨⟨(R u12 Z553 12),Z4071,(R Z7827 u111 111),(R u12 Z553 12)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4977,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6993 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4228,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R Z5127 u84 84),Z1581,Z1581⟩,⟨(R u106 Z2279 106),Z5959,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3337,Z7166,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,Z7216,(R u65 Z20 65)⟩,⟨(R u12 Z777 12),Z4338,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5166 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 Z2356 62),Z6359,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨Z262,Z3611,Z7427,Z262⟩,⟨Z971,Z4487,Z971,Z971⟩,⟨Z1797,Z5431,Z1797,Z1797⟩,⟨Z2613,Z6788,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z368 71),Z3822,(R Z7648 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z4655,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨(R u62 Z2781 62),Z6893,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z626,(R Z4123 u84 84),Z626,Z626⟩,⟨Z1384,Z5029,Z1384,Z1384⟩,⟨(R Z2080 u120 120),Z5726,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u52 Z3079 52),(R Z7050 u111 111),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z7253 u28 28),(R u1 Z36 1)⟩,⟨Z811,Z4374,Z811,Z811⟩,⟨Z1659,(R Z5213 u107 107),Z1659,Z1659⟩,⟨Z2459,Z6725,Z2459,Z2459⟩⟩,⟨⟨Z294,Z3649,Z7479,Z294⟩,⟨Z1041,Z4528,Z1041,Z1041⟩,⟨(R u52 Z1828 52),Z5457,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2660 u116 116),Z6812,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,Z7714,(R u65 Z430 65)⟩,⟨Z1182,Z4695,Z1182,Z1182⟩,⟨Z1954,(R Z5617 u107 107),Z1954,Z1954⟩,⟨(R u56 Z2828 56),Z6918,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z657,(R Z4160 u84 84),Z657,Z657⟩,⟨Z1447,(R (R Z5064 u84 84) u107 107),Z1447,Z1447⟩,⟨(R u106 Z2177 106),(R Z5796 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z7074,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,Z7308,(R u65 Z68 65)⟩,⟨Z864,Z4404,Z864,Z864⟩,⟨Z1712,(R Z5249 u107 107),Z1712,Z1712⟩,⟨(R (R Z2502 u110 110) u111 111),Z6748,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z319 71),Z3696,Z7517,(R u71 Z319 71)⟩,⟨Z1075,(R Z4595 u107 107),Z1075,Z1075⟩,⟨Z1857,Z5490,Z1857,Z1857⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z6840 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u12 Z503 12),Z3955,(R (R Z7760 u28 28) u111 111),(R u12 Z503 12)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4919 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6959,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4196,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,(R Z5107 u84 84),Z1553,Z1553⟩,⟨Z2213,Z5828,Z2213,Z2213⟩,⟨Z3318,(R Z7118 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z164,Z3568,(R Z7356 u28 28),Z164⟩,⟨(R (R Z916 u84 84) u90 90),Z4446,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1753 106),Z5285,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2547 121),Z6765,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3758,(R Z7591 u28 28),(R u7 Z336 7)⟩,⟨Z1106,Z4625,Z1106,Z1106⟩,⟨Z1893,Z5527,Z1893,Z1893⟩,⟨Z2749,Z6868,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z561 12),Z4080,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z5687,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2963 121),(R Z6997 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4239,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5132 u84 84),Z1585,Z1585⟩,⟨(R (R Z2293 u76 76) u107 107),Z6031,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z7227,(R u65 Z24 65)⟩,⟨Z788,Z4344,Z788,Z788⟩,⟨Z1639,(R Z5172 u84 84),Z1639,Z1639⟩,⟨(R u62 Z2368 62),(R Z6551 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z267,Z3616,(R Z7446 u28 28),Z267⟩,⟨(R u52 Z977 52),Z4495,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1816 u107 107),Z5436,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u52 Z2623 52),Z6794,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z387,Z3827,Z7674,Z387⟩,⟨(R u7 Z1148 7),Z4660,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1926,Z5587,Z1926,Z1926⟩,⟨(R u62 Z2789 62),Z6897,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z632,(R Z4136 u84 84),Z632,Z632⟩,⟨Z1389,Z5037,Z1389,Z1389⟩,⟨(R u57 Z2095 57),Z5736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7058 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3470,Z7267,(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R Z4386 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),Z5218,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2469,Z6733,Z2469,Z2469⟩⟩,⟨⟨Z298,Z3665,Z7490,Z298⟩,⟨Z1049,Z4535,Z1049,Z1049⟩,⟨(R u52 Z1834 52),(R Z5474 u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2664 u116 116),Z6818,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z3868,(R Z7737 u28 28),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u56 Z1200 56),Z4714,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1962,(R Z5621 u107 107),Z1962,Z1962⟩,⟨(R u127 Z2862 127),Z6924,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z670,(R Z4166 u84 84),Z670,Z670⟩,⟨(R Z1470 u30 30),(R Z5068 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5802 u107 107),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7078,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R Z7322 u28 28),Z88⟩,⟨Z877,Z4414,Z877,Z877⟩,⟨(R Z1736 u42 42),Z5253,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2507,Z6752,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z3733,(R Z7558 u111 111),(R u71 Z324 71)⟩,⟨Z1082,(R Z4600 u107 107),Z1082,Z1082⟩,⟨Z1866,Z5497,Z1866,Z1866⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6844 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4052 u84 84),Z7799,(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1248 57),Z4954,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1993 7),Z5659,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6971,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z705,Z4203,Z705,Z705⟩,⟨Z1558,(R Z5113 u84 84),Z1558,Z1558⟩,⟨(R u12 Z2249 12),Z5839,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,(R Z7132 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3574,Z7377,(R (R Z191 u76 76) u84 84)⟩,⟨Z938,Z4451,Z938,Z938⟩,⟨Z1757,Z5292,Z1757,Z1757⟩,⟨Z2556,Z6770,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z340 7),Z3763,(R Z7596 u28 28),(R u7 Z340 7)⟩,⟨Z1118,Z4630,Z1118,Z1118⟩,⟨Z1898,Z5535,Z1898,Z1898⟩,⟨Z2758,(R Z6875 u111 111),Z2758,Z2758⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4092,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1364 u28 28),(R Z4993 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u56 Z2047 56),Z5693,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3021 57),Z7037,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4248,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1590,(R Z5140 u84 84),Z1590,Z1590⟩,⟨Z2313,(R Z6131 u28 28),Z2313,Z2313⟩,⟨Z3373,(R Z7192 u28 28),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41183 ok41183)
