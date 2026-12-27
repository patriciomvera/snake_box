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
private def s28368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 1053968763756265483) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 693635712783958036) (lf 15772475619) (lf 15772475619))) (node (node (lf 1138699) (lf 136348502523915) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 94563771711528) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416009) (lf 101166881923120) (lf 5436416009) (lf 5436416009)) (node (lf 130857656139978) (lf 101165136855062) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 7674566185375712411656) (lf 6375989319) (lf 6375989319)) (node (lf 136905708208312) (lf 7674638258362913259556) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85232590831888008332066826) (lf 109960491614280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513974) (lf 9150449853951027707962) (lf 16644513974) (lf 16644513974)) (node (lf 8120901719) (lf 7010429357724455305228) (lf 8120901719) (lf 8120901719)) (lf 3178785))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 9150639015030982262860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913024071) (lf 828753600833699860) (lf 6913024071) (lf 6913024071))) (node (node (lf 81000833945388945089052676) (lf 85767678558219) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 1026922976333217832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972891882211819656) (lf 7453115184498247565320) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503516619794991923246) (lf 7305658335394219212826) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 900819990360948790) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 9150503889449974857772) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 7453232278088559411208) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 891813892429758502) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 9150593969139103825978) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357961290) (lf 6272586616372495335436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 6778331173) (lf 8633941003393546321948) (lf 6778331173) (lf 6778331173)) (node (lf 8412634141899923931268) (lf 8634103167064992415834) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 7674755343157132083220) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385035) (lf 94560953106443) (lf 385035) (lf 385035)) (node (lf 59926672416781) (lf 1053952271081603112) (lf 59926672416781) (lf 59926672416781)) (node (lf 129207314800843) (lf 6051207670890045292552) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 7305658338692754096160) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 900822189115768890) (lf 1237015) (lf 1237015)) (node (lf 169328146415636) (lf 7379562420672666271798) (lf 169328146415636) (lf 169328146415636)) (node (lf 6107586627) (lf 855785093397463048) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 855785096081817648) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 125353386082390) (lf 10537361549) (lf 10537361549)) (node (lf 11732417495893935505438) (lf 1035933474257289280) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001999) (lf 828753600296828940) (lf 53332690001999) (lf 53332690001999)) (lf 3522871))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 8265123215508996046876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 101164197568520) (lf 1646665) (lf 1646665)) (node (lf 991305) (lf 6493992586751244533782) (lf 991305) (lf 991305))) (node (node (lf 1695879) (lf 123154362794024) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1053962166686400552) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 6493947543058389352456) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 891800693458386976) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972877321) (lf 105562176667712) (lf 5972877321) (lf 5972877321)) (node (lf 135802102669463) (lf 1035927976699150390) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 891787499318853640) (lf 52232775720983) (lf 52232775720983)) (node (lf 3408153) (lf 972888582535184458) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 1117012562409111563) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 1008916274136924232) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944727638820388896) (lf 6272568606372032331796) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 1117021358502264843) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 1026932871938097228) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 6493974571253223391252) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 774704907143184412) (lf 614411) (lf 614411)) (node (lf 10920688686960707141640) (lf 1035922479140667432) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 110514274869385) (lf 12349038686) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 7969885235038023893014) (lf 893035) (lf 893035))) (node (node (lf 10805715081) (lf 1008900880973791243) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 6272631650169745866760) (lf 14027448519) (lf 14027448519)) (node (lf 1007725) (lf 7674728330355460833316) (lf 1007725) (lf 1007725))) (node (node (lf 120407194837147) (lf 1008916277022687304) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 8265042167208377647162) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 7674512144379207122956) (lf 8120901705) (lf 8120901705)) (lf 3178789))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 7527091322972686172188) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 1117012562409111638) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 828755799856988180) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552868493) (lf 981870490002604060) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 105558888153128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 6124985639985762959368) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943791) (lf 7453250302382673575962) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 981884780365135883) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 9150566939844758159404) (lf 483379) (lf 483379)) (node (lf 114912724066449) (lf 6494019600652427411464) (lf 114912724066449) (lf 114912724066449)) (node (lf 3285391) (lf 101166210596902) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 1035940071326973963) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581229) (lf 9150639005135377612858) (lf 1581229) (lf 1581229)) (node (lf 14698561738) (lf 7305604284502109274124) (lf 14698561738) (lf 14698561738)) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 8043681221830785957916) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 9150639022727563657306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016421) (lf 6272586621870053474326) (lf 8121016421) (lf 8121016421))) (node (node (lf 647215) (lf 102263909990440) (lf 647215) (lf 647215)) (node (lf 11068532857727317475340) (lf 1026932871938015272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8634058123378647646346) (lf 828744803935240200) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 828759099197227040) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 102263910219834) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 900819986804178998) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 936849886690279432) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453))) (node (node (lf 10537312397) (lf 126453166162006) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 8634058116775067467840) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 828755799320117260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 8486511165991677591580) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 101165002874900) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7305658333195195957270) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 125351036780555) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1053965465221333032) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 7305604282303086018568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040055) (lf 6272640672762163413028) (lf 2040055) (lf 2040055))) (node (node (lf 5972959241) (lf 981890281211904064) (lf 5972959241) (lf 5972959241)) (node (lf 135802505322663) (lf 9150566945342316298294) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 909801897828368392) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162395) (lf 7674737355146901635140) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 1026943867054456843) (lf 10671579287) (lf 10671579287)) (node (lf 12953575585) (lf 1117002666804428872) (lf 12953575585) (lf 12953575585)) (node (lf 15101264032) (lf 7305586274501646270484) (lf 15101264032) (lf 15101264032)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 900805692213231644) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235342531) (lf 9150566957436944203852) (lf 15235342531) (lf 15235342531)) (node (lf 13134568224772871192612) (lf 7305631310497920057364) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1663115) (lf 837755301926486044) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 981884780365135912) (lf 32438613270563) (lf 32438613270563)) (node (lf 119311039013061) (lf 5903588682303826657288) (lf 119311039013061) (lf 119311039013061)) (node (lf 893029) (lf 7305631313796454940698) (lf 893029) (lf 893029))) (node (node (lf 14027071633) (lf 1116987273641295879) (lf 14027071633) (lf 14027071633)) (node (lf 4362477609) (lf 8043681230626878980140) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439)) (node (lf 16577847487) (lf 8781415882289246978086) (lf 16577847487) (lf 16577847487))) (node (node (lf 120409073901723) (lf 1035937872303685643) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751532957843482) (lf 9150485882748046737466) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930377) (lf 5682272791614206427148) (lf 136904298930377) (lf 136904298930377)) (lf 3227943))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 8486322014807327686684) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 1035953265466703958) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 936849887495585812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 1035933474257109032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 7010429355525432049672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909393) (lf 7010555466210603302938) (lf 909393) (lf 909393))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8634103141776224976940) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 7453250292487068925960) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 8781541983078813581350) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 1117004866834595916) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 828750301761896460) (lf 120410617757850) (lf 120410617757850)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 8633977032190565351452) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 9150621011627589025888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843849) (lf 6493974572352735019030) (lf 843849) (lf 843849))) (node (node (lf 1302673) (lf 109960223064104) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 119852807929896) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921869) (lf 7453160220494521352200) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 972878685319921696) (lf 2023603) (lf 2023603))) (node (node (lf 100065692762246) (lf 1035930175722176523) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437512780695877238806) (lf 8633977046484216512566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564352149) (lf 7453340364479616499720) (lf 14564352149) (lf 14564352149)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 8634103152771341254720) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 891813890684928012) (lf 53332690018385) (lf 53332690018385)) (lf 3244351))) (node (node (node (lf 2751602697) (lf 3506557) (lf 2751602697) (lf 2751602697)) (node (lf 1035927981531652230) (lf 9150611967044938924060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286983) (lf 855766400827375638) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133265261609034) (lf 7010555464011580047382) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473613) (lf 126453166161960) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 693629115714191368) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 7453232293481722200100) (lf 2023607) (lf 2023607))) (node (node (lf 1261056276323008520) (lf 1035933476472012864) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 5534689831825006821388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 8781560015069509140550) (lf 3293467) (lf 3293467))) (node (node (lf 2214830097) (lf 1117015861950873696) (lf 2214830097) (lf 2214830097)) (node (lf 12953526449) (lf 8634058121173113978952) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 5903651739295679725588) (lf 7181475939) (lf 7181475939)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 1008892084880736284) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613893) (lf 8634103159368411021388) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 720657310548230164) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42333143932933) (lf 900805696709787676) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831861283) (lf 1116992771199516712) (lf 58827831861283) (lf 58827831861283)) (node (lf 972891882211819716) (lf 6493884492663606050824) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693613) (lf 6493992588950267789338) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 837769590141796363) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 8633977040986658373676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448841) (lf 828753600028393480) (lf 5436448841) (lf 5436448841)) (node (lf 1949886) (lf 7453277330577507614758) (lf 1949886) (lf 1949886))) (node (node (lf 8043618172539944263818) (lf 1117002666804314123) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550758555) (lf 1035930175722405946) (lf 12550758555) (lf 12550758555)) (node (lf 51133398212635) (lf 6493929530858903093260) (lf 51133398212635) (lf 51133398212635)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 1117021358502264918) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 7453376399873705295892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 1053928084040663068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 981894675969933352) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 7969660047360073564168) (lf 129206509478091) (lf 129206509478091)) (node (lf 892977) (lf 828752502127362080) (lf 892977) (lf 892977))) (node (node (lf 172037) (lf 1116992772475125814) (lf 172037) (lf 172037)) (node (lf 837769598262853778) (lf 9150638997438796218412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229187940496) (lf 7305703361494888349704) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178761) (lf 7305703380186586021930) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 119856096297046) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 9150485886046581620800) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 7969714092754625363980) (lf 6510321741) (lf 6510321741)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 981870486714236956) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 9150639028225121796196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991333) (lf 7969714098252183502870) (lf 991333) (lf 991333))) (node (node (lf 1433739) (lf 5771689995) (lf 1433739) (lf 1433739)) (node (lf 11879686285) (lf 136347495612456) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114947140) (lf 5903651732698609958920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135255098540210) (lf 882793494203629600) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675913) (lf 1116994970222805003) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 14497235092) (lf 882780300064096264) (lf 14497235092) (lf 14497235092)) (node (lf 3211543) (lf 936857586492899398) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1026940571136852058) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 918844280918343752) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738600517712) (lf 909804096851623948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425))) (node (node (node (lf 900799099506311300) (lf 105562176487435) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2751782949) (lf 837764092583575592) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 936836691678330912) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 891813891356016662) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 136348770959400) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 8412535047308448284716) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 7010483398720960593928) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 828759099465662500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738724379) (lf 1116998268757737483) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 9150620988537844842550) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 6124985642184786214924) (lf 66526963769431) (lf 66526963769431)) (lf 3440925)) (node (node (lf 53330676293661) (lf 1035953267949748324) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194036617376) (lf 8634085142770878251080) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504023779) (lf 828747003763834900) (lf 15504023779) (lf 15504023779)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 1117019160485757030) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 8634112164368642523208) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 6051252713483388846100) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 85764591550475) (lf 106507) (lf 106507)) (node (lf 3288670245) (lf 981879282806915112) (lf 3288670245) (lf 3288670245)) (node (lf 5973286921) (lf 104465953677374) (lf 5973286921) (lf 5973286921)) (node (lf 130857656139946) (lf 7305793441184017317910) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715085) (lf 900814492802809900) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 7379562415175108132908) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 7969714090555602108424) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 882806693040783396) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897477251082) (lf 981894678989979720) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136352328261814) (lf 7527172404258653405242) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 7231790286609372577804) (lf 66526963769417) (lf 66526963769417)) (lf 3211553))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 8412490002516081475612) (lf 3422871587) (lf 3422871587)) (node (lf 11953940561512800755716) (lf 1008926169741606998) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449927751) (lf 7305658332095684329492) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 85771235803164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1053944574500093992) (lf 129204227498147) (lf 129204227498147)) (node (lf 972891882211803272) (lf 5534689829625983565832) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040943847) (lf 7453232287984164061210) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161191059) (lf 100064618528822) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 1026915279752052780) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 7674593206973476683784) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 1026932871938015239) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581243) (lf 8634103149472806371386) (lf 1581243) (lf 1581243)) (node (lf 104576584825608357357961242) (lf 828747003226963980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 3020201989) (lf 9150449837458353291292) (lf 3020201989) (lf 3020201989)) (node (lf 1630279) (lf 9150612001129799385178) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 7969930269934786052116) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385031) (lf 94567328481320) (lf 385031) (lf 385031)) (node (lf 59926403915789) (lf 1117002666804314152) (lf 59926403915789) (lf 59926403915789)) (node (lf 129207314768067) (lf 6124994647185017716744) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007699) (lf 7674593220167616217120) (lf 1007699) (lf 1007699))) (node (node (lf 2080563219) (lf 900822189384204346) (lf 2080563219) (lf 2080563219)) (node (lf 20669825044) (lf 864791189785149494) (lf 20669825044) (lf 20669825044)) (node (lf 6107586579) (lf 882806691161735176) (lf 6107586579) (lf 6107586579)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 125353654517846) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893667069982) (lf 1116998268757917760) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001951) (lf 7305658327697637818380) (lf 53332690001951) (lf 53332690001951)) (lf 3359035))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 8412697168098940895260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 666609718919331852) (lf 44535120453701) (lf 44535120453701)) (node (lf 991273) (lf 7231862349700968775702) (lf 991273) (lf 991273))) (node (node (lf 1433759) (lf 123151745089547) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 828747002958528520) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 7674755349754201849888) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214764553) (lf 105558888153099) (lf 2214764553) (lf 2214764553)) (node (lf 105015642841255) (lf 1116992771199778870) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 8781541966586139164680) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424537) (lf 972891881070067792) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 1026930672914841672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622460577) (lf 6493929535256949604372) (lf 123709622460577) (lf 123709622460577)) (lf 3522881)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 123708011454621) (lf 1117021359777448042) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 1035940071327055948) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 828750302298767380) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 819740903148535836) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 1116987273641295912) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 5460866824533992112136) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742821) (lf 972859989193064470) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 9150449846254446313516) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040730831) (lf 6493992579054663139336) (lf 16040730831) (lf 16040730831)) (node (lf 1007709) (lf 6494019617145101828134) (lf 1007709) (lf 1007709))) (node (node (lf 102814874558611) (lf 1026930675263766600) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 8412616119798322495546) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272265) (lf 7969660049559096819724) (lf 15101272265) (lf 15101272265)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 8043600157037493141532) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 1026943867054456918) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 7674638249566820237332) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 1008892084880637963) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 981890277923356712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 6272559592575707807752) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 7674611231267590848538) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 12013756563) (lf 12013756563)) (node (lf 417811) (lf 8412724198492798189612) (lf 417811) (lf 417811)) (node (lf 123709085556881) (lf 828755799051681800) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1035940073810214988) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581213) (lf 7527172407557188288576) (lf 1581213) (lf 1581213)) (node (lf 14698561690) (lf 7453178237092054122508) (lf 14698561690) (lf 14698561690)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 8265042150715703230492) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 8486529217773582450784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040457) (lf 828747003898052630) (lf 6913040457) (lf 6913040457))) (node (node (lf 81605370723245044590002182) (lf 105562176487464) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 1035940071326973992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8634058124478159274122) (lf 7010438362724686807048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13651140118577370775602) (lf 882806692772347936) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 100615985488019) (lf 981886979388424203) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 8043681236124437119030) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 972878683709308936) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7453340386469849055280) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 136348502523990) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575599) (lf 9150566950839874437184) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 7453250294686092181516) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 9150593952646429409308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 720658412006014998) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930564976683) (lf 7674593214670058078230) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187857) (lf 125353654517800) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 114362968260748) (lf 7453178234893030866952) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323024916) (lf 1008911876090232843) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 135801968320663) (lf 8412724203990356328502) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 7969930263337716285448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 891820484667686980) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 8265123239698251857992) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101198496) (lf 7674521155976508391444) (lf 15101198496) (lf 15101198496)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 918820090991149084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161633475) (lf 8412724216084984234060) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7453205263087864905748) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 864776894657298443) (lf 1155085) (lf 1155085)) (node (lf 58826892337187) (lf 1008906378532012072) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912455598217) (lf 6051162634893771505672) (lf 114912455598217) (lf 114912455598217)) (node (lf 893005) (lf 7453205266386399789082) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 1116987273641295883) (lf 14027202705) (lf 14027202705)) (node (lf 4362477585) (lf 8265042159511796252716) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 7674584199774221926408) (lf 1712209) (lf 1712209)) (node (lf 2015470) (lf 828759099599880230) (lf 2015470) (lf 2015470))) (node (node (lf 120409073868947) (lf 1053952271081603083) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104749883086422042) (lf 9150503897146556252218) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136354476007624) (lf 5903633720499123699724) (lf 136354476007624) (lf 136354476007624)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 15369576645) (lf 1053967664244621398) (lf 15369576645) (lf 15369576645)) (node (lf 127008828350631) (lf 972878684514615316) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 1035913683047514123) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1116998268757737512) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 7305577260705321746440) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 909361) (lf 909828290133966874) (lf 909361) (lf 909361))) (node (node (lf 172051) (lf 1035927979182309430) (lf 172051) (lf 172051)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 765686709752250376) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3482023) (lf 8781559997477323096102) (lf 3482023) (lf 3482023))) (node (node (lf 10478164980977407000588) (lf 1117004865827602443) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244535) (lf 8412616123096857378880) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 7231844329804901122060) (lf 6510321755) (lf 6510321755)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 9150485866255372320796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520195) (lf 9150639026026098540640) (lf 127007083520195) (lf 127007083520195)) (node (lf 843817) (lf 828750302432985110) (lf 843817) (lf 843817))) (node (node (lf 1433745) (lf 109960491499560) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 123151745466408) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 7674521149379438624776) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 101165807943712) (lf 1859795) (lf 1859795))) (node (node (lf 100066162565254) (lf 1035930178205564986) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091763) (lf 9150485880549023481910) (lf 105015777091763) (lf 105015777091763)) (node (lf 14161584277) (lf 7305793433487435923464) (lf 14161584277) (lf 14161584277)) (node (lf 3260687) (lf 936853188446388286) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 1008926172627337306) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 9150611986836148224064) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 909828289194442764) (lf 53332689952801) (lf 53332689952801)) (lf 3277119))) (node (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (node (lf 8486322024707295297670) (lf 9150620974244193681436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 972859991139221526) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609002) (lf 7453277321781414592534) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957261) (lf 128652189450280) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1053968763756265512) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 6125039683181291503624) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 7674593222366639472676) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1035933474257109003) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 8634103147273783115830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 5682263784414951669772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326235) (lf 7969930297422576746566) (lf 3326235) (lf 3326235))) (node (node (lf 4362346525) (lf 1117015860944044043) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 9150566955237920948296) (lf 12953526433) (lf 12953526433)) (node (lf 7181492323) (lf 6051225691885624573972) (lf 7181492323) (lf 7181492323)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1026906483658653724) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 9150611993433217990732) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 6272631656766815633428) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42334217674757) (lf 918820090991050763) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 900822184887795752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 828739306377019400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 828752501724708890) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 837769595577647158) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 9150485875051465343020) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 7010510420318724866056) (lf 6510223437) (lf 6510223437)) (node (lf 16510730430) (lf 7674638259462424887334) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043618171440365453450) (lf 1117002668079775816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 1116994970223034426) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905995) (lf 7453160222693544607756) (lf 52232909905995) (lf 52232909905995)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 6778298403) (lf 8043645193033766928412) (lf 6778298403) (lf 6778298403)) (node (lf 13758931077) (lf 8412724223781565628506) (lf 13758931077) (lf 13758931077)) (node (lf 135805189808295) (lf 7674737328758622568468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 1116978478555529244) (lf 139275) (lf 139275)) (node (lf 59926403964941) (lf 1008916274136809512) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410282221763) (lf 666607517949919240) (lf 120410282221763) (lf 120410282221763)) (node (lf 663601) (lf 7231862355198526914592) (lf 663601) (lf 663601))) (node (node (lf 10537312403) (lf 864793392096739386) (lf 10537312403) (lf 10537312403)) (node (lf 3422855189) (lf 7379535399074901999670) (lf 3422855189) (lf 3422855189)) (node (lf 1728595) (lf 7453277314084833198088) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7453277332776530870314) (lf 3211529) (lf 3211529))) (node (node (lf 10805813403) (lf 123154362794070) (lf 10805813403) (lf 10805813403)) (node (lf 35738356211743) (lf 8043699256020504772672) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 6493992581253686394892) (lf 6510321693) (lf 6510321693)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 1026906483659030556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 9150639029324633423974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827465) (lf 720658410059857942) (lf 827465) (lf 827465))) (node (node (lf 1695883) (lf 9328836648) (lf 1695883) (lf 1695883)) (node (lf 11611185293) (lf 1008926169741606952) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114947084) (lf 6051225685288554807304) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 7453376406470775062560) (lf 2023543) (lf 2023543))) (node (node (lf 5972877333) (lf 1116994971498381370) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091735) (lf 981884780365398070) (lf 105015777091735) (lf 105015777091735)) (node (lf 14094467220) (lf 7453376393276635529224) (lf 14094467220) (lf 14094467220)) (node (lf 3227927) (lf 972886383511928902) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 8043699260418551283784) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 5682272796012252938260) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408193))) (node (node (node (lf 900799099506311300) (lf 9060401163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 864785690750451752) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 972865488697360416) (lf 4899512329) (lf 4899512329)) (node (lf 131407411962027) (lf 909828289865531414) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 819749699509993516) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8486322023603420708908) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 7231844327605877866504) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 7010555471708161441828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738740763) (lf 1116998270033264704) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886417590) (lf 9150639002936354357302) (lf 12886417590) (lf 12886417590)) (node (lf 6510288983) (lf 6272559594774731063308) (lf 6510288983) (lf 6510288983)) (lf 3473693)) (node (node (lf 4362346513) (lf 1053967666459263076) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 7231817312605183361044) (lf 15772459235) (lf 15772459235)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 1117019159478976523) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 9150620998433449492552) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 6125039689778361270292) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 85771235426332) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 1008900880973791272) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614661) (lf 108864000188486) (lf 114912455614661) (lf 114912455614661)) (node (lf 129207784521898) (lf 7674728322658879438870) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456909) (lf 94567328825388) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 864785692227010604) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 720650713478463496) (lf 7449862223) (lf 7449862223)) (node (lf 1007707) (lf 891813892295540772) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 981894679258415176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644571321) (lf 900822185827434554) (lf 16644571321) (lf 16644571321)) (node (lf 6510288969) (lf 7305577262904345001996) (lf 6510288969) (lf 6510288969)) (lf 3244321))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 9150359765465805717532) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342723) (lf 1026940568519524438) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449927719) (lf 7453232284685629177876) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098442) (lf 981870489734168604) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167038635) (lf 1116994970222805032) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 5682263782215928414216) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 6494019610548032061466) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 100061329932299) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1035922479141011500) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 747672311242735624) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 936849888703545382) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532077) (lf 9150611983537613340730) (lf 1532077) (lf 1532077)) (node (lf 104576584825608357357895706) (lf 7010456379322219577356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (node (lf 6778363941) (lf 7527172387765978988572) (lf 6778363941) (lf 6778363941)) (node (lf 56630687899719) (lf 8634112174264247173210) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 8781587009179482718228) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385055) (lf 100064618266664) (lf 385055) (lf 385055)) (node (lf 11068532859376786292772) (lf 981896874993221672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8043708269824413548682) (lf 6272568599774962565128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007667) (lf 747685505382268960) (lf 1007667) (lf 1007667))) (node (node (lf 5838659603) (lf 918836587893719098) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 891813890416492552) (lf 1794259) (lf 1794259)) (node (lf 3244301) (lf 936849889374634032) (lf 3244301) (lf 3244301))) (node (node (lf 10805813397) (lf 126452897726550) (lf 10805813397) (lf 10805813397)) (node (lf 11732412989545260630046) (lf 8265123235300205346880) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 7453232280287582666764) (lf 52232909938767) (lf 52232909938767)) (lf 3391803))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 9150566931048665137180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 675621316220600340) (lf 48933166964805) (lf 48933166964805)) (node (lf 598057) (lf 6494001593950499291158) (lf 598057) (lf 598057))) (node (node (lf 1695903) (lf 123154631229480) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1026943867054456872) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 7010456377123196321800) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 936836689732173856) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959253) (lf 981890280943468608) (lf 5972959253) (lf 5972959253)) (node (lf 105015642841239) (lf 8265123229802647207990) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 7674755336560062316552) (lf 52232641470535) (lf 52232641470535)) (node (lf 3490073) (lf 1071971072872398928) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 1026943867054456839) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 1035937872303800392) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101264080) (lf 828744804740546580) (lf 15101264080) (lf 15101264080)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 774704900767809564) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 1117004865827684428) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7010483405318030360596) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 819740903416971292) (lf 1269899) (lf 1269899)) (node (lf 25841543503907) (lf 900819985864507432) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912455614601) (lf 5534653800828964536328) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 6272613645666841002010) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940553) (lf 1035922479140667403) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 7527172396562072010796) (lf 3288703017) (lf 3288703017)) (node (lf 13893198023) (lf 828752500516749320) (lf 13893198023) (lf 13893198023)) (node (lf 893021) (lf 828755801064947750) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 1026930675532202056) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957909034) (lf 8486403096093294919738) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 666609716973174796) (lf 16711950553) (lf 16711950553)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8264961085922410414108) (lf 15235063971) (lf 15235063971)) (node (lf 15369543875) (lf 1035951066443415638) (lf 15369543875) (lf 15369543875)) (node (lf 65427854647335) (lf 855785094202769428) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552835717) (lf 1008892087766876188) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 1008911876090232872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979639883) (lf 6493920521460625080328) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 765696605356900378) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 7010528434717234380808) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326211) (lf 7453376409769309945894) (lf 3326211) (lf 3326211))) (node (node (lf 10477894764999764770828) (lf 1053954472319729740) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1417373) (lf 900825484362317888) (lf 1417373) (lf 1417373)) (node (lf 14698496154) (lf 7969687071156861091852) (lf 14698496154) (lf 14698496154)) (lf 3260721))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 94569074278532) (lf 8412616103305648078876) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821732469624815622) (lf 8634103170363527299168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040425) (lf 6051252714582900473878) (lf 6913040425) (lf 6913040425))) (node (node (lf 1187979) (lf 105557411561483) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1053954470104891432) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 891813892027105312) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 981886982677020730) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65425170161687) (lf 8265042165009354391606) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569875) (lf 101164197330952) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 7674737344151785357360) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 136347495612427) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8412724209487914467392) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 828759097855049740) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 8486529180390187106332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 747680009770287126) (lf 5436416071) (lf 5436416071)) (node (lf 61030076604459) (lf 6494019608349008805910) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 126452897726504) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1035953265466703912) (lf 7449468971) (lf 7449468971)) (node (lf 112713499443340) (lf 7674539163777948139528) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130743) (lf 828753601907441700) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056275651919880) (lf 1026926277217255488) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 7010591510958326464662) (lf 8486511180285328752694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 936823495592640520) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244315) (lf 7674755369545411149892) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 1035951066443415563) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 8412697192288196706376) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709555343520) (lf 7969669061156398088212) (lf 123709555343520) (lf 123709555343520)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 85767678656540) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 15369781444) (lf 7674566191972782178324) (lf 15369781444) (lf 15369781444))) (node (node (lf 42333143965709) (lf 864776899690758172) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831877675) (lf 1026920777309929512) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 6124949611188743929864) (lf 119310502109321) (lf 119310502109321)) (node (lf 892973) (lf 7674566195271317061658) (lf 892973) (lf 892973))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 8412616112101741101100) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465225) (lf 6272640657369000624136) (lf 5436465225) (lf 5436465225)) (node (lf 16510730430) (lf 7010555472807673069606) (lf 16510730430) (lf 16510730430))) (node (node (lf 6862900449933387776138) (lf 1117002666804314119) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325099) (lf 981886979388653626) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 6051207673089068548108) (lf 1794139) (lf 1794139)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 7379535384781250838556) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 1117018059967332438) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941383) (lf 7305766418486741418004) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 1035913685531148316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 918844280247222312) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 7453151213295266594824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449747505) (lf 7674728324857902694426) (lf 7449747505) (lf 7449747505))) (node (node (lf 1946329093) (lf 1053942377691824182) (lf 1946329093) (lf 1946329093)) (node (lf 12550824099) (lf 8634112148975479734316) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 828759097586614280) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 828759099868315690) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875768844) (lf 1117004867103031372) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356244527) (lf 8486403099391829803072) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 7305631306099873546252) (lf 6241869901) (lf 6241869901)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642884) (lf 8412634117704157593628) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 8634112179761805312100) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016361) (lf 7305631311597431685142) (lf 8121016361) (lf 8121016361))) (node (node (lf 1695889) (lf 112159514787880) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 125351037157416) (lf 11879686309) (lf 11879686309)) (node (lf 44535388872717) (lf 7969669054559328321544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 7305793446681575456800) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 1053944576715079738) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564237461) (lf 7453367386077380771848) (lf 14564237461) (lf 14564237461)) (node (lf 3293455) (lf 891820490707484740) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 1026940568519524359) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 9150620994035402981440) (lf 12819292335) (lf 12819292335)) (node (lf 53332555735073) (lf 936849886958714892) (lf 53332555735073) (lf 53332555735073)) (lf 3309887))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 9150638988642703196188) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 1071939182941552662) (lf 4899528713) (lf 4899528713)) (node (lf 109412288176133265261412394) (lf 7969786155846221561878) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2214731785) (lf 136348502523944) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1117019159478976552) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 6493974564656153624584) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 6494019616045590200356) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 1035933476740448320) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 972886377472131142) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 1117015862219309152) (lf 6509830173) (lf 6509830173)) (node (lf 12953460897) (lf 8412724213885960978504) (lf 12953460897) (lf 12953460897)) (node (lf 7181459523) (lf 6125012668180596998164) (lf 7181459523) (lf 7181459523)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 1035913683047612444) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 8634112166567665778764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369535652) (lf 6493992585651732906004) (lf 15369535652) (lf 15369535652))) (node (node (lf 42334217805837) (lf 918820095219302428) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 981886979388424232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 7010393326728413020168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 6272640667264605274138) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 8486421102795223040044) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223433) (lf 7231871349203642138632) (lf 6510223433) (lf 6510223433)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 112159514869836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 8412697184591615311930) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 5903651734897633214476) (lf 52232909840411) (lf 52232909840411)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 3020234789) (lf 8412580074508629049372) (lf 3020234789) (lf 3020234789)) (node (lf 125907840311429) (lf 9150593986731289870426) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 7969885233938512265236) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385041) (lf 1116978477548142603) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1026930672914726952) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 5682272789415183171592) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657385143260282928) (lf 6494001599448057430048) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10537312389) (lf 864793387331960843) (lf 10537312389) (lf 10537312389)) (node (lf 20669939748) (lf 8412553067204515938358) (lf 20669939748) (lf 20669939748)) (node (lf 6107619411) (lf 7674638242969750470664) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 909828291207708714) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 123151745466379) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 9150503900445091135552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241755165) (lf 828752500785184780) (lf 6241755165) (lf 6241755165)) (lf 3408183))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1035913683047989276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177416278150) (lf 666607519896076296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 827433) (lf 6125057705276382412822) (lf 827433) (lf 827433))) (node (node (lf 1302663) (lf 119855827861544) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 1026940568519524392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939107644646129676) (lf 6125012661583527231496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 7674737335355692335136) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780937) (lf 900825487650652224) (lf 2214780937) (lf 2214780937)) (node (lf 101717107859607) (lf 1008906378532274230) (lf 101717107859607) (lf 101717107859607)) (node (lf 14497120404) (lf 7674737322161552801800) (lf 14497120404) (lf 14497120404)) (node (lf 3277079) (lf 108863999950918) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1035947767908483083) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 8265060189303468556360) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 5903633724897170210836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440961))) (node (node (node (lf 109960357789828) (lf 126452897726475) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288670247) (lf 900814488306286632) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 101166479269930) (lf 5973352521) (lf 5973352521)) (node (lf 131407411765419) (lf 936849887629803542) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 837764092583575563) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 7305631303900850290696) (lf 6375989323) (lf 6375989323)) (node (lf 16712122584) (lf 7305703376888051138596) (lf 16712122584) (lf 16712122584))) (node (node (lf 50031738707987) (lf 918844284475113544) (lf 50031738707987) (lf 50031738707987)) (node (lf 136352328261814) (lf 7379562422871689527354) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 6493920523659648335884) (lf 66526426882121) (lf 66526426882121)) (lf 3490077)) (node (node (lf 6510092321) (lf 1117018059967332363) (lf 6510092321) (lf 6510092321)) (node (lf 4765294659) (lf 8486529204579442917448) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (lf 3244363))))) (node (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 123708011454623) (lf 1117019160754192486) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 9150639012831959007304) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 6272613642368306118676) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 774704900767711243) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 1026915279751708712) (lf 3288670217) (lf 3288670217)) (node (lf 119310502125765) (lf 114361558327376) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071985919098699946) (lf 7674737329858134196246) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 6125057697579801018376) (lf 14027448523) (lf 14027448523)) (node (lf 1007675) (lf 909828290805055524) (lf 1007675) (lf 1007675))) (node (node (lf 87421711769747) (lf 1008916276754251848) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 7453151215494289850380) (lf 8120967257) (lf 8120967257)) (lf 3277089))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 7379517370382741323804) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 1035947767908483158) (lf 13490495683) (lf 13490495683)) (node (lf 6912794663) (lf 6494019607249497178132) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479126669) (lf 981870486713761803) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 900825483422728232) (lf 129205167022243) (lf 129205167022243)) (node (lf 50033081294923) (lf 5903624711100845686792) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 828755800259641370) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 981884783385329718) (lf 12013723795) (lf 12013723795)) (node (lf 450611) (lf 1116987273641639980) (lf 450611) (lf 450611)) (node (lf 123709085556937) (lf 8781397851398063046664) (lf 123709085556937) (lf 123709085556937)) (node (lf 3252619) (lf 972878685722574886) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 1026932874555457612) (lf 51129237069837) (lf 51129237069837)) (node (lf 1532061) (lf 9150620990736868098106) (lf 1532061) (lf 1532061)) (node (lf 104576584816600607743361050) (lf 7231817308207136849932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506477))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 900805693153017884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 9150621008329054142554) (lf 56630687883331) (lf 56630687883331)) (node (lf 843877) (lf 6125012669280108625942) (lf 843877) (lf 843877))) (node (node (lf 647199) (lf 100064886702120) (lf 647199) (lf 647199)) (node (lf 11068532859376786292748) (lf 1008918473160097832) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8634004080183119200394) (lf 6493929528659879837704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 7305676353091263610912) (lf 811091) (lf 811091))) (node (node (lf 5838921751) (lf 102263641784378) (lf 5838921751) (lf 5838921751)) (node (lf 34638307680279) (lf 9150449851752004452406) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728707) (lf 909828288926007304) (lf 1728707) (lf 1728707)) (node (lf 3260685) (lf 972878686393663536) (lf 3260685) (lf 3260685))) (node (node (lf 10805813389) (lf 126450683002891) (lf 10805813389) (lf 10805813389)) (node (lf 12953575611) (lf 8412697187890150195264) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 6494019602851450667020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440955))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8412724189696705167388) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 693635714730115092) (lf 4899528773) (lf 4899528773)) (node (lf 8120770601) (lf 828753600967917590) (lf 8120770601) (lf 8120770601))) (node (node (lf 1695919) (lf 125353386082344) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1035951066443415592) (lf 7449485359) (lf 7449485359)) (node (lf 114362968260804) (lf 7231817306008113594376) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986667575) (lf 972865486751203360) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972860937) (lf 981890277923356683) (lf 5972860937) (lf 5972860937)) (node (lf 105015642742935) (lf 8486484158687564480566) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 7969903241739952013320) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522841) (lf 118759604600920) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 12953575609) (lf 1053952271081717832) (lf 12953575609) (lf 12953575609)) (node (lf 123709555343520) (lf 7010438369321756573716) (lf 123709555343520) (lf 123709555343520)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 864779649745649808) (lf 864776894657396764) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 6778560549) (lf 7231844334202947633172) (lf 6778560549) (lf 6778560549))) (node (node (lf 1400971) (lf 837755296490422283) (lf 1400971) (lf 1400971)) (node (lf 32438747504683) (lf 918834384642424872) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 5682227753418909384712) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742765) (lf 7231844337501482516506) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 1053936880133685292) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 900814489246040108) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 7231862342004387381256) (lf 16040714443) (lf 16040714443)) (node (lf 208915397443676) (lf 7305676356389798494246) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 120409073885339) (lf 1035937874518523976) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957909018) (lf 8633977048683239768122) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885001) (lf 8781316788803793485836) (lf 16711885001) (lf 16711885001)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 8412535038512355262492) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 1117015860944044118) (lf 13758963909) (lf 13758963909)) (node (lf 131407143526599) (lf 909828289731313684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 1026906483658555403) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 1026926274868150312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99739700883462732043010058) (lf 828743704423596040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 828759098794573850) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 8486529189186280128556) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 7305676339897124077576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 1117004865827602439) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565599924380) (lf 8043681241621995257920) (lf 105565599924380) (lf 105565599924380)) (node (lf 120410617757850) (lf 6272613637970259607564) (lf 120410617757850) (lf 120410617757850)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642914) (lf 8486403079600620503068) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 9150612004428334268512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 991335) (lf 6125039690877872898070) (lf 991335) (lf 991335))) (node (node (lf 1187975) (lf 105562444922920) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1117004865827602472) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 909828290536620064) (lf 2023635) (lf 2023635))) (node (node (lf 86871553228934) (lf 1026922978950807610) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578646) (lf 8486403093894271664182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352197) (lf 7305766411889671651336) (lf 14564352197) (lf 14564352197)) (node (lf 3211535) (lf 7674755358550294872112) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 136348770959446) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 9150593972437638709312) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (lf 3211583))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 8634103132980131954716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 101165137092630) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 828759098526138390) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 126450682626059) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1053967664244621352) (lf 4228243495) (lf 4228243495)) (node (lf 114362968211596) (lf 7969687068957837836296) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023655) (lf 7305658340891777351716) (lf 2023655) (lf 2023655))) (node (node (lf 1261056276323024904) (lf 1026926277485690944) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 9076653869361651925158) (lf 9150593966940080570422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 972852292611670024) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277083) (lf 936856480941473860) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 1035951068926492768) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 8486484168583169130568) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 675621314274443284) (lf 1859683) (lf 1859683)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 981870486713860124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369781412) (lf 7969714097152671875092) (lf 15369781412) (lf 15369781412))) (node (node (lf 42334217707533) (lf 900805692213133323) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831894059) (lf 1035927976698888232) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013001) (lf 6272523563778688778248) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693645) (lf 7969714100451206758426) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 837769595309211702) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 8486403088396713525292) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223439) (lf 6494001586253917896712) (lf 6510223439) (lf 6510223439)) (node (lf 2015422) (lf 7305703377987562766374) (lf 2015422) (lf 2015422))) (node (node (lf 8043492070650799079562) (lf 1117002667811340360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325083) (lf 1026922976333447226) (lf 12819325083) (lf 12819325083)) (node (lf 52233044189259) (lf 6272568601973985820684) (lf 52233044189259) (lf 52233044189259)) (lf 3326247))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 9150422815860589019164) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 1117019159478976598) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 7674728321559367811092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980976582794) (lf 1053928081825431563) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 109956934729768) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 7674512142180183867400) (lf 120410416455883) (lf 120410416455883)) (node (lf 893009) (lf 7453376403172240179226) (lf 893009) (lf 893009))) (node (node (lf 237589) (lf 1116992772206690358) (lf 237589) (lf 237589)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 7010555456314998652936) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3547567) (lf 7010555475006696325162) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 119855827861590) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244511) (lf 8633977051981774651456) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869853) (lf 7453205258689818394636) (lf 6241869853) (lf 6241869853)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 9150621013826612281444) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6912811049) (lf 7674566193072293806102) (lf 6912811049) (lf 6912811049))) (node (node (lf 1302667) (lf 9060401192) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 126450683002920) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 675614717204676616) (lf 51132727140365) (lf 51132727140365)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691))) (node (node (lf 2214780949) (lf 1116994971229945914) (lf 2214780949) (lf 2214780949)) (node (lf 101717107957911) (lf 8486421108292781178934) (lf 101717107957911) (lf 101717107957911)) (node (lf 14497235140) (lf 7674728314962298044424) (lf 14497235140) (lf 14497235140)) (node (lf 3326223) (lf 936856486981271620) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1026940568519524363) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 9150639008433912496192) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 7453376395475658784780) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 79174032212100) (lf 102263641554955) (lf 79174032212100) (lf 79174032212100)) (node (lf 22542605918217) (lf 819749693805658152) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416069) (lf 101165808181280) (lf 5436416069) (lf 5436416069)) (node (lf 109412288167125515646877738) (lf 855785094336987158) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473609) (lf 136347495235595) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1117021358502264872) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 828750301493461000) (lf 6376005711) (lf 6376005711)) (node (lf 8121147481) (lf 828755800930730020) (lf 8121147481) (lf 8121147481))) (node (node (lf 32437539397651) (lf 1116998269764829248) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 8634112154473037873206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 6051198665889813790732) (lf 53332287348809) (lf 53332287348809)) (lf 3391773)) (node (node (lf 53328528777233) (lf 1035953265466703883) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115288670369) (lf 8486511190180933402696) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 6272586620770541846548) (lf 7181459491) (lf 7181459491)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 2885984291) (lf 1116978477548240924) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 9150621000632472748108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6272640663966070390804) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 85770967367708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 1008908577555300392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972888033719779464) (lf 7305541231908302716936) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960551) (lf 828753601236353050) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 8633995055385167888428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 7305658325498614562824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 981896878281670732) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 9150566947541339553850) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 6125012663782550487052) (lf 50033349713947) (lf 50033349713947)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 8486367050803601473564) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369543813) (lf 8486529214475047567450) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846502) (lf 891794096388620308) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 1116978478823964700) (lf 647185) (lf 647185)) (node (lf 59926672416805) (lf 1035937872303685672) (lf 59926672416805) (lf 59926672416805)) (node (lf 129207314784459) (lf 5903633718300100444168) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007735) (lf 828753601639006240) (lf 1007735) (lf 1007735))) (node (node (lf 85771907383428) (lf 864793392365174842) (lf 85771907383428) (lf 85771907383428)) (node (lf 20669939732) (lf 9150422830154240180278) (lf 20669939732) (lf 20669939732)) (node (lf 5839151171) (lf 7969786148149640167432) (lf 5839151171) (lf 5839151171)) (node (lf 3326217) (lf 8781541985277836836906) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 123154631229526) (lf 10537361557) (lf 10537361557)) (node (lf 11732417495893935570974) (lf 1026926274868330560) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332690034775) (lf 6272640659568023879692) (lf 53332690034775) (lf 53332690034775)) (lf 3424567))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1116978477548617756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 675614719150833672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778593321) (lf 6272631657866327261206) (lf 6778593321) (lf 6778593321))) (node (node (lf 1433735) (lf 119856096297000) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 6272586614173472079880) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 7969885240535582031904) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959255) (lf 900825487919087680) (lf 5972959255) (lf 5972959255)) (node (lf 135802102669479) (lf 1026920777310191670) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 7969885227341442498568) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 1071965575314260038) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 9150503904843137646664) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738332016672) (lf 6124994653782087483412) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473729))) (node (node (node (lf 109960827576454) (lf 136348770959367) (lf 109960827576454) (lf 109960827576454)) (node (lf 2751782921) (lf 918828887084204072) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852041) (lf 909820591472197674) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 972878684648833046) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 837764098019508268) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 7379535393577343860780) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 7453205256490795139080) (lf 7449731147) (lf 7449731147)) (node (lf 16712122552) (lf 7453277329477995986980) (lf 16712122552) (lf 16712122552))) (node (node (lf 85231410240267290920763402) (lf 109960223178824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 8043645209526441345082) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973401673) (lf 828743704692031500) (lf 5973401673) (lf 5973401673)) (lf 3522845)) (node (node (lf 53330676293649) (lf 1117018061242564708) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 8634103157169387765832) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7969687075554907602964) (lf 15369789603) (lf 15369789603)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p28368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42a63038032a14f139429950a58f6a1e9642787a4a1470ea4107415380d2054a850d0a1034606846c350a19b6e0694709431585ca03ec1ee8314a0d301240808fae8b8b171483483c488bf01b422f50638eb61f423eac82d0fa91e5683187948f231e4442a87d090071f5c4014fcd809a3f323b4c8630ed1053603581e506ba053284fc2f706393e4e0f280e88f3b1e741504f91811e3e423a9c067009a01ea2cfc59f0b323e4a065c753019542760268fb0a137044c28480e8a1331e34051509781d2009c0a7509585f60c82849c7ed0e7142463b587ee8e9f032c3fd874ea0e710048395019a032032a803c2e9200d423e2de8f92a11b044c84547fb90ca1fea845c08f05ea03a23a6c05f01961d34431873900ea000c80444cb8122132a844c06b05ee03a2843c4790a3d42160ec808502360d2c80d5083806e028a840c0d506411c9e07b84fb0e4d41f6279805f080241f283fc05f20fb11bc225507b81ee140431387268ea3032c3a8873d00e941e62f185368eaf1d5c065507781a241d6071831ca0e719b425a4727850e11d41a6c05f0e4d0d1e1a683471f2541c63a680caa013402412f5069a0d2032a429c86b10a61b2a837c5e3091614da836c057027d41ae0e680d101c60f0c1ed8320a033406413150698ea61f4e42387d28e53004c06587290e411e7e416879e82a301a40a8506780d2047483347e990aa1fa2833c1e5029d1fde3eb87f6a0cb0fac190442390aa1fa42114fc983863f22831c82d0ee11e363c680caa0c308a4126505f8e9e032a0cdc08d022a066a82ed04d07c9416e0828318a02b089c80a503b80ae40ea14dc3890535168e2d9853d0b7e168a426c06b1099305e61f84ab182d4166043829aa0af0c2c1f25055886618523e2c86b0f89414e0878320a0a3204c3eb874a88af01b4284840508ad1d263cf882d0e910b5e08282d70631413e17b8320a063022c08282d72061413642d87dca0970bdc13550498e1e21644358868a08f10e430d47998f6a213c3cc504580d204740a8484d85ee213240dc86b1035216e42e885a8eab1d54065504382ae0cfa820c329067d40fe194833ca00b040c802503d8a1603a2397c1010e5d40ee113824ca07301a40f6835b029940d619490348f3b032c394879c8f37218c3cd503790aa1e4239ec8550e79406e03080cb2036052281ac33d1fca0e3a3e1c8750f8540ce08885e3042d1d0e43287429f271b2c3878f9310a140c602980b0a05f1e3c816c8650f39406680c8790a04b018c8125017839e068c06580a10f1b1d3443187408e5f022c02480b08e571fdc065872f0ead1c7e3c687950e3e1cac39c87f5202d1fc63a880ca8e4f032c3a687510e3e1c9c39c87f1202f405c03a502b8196112c3a8902990aa1fc2813c795105a1fd2812c22104bd408e0e1820ea04310042b5845080ef012c03b501f8122407628380e88eb721543ad501b8eb6406642a8750a02f001422550058116070c80250158606404e035835904d51dbe423876ea01b40343c6501190c61e323b5c8650ed51fb643187ec8e5321943a7472383021dac3b787230e521d3c3ff80cb000e12ba807c76f108e1ffa0ccc08d03311d763ae88470f254036431873884ab023c12a500b8e561e52804c79501961cac3aa425585fe0ab2127c24f00360952803c22104b9401602880b0a00701ac181884d844e09aa03ec06700f91cce399884ca00301b4202845a9fff0074018824c9f3f013c7cf486790ce1c3a7fec4330aad1f0628984e6833b02340ce47378e6e1f027f2cfe50f853fee11882330db13fe62c786fc9fef16ec0fa85da9feb029c2774ff382f206ba3d8c86b0f613fc62a28fef885e155a591c5450ab1177638785dd164621a27f6c6ed06f21c027f5c22b00653fa60fe83e09fcf1f643ddc8750f752c8e43588308f6715e459147318f660f8439887dc9fcb21d43d74fe3867e3ede3878fb70f653f860a3834e8ecb1ba438a47358e6a1d927efc0730afe33527eec44500e6351240cc8751031205643a88149fb71de47ecc85d0f653f5e016802f0c153f5611b830105553f4e373857b028e15c2189c2ff055107ee18981fb07c93f4621c84e69f9f163437e4539897e139a297c52f01aa14e2168c22905a20aa27e6c067021601da7e5c0910a1a10342654fc9823a04fa7e3cfc70c8e196460f4fc79836193c60b4fc59f8a35ac2368d5e9f8b11f42388d5c9f8704fc01682509f83035407282109f7f01b422b407980ce042403c4fbd8fe63eee423875c9f73036c07080329f6f2174436422b845608b436c4fb580da143422b4fb380ce044424b80789f6304247d7c06700ed3eb60848067092a01e2412c8631049086606780dd0429084e10c80d104253eae37487009f53019c085807a9f4f043c7d2c3f706413e7604884071f393e8e284806d090a101422c4fa180ce142424684589f3f019c086849300f13e7626f850709893e6e284848d08ad3e6638783df10d221ac3ed4f978dc2161c37c4f958b421c3c40c8f9390ea219a7c8c30105593e3e11782a89f1b1c1434684ab0ce93e2e1628f898e1e1e94427886e9f0f1c142da84ab0b4d1496292852d01d13e1636f85810df13e0e09681969f031b8437c4f7f8a8e15240194f7d8b661c142df853d0b413dee34985b909b13de6187869505893dde28c851d1829) (q (ReplayFast.packedGroup 6 0x1b3c4c84391940244d44f680850112021c38b871307621a7418386750d5e210c28587e30f9a17ac8a1839103de25cc4a883e3061e0e94486493187220e4c1d8832d0e2e1bc449849c7938e27dc4ee4a058d9e1c5c0f58713060e1a9c07483970a56442410485ea93ef44d44f68545229226463748a050cc219644c889f70b163ff28a4c5450b5616a404280870e2e1c4c1d883070a1e1abc25f867913521b64349839b12a21c1c8638390938f021404485a70a7a271a8a2c3b107c144d68a28951229222cc89a870d010a021c8a6890d075225cc19491330726453e3e18774a29b1a5489a5145a26a0e948a242a5854a1a0a8a4d135075a451634a890ca26b02140418087226a16ec477c8b3075a0e9c486895106520e4c47787c8a26b45244b99145226a25428a5c70f0d7e1be289ac083010e44d41d2877b121a23be3d282c9047a23ba8a2c707010a021c8a25149810a021c1d18951228f1c1c8a2c86706521f0c1c95143810a021c1d88391078e25428a0c3a3227f254489ec329072544ee11482aaa2730224043912ea26f412437c5133810a020c8995135874e44d42dd88b2a26b021404183a7116644ce0fc81b0a263168c40e885b0df144be2f88676a25b143c357512b80c61fd4814900b0fe2002c12f5129811213fc3fc51278116040c074512580320932891c405090e3efa890c0550165447e1c483c4a23b100423a911b8896424e8498074a23301842b588651f7a052288bc1a9013d0ef617283dd0779445601e80f7050e11ec03a51138c021a026dbd11319fe03b46db511381ea03bc650511185f6142c357510f83d204940ca510d823e078c0db8194a21703cc02184d5014544260ca8199025a16a2883c73900e9441624b807e86af122c0a883572199440e0f6814ea153044c18e46358c1242a2317c62f0c6a1b62880c5450b5d43fe378871286af0d5c1b090fd8822103c36c50fb85b240123cec08705d60e243ce500da01a097a87cc2f907d643ba87bc0af063d43d62848458a1e707940a750f190161eda813d02704c143be0898320a1db2124875c02d027d43a61a28152a1cf1a9c38950e5821641ea871c5fb0c2943860f682f907d60d6c1ec50df8b661cb27c9c0691f2543761f782f920a5436e2ca8184a1b3180434250d787fa1122855c1ed00d242aa86ac5fb0d09409e813844ea1a70ca41c650d189aa0282867c49500f943362848fbea1970cf43d890c98fb60f7a863c7c310cd43162028fbea18700c422050c184be1e3c3f38420a17f15ac0a450b3a1660f6285ec023049942ee1c383d8a173187c22f50b78d961eba85ac7f7089542ce1838712a163189c857c3fd0895426e284845ea1331444074422d849a08b4342508783da054a842c10709ca02d2841c35b02a5102e38787e307c1102620584090db141fe084907b80963eba839c86d10661762838c1110a6140d626c9021901621b280cc11d029d0dd681687ce86db0db43688374a02f098c804d02708951c8e04487229f87020c84c4f7b80c6402243ac063203121ce07790168e4f0224393487185c641ea38fc0650e3d0a6e043829a90df03e4843486b811241ca434c2ef2109219627e902090c7015c7e1485d80da426a42ac4f520fd213e041908290971c1c81a484980ae093203ac05f00e919d638186748cef1c0c33b46738e0619ca338c7030ce1169638285a48b431c142d0425d80c60972051c08301450a76043829c830302140c04185810a0612226c0650899112e032844a813f020c04f44b1811212c2224c065089111460328450889f01942274183810a060a130c06304c10996031826484bf018c12f426380c6098a0a4c061029112be04484ae8967022425940a181060282052c0830149211e28d8f7a8543021c15044b5811212d21c6c7070719169e38285a687271c1c1c943918e0e0e421c7c707071d0a7e043829e80ef01a403b481790ba205a3dfc85d0f7d1d8e42e87629073217441c483590d621a2403c86b100d1e8643587a08eef21ac3bb472590aa1c923fcc86320e11c76431871c8fcb218c3fc47e38fca1f8a3e6c7e50f991ee63f287b88f531f943d4477f8fca1dfa3b3c7e50ecd20ce41a8832904320d4410480b906a202a3bec8350ef9210642788409013213c40446cb90ea1b2a41ec87510791f5e3eb884a905f1f5c41748138fae204a3f5c7d70fd520b641688489057211c4154787908e1e1a390c8650e411f9e43287e68f1721943c5470f90e61c3a436c8710e1d21a6434870e90a321bc387472d90da1c3a365c8510d95004e39680128e4b1c9400947218e42004a38ec71d002542b61c481d905d60ef2803c063200d05fe0e7817ea09701ac82545a38e0a168a7fcc6eb1ff13f560478fd48627023c18942d1811e0b427cdc06d1f35131604884c48173022c05c40b5811602d2135c06b04d5131e04884c689930244264427380d609ca137c06b04dd09b6035826c84e301ac13842b1811e0ac2154c08f05510aae04782aa855b023c1564f8f811e3e3a157c08f055d1166036845882ab01a40aa407f80ce01fa059c08b016502c604580b0816f022c05b414f80d2053a03dc06700f53e0e0468f82832f02340cb4195811a065222dc06d08b51176036845c9f6b10347da4fa9809a3ea27d6c04f1f5942ae183903c82ff021408c81a102fd) (ReplayFast.packedGroup 6 0x256a04dd00d00e9025e4638097013605ee374858d0e01026e04b83ab045a22244638915117e026c8de89150d2a0eac45f832d02f216dc0bd8921141505ee048808b011e43544ff84eb0d0a149c300899b0c96281a04dc08b011a26d404e91011b46278a04bc889118e0244047892b122a44044f18df7136a025c79e8a0a812f222449588c71bee26d488089e3122a21fc048808b0102005c0478029011a43544ff8253048a3a6c6de8f071dee05ec0be809b012e0a3c14884a89b4705e46d14df781b60334048808b1fbd24d61d887149257231c483c6e90dfd23ee014826a911b45e42ed422d918e37dc1d5888d02f208b447d4889918e22241d58907111a44044958179045b02440458017011e02347538da3052a0ae449a822d1d35241e8dc88c711120eac4838e4b0d2a4404048808b218e379c2768439238319644ec50c78e0e1c3c3dc81372081392e06c808b011e00a404685b702f20cb43838ea71b46392c15d870f0f9a0e3c1a5826b1d3d241e88088a90122022c48385b5113a13b421c86591161241e483832d0dc21c1c38788350f72216481f833f218e1be411c8131116215d42ac86d30c2d3cf614a84ab1e79431e122903e920f0244047868f0d3222e486a88b091b71a6c46d49058d2a20d2444c8fb118e46e48808907011a0eac44481791c96051c4824fdf89da13ac2178536921f0244047890e9f6f0cfc72ec7b910c21be2487c6970d1a242c86a890e9bef44044954de78b7a16dc4cf4de18b16155a6efc6631191376e1938137067d3696193833e9b233f6481f49bf9c06068c6bb44a9894e12a439449ad9b22367c1a58da492933edc81f492f847a09144754921852a431a463c8c70701246e0478df71236068c0d28e06923737dc045808f1af606846d748db8122023c34786991359231e1d591b9118e04dc0138017027e0364014826b019a3ebc446888511b6228c0a38fdf113244fc7fc88b104a222d412082591cb9231e0138017027e46e4047808d118e2234448832d067e1ebc3dd88a3065a471246dd1011152163c2c68899114622b403981470b7e335a463c8c7004e005c09f80d9005209ac0668faf2372022c04688db119225240a38ddf1946376c13d83f71bc5236e4638027002e04fc06c802904d603347d791b901ae022c047808d1bc2051c48d82111242470c46d492183ea26fa48dc8c7004e005c09f91592381231e0138017027e03347d791b90116023c046891b118e3784194833f0f6e1cd43be89210b6e16ec4959159125d24866f3892103ea0574497858d197124860d7817102f201cc49589210b1e2c8a6f3c57502be2c8c0d78179125537866f08ddb07da379a8e2c6e7028e37841a751c39c0a329c6ee834b04f638341f58e089bb7376c6b881a31bb947068dc80d9005209ac196808f011a0cfc3d791c11bc2051c1a589b902f237d26f0cde10712376a8e0c32d0f761f0c1c7817913723f863738fe0a37f05e48dec9e3220302440469100a377197447c51b981ae009c0aa50c78e0e431c1c94df78116023c0468da11d1a06a46fb51b781b20334190511d89f644728dac8510e661af28d9c091011e1a243498691135b26b486a89a6a3631c1c41a51af8d121a54487519b8e0e466a8d6c6910d1227ea8d4c6e1235146ae349886ca3530d3c37c873710c1469e29b84eaa34b0ca47f151a381b2033418e4db9834a36e28d0c72b0891467e17e822f04d9467617b919685871ec441a82c30685466e347829510ce1f0c1c64237846a08dc36c5199903620c42ed5197844e09b28a9d153075a02ca8cac0d10a691c76031821d0e39464e08783f70631464604484fd0ff1174617781e10fe104162e885ca816b041416780b4a31f07ac1ce8194a31b043c8c5c1e701d146262d58f9ca30f144422e518584520aa28c1c4d1099e360a824d0491f0146061878f98a2ff362c0b08d70a2fb04440818d88a12713d42379093089d45ee2ce84aea25318e4139400789fe19b417680f309a202843a0879b0fca12c42598007002244a40bd82a0a2f320cc4365177822e046c6b951758e421cea8b9c05b006545c610f82b920b145be37986d8a2db0b8410f82b5053945ae2818623089545a60f4812502a945562869154a2cf07ac1ce82ff07b10c8e1ce831286370c8c069831aa2cb3f643ee5163823e06528b0c42f0ab9457e3698614a2bb15142ab515b86020b428acc58d1645455e0838534a2ab103422c5153820e02d28a8c3270f720cf28a6c5b30bb544e63459138a29315142ad51438a8a450621c855aa27f10cc2ae5135908219da899c7c71fb24102502c5fb0d01280625f85a893ef1df443649ed906217624eec18f0b55271e42c86f89353146c4b9c69309b5254609e855a926317fc2fe8032921b16ec89948ef897e22ce2a285a890fb063c40fc5450b550f8e36785a887230e4441187cd103e1e9443e869507c6243243ec0850106021c1f1890d058e0c3c8a0897287c7021404383a5227d082682683e0840b082410280e8872344d44f6887d0102021404389c707220f8c4ee88ef135216f445985450b56063c4a88931138e020443e913513da0e441f189dd11de26a42de88b30e1a1f243d28083010e0eac1d68973121a264618782c691df12fc2d68a050b510f8e38680850106021c2db88ee87231c3489a89ed0722))) (q (q (ReplayFast.packedGroup 6 0x1a471e8e8989063a2271ecf63248201b40b0924b1c793d8e920924b1ec60894230806d00d2019c6568cb3195e328c2b59247242e235a923c0e1019e14dc901c3f30bd13d8e9238f6307e2480a923c46101c2037c06785370bd20fd48774f6380da491c928847308de3d8a928cf5b08fe3d62927c06d00ce11d47e2524d8ad645c633089ca937708847bd464585d245c2112c2250c8a26ec925502585d24092925c5e92493008400a81c5027d491e03680671a8a352c2358d48a48b0e940ca41c9819e00540e4523787b2353a8f4c27523d147fe0108015027d3dd60108015075a04fa4ddc22500da019c4dd8d6108ce15546ac4f6b8de247fa4ddc47b1376089272ece5d208126ee03684750aaa3daa322d2370c8a11d423080e1019e01b403385371f89191691b806d1eea19144c589bb13e1490e42c87b11b4926ee2be89ba9ee712042418f72844b01b41128e3ea48311848f9422588ea019c65d4223844a088c365523f8a6e32da322c5cf0c8948b612c88f48c8b262c91686448ccf280c33388ec9ad7119c6ab464593161474322846101c2033c03385370b2635aa91ec5f90c2d48ee45d81f912ed21ce0428872a4730eac1c2523788c2262c2c946458c8a147423080e1019e01b423a848308f648dc29b8f72a46f0384067806d0aaa14dc7b4464588ea191291ac7b10685191628e846101c2033c03692348c8319143668640a46b14dc71d523381ba033c10b4f5788d23d5a0e4c1c9016136a66d48e91034a36d26d4c1a9034236a2918c06d00d248be72a81591c2148b62c18577139548ae05784eea45321643d8833ca44f090481f5225a44a32440d28cd8a44b06a40d08c8e9cd703740678217241139967aa8d448e631cc48204ca780da019c2368d44931f01b4033846d1965262e06e898f019e085c90f8e65244a39ac0ae81590b1e2574653855511a2262c1a187b10fb60a1c1f24e6b9cca03744c780cf042e487c73580691cb5446e00880032235489606e898f019e085c0338d051cca263c90f8e6b8b1e3bca732ce651cd5488e036806900ce11b4667498b8472090430e898aa4431f9c39d520980d2019c9044f5588de11e47aa498fa43e47ec2c7898ea3f71bb41bc86fe931f39ac4c7846d1d871204332806700da01a48fd8cce9ccb01b4033846d090235824c7c91f00d2019c761806b11a2263c7338cc3050e0fc4732498f80d2019c00a802311a209644c786eb23ee262c128824104fe330290fc6e90df923161a588c4a1970c9c865521d8f621f6c90dc31107c910761fe841c930f261c4dd858512fd261e2bd857f130d4866036806900ce35bc66b85631ac1485e18889609cd71ba473586fca42b352c0af8cc8a413382c9048caf00d2019c909c157199148260348e0b00ce33da705ce0b02ba058c6f24e0b9c1605647294ca780da38446539208829309943ae8148a423334c0ab8cb6a41f056473e520d81ba033c905c21707560842904c47511a1481e034806719ae34140ab8cba9de7261c0fe895c9bd705740b18dea9cd7241c03680690b1e481c1bc8e6b11a23bcc90491fb08ea3a1a904c06900ce47ec6694ef38b1e47ca735c9070b1e481c1bc86e901c2033c29b8e6a9d87051c4bf4e6b80da01ac033801500463bcc12891f71cd6357469186270cca263a735c06b00d201cc48f898f04b239ac143815d1e360fdc76152078dd2481c906920b00da01ac03381fd130e01cc8f98d5d2412348a905c0e1019e2574039853700da01ac0338d5d2416348a906c0dd019e085c07085371d85482e313865f12e247dc4b652098c4e197c4f591f713cd481e06e80cf042e01b403388e111a2232c0fe91f31a0211d476e520599e609f467a520381be033c1904ebd84fe0a1c75e5201859a0c62653c06b00ce381413f8ca6a3ff01ac03483cf065e0dda761c06b00ce340413f8ec29de701ac03391ff1de609fc68951ff80d6019c13c82851a4547f6036806900ce39e46a2815d1d9947ee46b8147118947e613d82771df147de036806b23eb17e432151f381c2033c29b51f18dd20fac37f51ef9f5e47b600d826aa3d719f433f863c877b074c1de51e985c63dea38fc71f04bd3f9e7f383e0a3cf0ac41d282aaa3cb07a40a751e394b615e453351e185e2097a8e2c0492389433e02790cea3bf144422c51dd81ca035410b51db8d4a180431e51d9880e13128ebc119034a06028eac6f10e29474e7fd826aa3a316740c251cf83ae046c0a451cd882a1b628e5c01b027d472606780cd080e016401951c785d209928e2c10100f5470e21f80570c35456e0df9162a137083429585eaa12f143c33c8415098d415610285eaa04321444208670a01b01a484b4fdf80d609b401480e89e7b1bbc3894f078d36136277bc49f2136128a74dc04b00f9392e2c78fee9bef1bc41e487169bbf17ec86a915b0d0136f625f84ec9b4717e430a483b901620ea495c5b92042211a21bc69f0be619c2214c429086e00ca490c05501712226048808f21b1192e68c8f1f08d23c82254cf0d1e4619b47954291918e0a4425486ff0c961c06503865311f112a614884a90c97198c32788f089530a4425486e911f112a632986e9140d0a4637782910cb2198c33088eb04a6234a148c8c70dfe23e432e866513fe266c129c5f920a908b637586fe812f025c495817d9bbe) (ReplayFast.packedGroup 6 0x429e2fd8616889b0ff42265039856a0c5238fd11b0e3d408e11091c69d2f19643278c549b731a243498691183136b66d68db91d2d35ae32d8d6aa01f196c328866118ad3dce7b98ff38c9e198c55f4f739586194c6024ec382160c8271ecd6b1802198c55e4d6b8cca19845784d5f8c8e196c32c8c0497fb30043278bfc99e70874177825c999b16dc7f94cc18db21024648c6050065323e0f281032045323602384770c1e107a511d0ff07b126de0929038930f181c25e86808ccf199c11e82411445199e5068245143514c6320863d06d6055223ec2f704d90efe38383be85b301fc03e80d5044b00747df41c98a6a126a08bc62b23c100960e48025022e11d4034806708e233520e4c11708ea019c01280690392045c920846d19a5072608b8475044a178c0348067004a045c0e48461197e335c923847d191e0b64646447d8a0201a403380cf002a3b0c8a98987199a13342708cbd07fa334408c81a10b3a12bc807818085b301a40338025044a045c2f18cd7248e32fc0e480dd004200fc0778467199a0b6415983ad074a445c0ca87410a9e32f43b4918923ae11ce2ce8cd085b3019c012806900d6330c08b86270a0211cc06f80cf0a2a330485e847d198d08960128d5f00d2019c9118cd2804b357c01289b70392045c0ab846100ce35ac90b8f72804b429c4db8473022e0724098806b00ce45e40ac8531004a08946798627138a15ac903422588c201ac03392171a46189c333402588c2009400a822522e21102112c61f00da01ac37786430c0211840ac85310a9e04c4035806700ba38f46798d011d86137c6488cff240e0b6427d886503be33d43fb82249c7b038406e80cf004a485c1f9820f1c7a06ec275918f8b56132a298c6fb08c216344c5856b0a62270432f88d68a630384067806b00ce10e48fb8531138a189c691517982ae07228b8c6ef23ed42f610e91e8a14f11b408b4f75a2f21782168c39505a1323e0428083010e037c06e80670042008c7ba8c8f192e0e6415483ad03293dd60428089019e019c00a898722a6138467542d981be0374067806700420fc418f83ad05b20e940ca92250cc222ea7b9c46719f536b60d481a11b5926de6af81c902b626da744c3b10e2d35be1f285e11acf20cc3f049b7839226dc677c1310ab9329e36786d706ed26de08b8461039204c4239806702ae340c927806701ba033c7448d6723e635bc901856b041e06ec4db8cee88e707240338ca708e605640ad8d4a88e7329c08b806900ce33242398e7e994f0724098920900ce045c2308069194e33242379217241d329e03381c902b204c49048461242e329c6a44ec381c2033c8534d5f88ea045a43dc4df0a65045e43d81c9022e05646af4e8996463e726afc06d00d23a2243dc4610392045c43d921702b201b40348d5e9d0f0c3c1f24e8388f645c271ec0dd019e071c107487b8392045c43d81312461357e2408e86930f03740678021002a070492280b090f7045c0b181c88a2b005485e447d87e20c6208bc06d00ce07240348d45199e11f4741806d00ce261c6af8069199e045c2308e3d0a2a47cc6ae4515a466019c0368069199e0fb46a781dd00d6347c1fb8d3905c60d2c43d80ff0a2a406c434808319d206e464f4e3d80da019c4c38d5f00d2333c2c6811710f6082c1c2487b80d601b40338d1f00d2333c06e80cf041e08446b083f707da178c0ef8d391a9e357417180ff069613dc43d901a930f019c036806902b6333a23ec06700da38f46ae898708fa357a4c3c06700da261c0e48069199e35140ab8cfd0b1a0fcc1c24e3d930e019c0368069199e072471e8e8382ae33f271ec06700da01a466785e31ac215846af4d418c2a263e369855a930f019c03681c91a8a019c0368069199e118406e80cf130e357c2c991f31aba055c67e821706f23b0a0e4c46101c2033c0e48537131e3a0c03680671a5735ac6a984771ab90726741898f1c7a01b403381c91a5633f49248cb29a57019c2338cfb0bc635aa112c08305c603c43ab41c9a4a6173c741898f044a1184036806703aa3dd46578d451a8614042318d491ee634ac0e48c9a9a571d2c07080cf00ce0174010808301de010c3ab82ef05d214cc6a08d2b099a02840cf81a3231e338a7b9c06700da35140348cc90ad614047b94f759d0638f40368067247247fc65941c99eea072291cce3d131e3a0c112858d249a48e26b5c46d1ad548e6034806708ce33328ffd23923fd494e741898f00da01ac0338d1f08ce3472741c47b1d0548e62c69238a47f0af405152178bc647ca741c475131e01b4741917189023da2741c46101c2033c29b806d131e11d471e80691d06178c0ae8ed4931f38f41129217247e11d403384610aaa038406780691946263c2b58cb70a6216348b8523f9c7a155491f524780d2019c0ea81df197d48fe1129217248e48fc92984750ad6077c2e7850100d6019c02e8cb71952137c3138cb510ca49563f9882b0b95494e034806724a311d4651523fa48e485c230847500ce0384067923ea48f11b490bc06d242e491c71d806d00ce1204659524b8376083a923c5551c79485e71e92410aaa01b403385e300d232cc6f4815d1c213f163dc8342936f16b42ce89b69ee720bc2e54f638dbe1be271ece3d1ec601b40338fc49ec711d40368f729c7b3d8c23a8f6300da)) (q (ReplayFast.packedGroup 6 0x154842427584ea34d29c9c33300654e4601288d0a71f0c141364275850209d468c538d9efe00cc09d85589a6b3c4c8fc8d348243048409186d8a7171bac3215385a70a3c4c13f8d348f3b08843ce538995d6096462853878766432a9c2c27d050e34629c1c54b098d2d065d6814716814d5636b8951031e4d529c0c5270bc94dfe2a3842b0aad4df61228b36a6ab1b5c88093550b5d4dee2f88670a6f3051c73f53778dd6164437e53758a56148c07453738b0230aa9b8c57918654dae19390490aea4dac2ac536f876246a298ac7030b6a4c529b6c5b526d704c47f14c918c0632429b4c42b0ab520e634c82450e5a184641c8fd906860cf409886c90c22156a9b3c1fd028e394a898c57922614d9632e8ae2a6c71a643458b38a0a3414428f53618fca1d024e3c6e1138d41361f0904d1f0942de85b8340a6bf032c41585c6a6bb2b1c2da8adaa6b70dec48351998b6615ec8cc8f7ca6b3146c7ba53578fb63a1a308c4190c212cc63448b30a6ab12ec78c51f3861e47ca9a2d3450d794d4e0fe9268906f1d9c41b53518cba2a9a9a7c7050e0631029a6c65b0cba29f23b0c7b10ec14d2e28791cd099549fe290927ea13301b484c5035895640d29a4c4ab09b14d1e18291d2a2631b7c89853458d3a20ea9a1c3010e314d063318a8ca67f04a40a8533d8dde1c5240bc8171ef91f0625287c0a36b0c3c8da533b83fa223299ccb0d0cca29fa99bc3b124993f4e29e85bf1fa54cd611e8ae2a6670c141355331847a2bda997c239265b17e430c532b864e0d3a994c1fd07c94c9e3819048a2df17e48b746c1a2961ee419e86c50d8244da992c30b07bd469e0458091019a036c8d353238276156a990c53d1fa517ce2f9869f0ce54c7e2dc85b30cc22f6a5f0c5810b122f8278cc335066e00ca739ce7306963c6298ec33f0f621f6c7f4531b8e0a1c0c624514b90c2452a948d29109d92d7636f86e116b94c660af83e0a62f0f1c38b531590ce20647c353138a3616e4839531188724c3e20384c6a61b0cd42ff86d893db16fc4f68f7ca5e31a24978481d8d122072985c6cf0a9e1bf2984c23d06794c1e13393058c8618fc981c5111f7d4c060988fb6a5ff08ac12652fd8872368a97dc23d255d4be641a92f78fb60f9297ac1f925d206d2979c51b013a136a978c69516712c7e15e8342903b1a4c34a8b1e902f205c40e52ef8a1e20ea5ffc6590cc22ffa598c6950d222cc292fd25f0d7e1b147db526da4da4aba976c1f5035d4bae3bc877f1fb21c3c3628340a5d31de43bf8fd90e1e1b1419f52538b76494a973c53d0b414b9604e9222a5c709141208a84a5c34b842da85b318294b8661e85b918214b7e37992dd8c0a1b6296dcc430b66313a96cc24504822a2a96bc53d186d4b5696a8c3d0b6e29aa96ac5b30b7629920b8c07302e148d62ba81312469480e3d89202a4470c9c09b922303654b4e2a285571646101c02c8440a4bf44dc39686c124bd4b4611e8ae4a59f4b3c52b85b914d54b3e2de85bb18294b3696685b90b762952966cc130b7a299a965c54500b6015c2ad52c9865e1bb436c52c78da2190a962c32f074129ee122824114f54b0e1358642938f0c9c42989c6a583040c05852bf8ad6363291cc10b247106460c883d3257b16ac95dc6cf0e2d4ae619386e50d954ade3648670a56b08e430b5229a4523e0241dc6e90e25137626e883b0c214ace3f188428173014c05c52b1848a4abe193833ca39b104c8e64fc59f8a1c3a956c09d09b945468a8870ea5571b3c2d54f899f120b22954c327254d102e0fc840aa54f08e419e52a58a9a064c2d552a38a0e131a950c3cf253f1bc438b529d881a14342635229864e48a2810c7030be21a2c810514fa29e489294dc4df0a0e155c2a392998a8a132a94bc0d509954a56820833f064e2cf2949c5bf0e0a223291ad2350df14a46265850709dd4a3e0fa8f74a51b07d451e528b8cb2196c603495188762542944c11f027d4a1e88685e884130ecc1045285804a265a941c02512b94a06217813f0ab5491e36f92469acf359c1f249ed903627b293fc52901d1417682e86f8a25f1a2c897527d882a132a7f2cfe521a549ee38391a4a4f310c46d152778472186a93ac1110a6d49c62fc9270a4e707e40da52718dd618f2937cfd9068548d691a8858a4db090457b526b9b4a49a68b283e4a4cf00741285265a27a3f9481f52638862186a921d2431f0108261048f80887b10f4930c24b0c35497e7ec833ea4bb078c074525b8e5a49667ec8da4a4af1964529525383f206ba927c22f05fa0ac2926c6e90e2d49263488c58a48f15e489b524583f23dd23cec1d90f394906084807e8ba3018c2e8410589ee0412849c0f9212544660ef9118a23f0bac88f51798daa45e291fc041247d48e617b91eea3a3076c8e850d181e643428c6c2f923190a6e175829a90d713ec435486580ca21927d3c2fb1f4d479609291e4886f1a2421b509f8216427a894c3052251454e0839152909f03b442742d185fe0b42487c69b121d3f5633d8fd49f1f0bf47c752338c561c7a918c18f0b59489604280872279488e7ed833ea42f1c1c428520f848a0b22901c131068547fe2c585e4a3ef089c13551f39f120b1a8f4c3c70e2947861e491d4a3af0bdc13851c7805a0064128517987420e947ea5171844e09ba88bc6d50c85) (ReplayFast.packedGroup 6 0x31ac1118067197e01b472a80df00ba02f405d80f701da09747288d930f1e0b5c3908e4d08060cec36540e180ce01a406780dd042e32fc0368e55004a038406f83b105de4934313871f01f203dc0768e5720ba39446c9853521ee22ea2b3c06d00d601a4727856b1d810a0614081c90ace4c5c6fb89168acf23842bd85bf01ba033c03480670042005410b8cb9027e159c0fe893b10fa25922b3c06d00d2159a140c8e10af6227c0e480dd019e01b40348067243e0a0410b8cd5065625dc0fe85679cb215ac76f432b8dbe3972140c06900ce37dc38b893707da1b7c66a8e5c843315d472e8131229107fe0e488e101ba033c034857b03fe086490c8e8b02ba3b9c10b83ed0e2d07fe4c5802511c20374067806d00d601a4033805d03fe24dc4408df71ed625dc10b85df12ae07f409885550e0e0b0c72d8d051d8a3b8476c904104f603dc2b381450ade00f41fe87af0446279a0ffc8e10af63d8c36f885f10663fdc0ff888b0756262c47080dd019e0dfc48e82170f2107fe42c87b111c2009406e80cf00da01ac0338df71ed6085c3e881310aaa397449d887703fa07fc19f834320ba34147628ee11db20cac14083fd0e390a9630082a48fa301a490387d11c3205746f747d182b2058c72d45df91c203740678069042e25dc90381fd1c32056472d425b8d2624aa10cc06d00d23a047b385631eb907263748219039208644e5857b11c1086612d87d110a608644c588a50de2177a462c6cf13b9177e49b88e101ba033c03485de914b1f4410c898b139508663e882190dd2272a2efc21706fe4d9a10cc6e90fa21bc412d86ef14061b3c1be893711c216fc4ef80df01ba01b40358069114a39e4790834b0bbe0f644ee923b04323b32452c06b00d215ac9168e66913f01b40348f5b0ad639fa429c6e912ed1f4612d87d10dea1b6c378891d06fe0c9c9808e6a8fa31bc436d88e10df221843f186f504b60374067806b00d2019c0fe8fe9042e0f941bf8cf71d7e394c13d88c48bbf01b40348e770ad63d420ffc8610fc6217c41981ff0bbe03fc1f2479183fa3b4a1e0c7c50889096e4cb88e10392096c36783a313621b6c37886f910b2206c067801507520eac05883c11246249c48b888b0b4705e42d143c18db61be442f88330f22176c06e8021033a215c40a83271f6e0f041d887d1114a4c8444f47d180d601a40d081a913591e462d985bb11490f0619386db0df2215c3dd834f10b21ec482141c98dde23842bc81c91389096e47089970782096a0e4c02512fe1b3c07080cf00da019c2ba8fef03921886012897f086619244e043c18de21b6c1d58621028e222c6ee83c08c43248c44f832707811116194838e8783161c9e643bf8f620ca481f904110a600ec0998629080642d4009425b932e1bbc12d89c50caa235a12dc6ef11c216fc12d89f113b5096e47085c3132e15e41ed86db00d2019c46e86f910ae217c3dd8815106615cc22283bf064e0d448d4862904b2096c4e387070e16317c7db83c100721f4439e807502c603e42f043bf8db615e437c8857102a15cc42c87b107b6377431086db00d218ac31483bf0d961c4463a462180d601a463686210d950efe03480670c521b2c6388c5f067a0efc13b879119e5377637883290746245a46ec8e10b7e15944f8806d00d201ac73486f1124e096446e49f18d9e26c64f885aa932f1ba44cb86f1070122ee47080dd019e01a40108015117604fc10881f5026e37724cbc025132e1b3c010801513620eac94049b18de224dc3778a0311c20384067806d00d601a44d885350a363d647928e7d069618ac7a987111ec927c606e802107460eac0ca471d80761c7488349e7a2ea01d2470c9e711c127ae036806b00d21bcc9dc86d506ed279e4f3866313e1279e4f589e70bf201b4035938a93cf19744f353e58b1e487a4f5c65313d54f8e219915ca7c30c0411b91e6a7bf18e49c7511f83b2447a9bdc0af09d949a6345937aa47f03c491f459f8e0a167a835c2f320d540263159009022d2c7e1608b1e858749a482042c18e120b0416192f6963f20d439687db1fb22c7c1f253dd8b6a1cb29edc6e90e260c1c92653d9809601ea9ebc58b0bd14f5637786ad0e294f4e088903ca7a333347ed9040a79f08349e553cd826e3eda9e5c3cd079603a29e4c6890d263082719ce331a96056473f53c7809e01f29e2c08b012213b29e1c08d012216ba87ad15521ea139a9e0c6cf0da204ba9dfc5fd085a18529dec16302ae331a2c4c5810b1226029ddc6370db14ee63798642a76f15142a4819ca76b17fc1248616a767079c0e55213852a451a162c2950589382e7058cf7242632ba9d8c43909dd4c9611e9324a75f10b42a3855a9a07024468153ad819a036418c53ab85ea0bec34150858bf6185c84293a980b61852868c04321a144960f5819c9bdb00b48924d03880e00ca65cccd51c2e32e40ae8dec99ab340c66a81631cb1340e0ab81591a054e9e336829c8827104c262510386e6440c1b753a58da6186a992d32522ca40fa9d1c4bb09cd3ee62a685a90b56131c0c68fb8a74306242d5539f804a09d4468539d8d9e4c129cdc6f31a6a1b628fcc69b059509d613a8d0d23f23bb28cdc32923352f862c38be0a73308f481f539786e64e5609486d8a72711b42408d44a10b17ec34290610c2d34d6198939280ab)))) (q (q (q (ReplayFast.packedGroup 6 0x172c07787d903360eac01f85cf07b6055c41c81ef010617ac22b817f19ae333c70581d500ca140410087830f021dac3a188250ff2027c0ff8cbd051a0a3c662836119960b941f8888086c307ac1ce9108851f0bac15b8ccb07d62202146c1d51f3a16542e441ff99ae05cc0ff918908e505fe2c581ef0bd6115c2a785cb01de1f640cd803f0b9e0f6c41c808323ca462414681cf04021e0c3c0876b0e8607fc0bf80a1013e0d8425380650ff20a3c6a387858b3a3532253cd610b3a356a1b0c4a71ad214046ad428f85660e1c16f828f06c234cc2ce8d3086c30aa4016823706c20542146c0ef0fb247942e58839007e066c04183db0b9e33c46748ceb03aa019420082010f0a1e0c3c087432322027c16f82b312461c9410d828d19be0e8c154483982c6172e0f785eb0b96073c0ea883923ca38022e5c0ef0fb2066c1d581ef0b9621e401b85e90b16163452983db0b9e08043c2873d0cc601d243cc1ef0bd232ec2c5854f08ae291c659856b19464794652881f2312237452445cb81de1f640cd83db0b9e21e48f288bb1072080448e8781194632ec41285010ad6172a48ec475117747942308457124d21e6230845701de1f640cd83db0b9e21e40e782010f02209448e881f1c7e3e7471c84fd117524761ed80ef0336173c3ec8879039e08043c1876b1256494408d81810b2a3e7448e492b87b603bc0cd85cf0fb221e40e782010f061dac40f8f9d123a0604491c1151bee054248ec475197623762ce8cb4917716742e4487988c2115c46e483983aa07446f7419b90721f640cd81a303520f9c43c41978b2a065a41cc1ef113d066e0f7889f033606a40d187d910f1066e1f881ef0bd2173c3ec88bb107216342aa846108ae24748f2819f03520ea41d189230336249e659815d1bd1066e077808308ea328c65d8cad0a0215ac172819b1f1e32ac15b8661164d248e65884751c69066e03281d3019620ac0ae8cbb195215ac1a585c7203616540cd491d834606a446ecca508ea37f2452c48508ad20e60f78839113f15542f44839835206ac0d187d911ba15642ba858b0b1a0e8c1d488a50872247458d8c01113e20e248ed25f122f1a543488b14914b06a448b88a5123a0cac5c1491d813a0cac57f491797b2027458748e181a2039429948dd83de153c2f448d78a0e4c3a45dc1ef0bd5229658d809d17bd214e00c8852913f3174633815d23ca3192445c32d071d21e643c91e51bf122060a293bd195921e60f78e0a8fb307bc02787d9021a17b42c5807c90ef021c0428da090a700bc220480182ae35fa3ecc1ef009e3e7c03d84950bd91f4608691048f7f013430a82508f7b29a40fe8a3e8f2308bc17e826a8ed3042c82747638a1a103422f4751a256112c38ec00d00223dea26bc4d70595188628286a08bbf12fc2d7456f8b7e45322b4c5690adb2c843318a7e8ad34ce453f86531ff22c722b3c6d30b55090e121903e888f016c681440389c2455a1e0c835077f1f6c1bbd33707c10cee383928e85af01bc9c2429f8d121a4c566429d83c60234088901c81ff078c0ca40a5880213ec032808903ae1d5c82f8803205a1d0c257905902f20292003c66d05ce13fc2688007056e001400184b1053a1e7c400400789a20adc33682e701fe13fc00380a30e821e6c3f2829f02f212ca140c7f70025098602f87508477023c04582dd1185088e2678c8c843313ec200844883ff04640e781808393077c85f414582c605746f141398bf61a0a070c3c10fb5017602e88e101ba033c035806701c204e44b0821703fa33dc75f827f11ad04e607081ff241a4822070c05d01c2272c0e4814503fe086409c80e1070108661e4838083ff238402e80e11396161c0e481310e2e0f1c1e4894712461b8472e414581c20e1209cc06b00d20ddc4f586d7138a18842ad40e180ba00949f2897e817715d490f405d8176487c470805d0af6051c05d805d068a01a41c08e7e8177017405d81470392262c38b83b111c216fc3738025064e0d3c3de87bf0f8a1f742c789830a8a16ac0b9844512824c5c7f4895c817b03dc03a40bb80ba02ec0a3834500d601a4033838111ea332413f8e668177017419381470aea072474491a880bb00940e488e10042008c0ff85bf0502017438993171bee247c4938339122e163c012891f126e151436f82190b521b64217909680bb07fc14088e10af616fc012806900ce01742e981fd1de6259448e8f6b1276163c4bb86df065608640b181570922334a02ec1ff0502033c06e821701764a0c48e8f6b127602f42c7805c817b01b40348067197e15ac67e405d8e0e4a0c43c88e10b7e259406780dd042e159c2bd85c1004a01b4034805d12ee3e1436f832b043221640ac84330f6239544b6903f0aca08ec1df40bb83fe033c06e82170ace2384140857b0b7e170c012806d00ce008400a80bb0ada15ac0a28cfd23fa0564708813f0aaa3b5401e827f017a0dfc7b580e101ee4174161895681c3067c036806719fa037c01180750e721cec3b490110e8606048038e911d8e06f41548db50566027a05ec58f11a102ee0ff80cf01ba085c2b3806900ce32fc13f81ff019e037410b806d00d239542b2856900ce32fc63588e10ace15ec2e0802500ba03847f487dd0fb21d8c111816b027204cc05d80750e72404412e82610182111c4f340bb80d2) (ReplayFast.packedGroup 6 0x6948368e1e82ef02440458027011a3bc46e28ea3034a41b471241438116009c0468dc31d423bbc0d2906d1c45028e003808b011a028c8df8d9e8147100427d8299052a0a5c02f80d70102009c04680ed006e05dc6338fc301461d143928143029e391a0bbc17502ee1ca2052c08b005202340e583ad1092155430e4007834e095c05282410e021bb47e784a723f6036c06c8aff0d5e1e1401480d904da036c0668535000e23c44ba89ef13560c4428d8d3c800f001c1448d268f0b469c148c4312789001e0478291012221e4045808d0c4a188c0038ea085230a4431286231e1d0a4679f86271e210a263138d6284af069c05280d9019a0c848fd8700834f029412080d9019a17e49dc8257034e0c2419091fb074648f447c895b04720a243cc903e834f129c57f808f06ea069c1488a0b11f2256c48a830d052a34a2148c0170052241c90f8355049a45bc2a7932c834f0dd437985f915fe022c04782dd0c2a0ea411c83ad034e241c37e83550a9e45ba0d3c08b011a282c47c895b12f622fc38186890622326467081a71291029605291a30f0a0e941484785a36e029625380a48ecb36a43c340a5814a1e141d283c7002e00a4126876526b624523c2c0d901ae0a441ec47658116023c078c99701e2324c15a8c9881e30adc15c8d0a814b090457f809101160204047808d1052129c3b2887f1272282c4bd8a070f0a46e44ad8953076633946968c9d1aa234dc6658297052a0a6407884fb0802075c08d80a501961ca4255876f013206023c2caff01b224cc3c24a0784822bfc505870312f624e406c808f00520234503827318ca256c1d083a50dae1b541d389152786185c45f868f13c608e42db915098cb254c1d986271a351d9612080d900521ba43b285f925851d963b28aff01b603643574c5f8b7649124a9c08f011a34bc6388ce8926747dc91e482987460a42120c4a70481025e06c80d7012e0f62413c6d1222d1e16320808f011a0e848bc92c68c9b35dc3078d82894f033400b8fae86eb023c04683748483023c046882904820dd61e792c4848320a43c284a704821934313834501b2022c00b808f00520234483826d04a2341c68a8cdd192a087c15c88271a36447c1ba829a904f0d6c4138cc28483036400b808f005202344fc8a0712a647ec4ba826d11e20944120903f19b6342468387b1071209f486448298f0a129c414862713f22724313893301ae0244013808f02aa317c0a38cc519a213ec200844b0fea402c32e902498bf197c4784829804e035c06c802904e620a40aa8cc2905303640148273104f34940468cdd03ae0244690840109f600ac00b856b0b3a1734414882720521fec22484af08c2119c26684411a391e163c28c65120e31d41bc8c5e98eb241c32280d9019a022c00b808f00520234128832105ba0dec9628c8d1a1234a4497828311851e1663a80911a8e0234671890722021e144f14c75894e319463a8379078e231a432c8652122474263ac08f18ea325c0468cdf06f6187c1a2835b198a046c88c8d32992f191406c80cd002e00a4190837b25420944646c08b011e0b7411d865d13f6242c14a894e847723cc11d8295119131d690f80d9005231d4809808f012234c40468ceb0c3e036406680811a420ba41108d6903b614047bd827d20ca34ea63ac0910116328406b80f31b6e35941f6903298cb46ec4ff4997992e342415e8d288c8b1bbc3008996894f319432284a698e30e246a744a7811a33a404884a698db0244045910113c612ac4da852709d51916483808b01b2033400b808f005219148fd82511a2231b419082dc98db022c64f808f1a5e0ae49d688c3050634e2322c61f0c8a317e1d188c68c8b0364014826b1a3e005c62f808f1a5e09e4322902f204919160478d2f04420234674808b193e036406b82b90c8a0a6c1c3923698cb3194323865311d519364ff864d11f1319e25591bc894f16b425389e298cb23c406c8017005209b468f827918bf09446884c5d8b1e45825ecc031005e0ce24c7c439131e411a58ec6ef25b92bfe047809121a92b3621f926094ff17fc124904694d31c0c3449136947f16ec41a44b98972139a501d2e325a22caa4f8c4e52241277e34886931811128608381010941276e1948393852a0e4a4e5c6010d05271630089c18d461a0a4d8c7071f3126b61b7837303da4e5c0a749978d4618f24c5c01b2185260e21c861492cb0e144b0c6a323c12576084821092af08e482349478872155a49dc6a3107524de25f923092571bbc351863e800f3cbc7988f17000e370a25dc11f024616aa20bc4bb082d249e31382ef202d248e2819232923b0fdc84a48fb81da01d246ec301056122ee9e58716913f179408885e890f321e479686231e6521e631386251ee120e641c81a5034236ca41ccda703523a3a3c3c7871b091e0e3c18d78904b007403d47d99b1637fc0d18e168f5b37ec0d18e0e8f0f38440d18dfc8f0737d40d18e0488cb360c6bc8d850a0608741fe84652011172e3c085cb15e2191c57a47818cc619643278aec8b9719743298c5688e727fc1228914851f23ec074420184021e1c3d6428da42a05a40ae8e7e83ff07fc0b4815d1ce907fe663815f1a7d066e138826d06be3fea090c121027d05fe32193470c7900fe0f7889f007d03be11b82a8807f07bc2f4854f0b16)) (q (ReplayFast.packedGroup 6 0x270a148c575227e162211dd1b302eb10e49e240d9800e198c0a2808b011a072c1d68131074e0b5c0ba8695235e2bfc06c41759fc60ca44644145828a001c32c86630cc223ac14888d2828b0d2488081ef000e035c0668375041e051409883a7075a0b5c0ba86590cc20edc11d896f0816257a1dbc13101b2102c481423b861e08ea0a2c375220207bc2398145094e167c2da87050ad246cc1db84ea8b3f47040034569894e12ac275c0070cb2193c4fd888913f1129e0038659134d11ce003910108e615a42758aff000e12ac25345698ad2001a239d101000e11cc2b4c66311bd11ce003847309d7198c46a44738e0a2bfc1ba80070b6a11cc253c66311e511ce346800703de198c23992f9119d11ce35988511fc6210495b43b790a23f8c97c88410d921acc33843758692082c1ba83b7002e009c09f80070816198409b88988817162c89f43b795fe0fcc00b80270692082c09f910107d20244717808f1c5202346fc83a31c5a0e244a68945095625521bac349041644040f780070cb246cc45889d91bce04dc9748ccd0746253a1a4c0d7019a482a16bc7050e0e253216ac2d5134216cc4cf42d58b6a16e44e9423b87ca4be43ee885b04750a4e37a838484af162c2ac423b847616d47c2899c84773e144dc417591b6243c2b44145800e19644b740d9800e19644854007800e46f400380d9028a05d44ad88bf13ea16cc382808b011a0ca412b81cb075a04c41d5891512f607f498e8b1f04750a262fc92b484af001c0a288bf01ae033406c83ab042d05d61d388be828b001c06c89f503ea035c066819f042205140cf8027002e023409f81371be105164fa81f501ae03340cf8211028a009c00b859d027e04dc70c4145833e02440458027002e0234749813f214100ae2df9072800f001c06d802b08be036c01580071ff23efa0a1c2b9056e387206cc00701b600ac06c8fbf26ee117a06cc1431bee0b541d8825702862224505897b01b20334048808f06ea256c16b82932202278c0ba8289136a16d40a24289800e024404584ed09d6121414442d784ae22245058c6d05110b5612b81430de61c5a149c915063e0c3c14a8f3a82870a4c0a188f88527095c00380db01ae00ac0138a0b1f7e273c0aa8293075622fc88089e3074631b4048808d12b6231c0bc8eb28527282c4bd89390dce036406680910dde44044f182930e2a18e416a83b312b60e9448a831f061e31b473942d592f605d406c80cd0122023c04682d5122a0c7c1878e711e6e3ac47a58f15069219bc2cf42d581220e944ad81450b6e16d445f89b5085e4dea149c97b0e0624e406c80d707620f641d28915061e046c86585b508e649e44da42899336199447c4257800e036c015845e8477022c047808d1b3a0e246d741a78da21b5431e41758d221a244ff8aff14150516383808b011e26c44a4830904720b7208dc695230102962dd840a803f11d47414007800e007c0528285050e0a2437681a701b2033400b808f0052023437f811b028a0c6412682571d323bd41ac83891df5051637686ff050e09fc06b80cd075a083c0ba82d5028a1bf4143823b002e009c09f81f3026e38220a2c0d7019a083c00b8027027e022c0468895026e1e0c704835d028905d606b80cd041e005c013813f050a022c0468175112a0a3e09b89bf1be505d637e828502ea08ee039858f113105d600b8027027e07cc09b8e0282370a1414380d7019a009c00b811b074a0eb449f813f041e22440f981371c120b54701411b850a0a1c02f80d9019a02440458081002e023c014808d0632093412b8e991dfa36ec77a8eff04da0d741ac84fb080203b401b88891cc24b1477d895503ae046c47f82eb05261ca2052c289014a0dd446440a5834e0a24376828f120e0d6437e83b1119e0d1406b80cd0122022c0408027002e02341c380a5075a221409f820f03e604dc3b2891b1be235d47098e0509f605d4076862705d221d2052c0d901ae033400b80290632230c12683af04760b5c052423b91920ca4475892f067a1ebc3e190d30476191432388f0851f069c144808d011e4b1446487070dda035c0668027002e0ca41478131027e0cfc8808fcf0f72237c4728217075a16cc37e88c30e1e029434c88ea851f233c06b80cd01160234147888503960b5e7e78216851f035c066808f011a067c0f98137041e37c470383891c190a2648381a706f5095e06c80cd002e00a418c824d0145069e8fd8828814709fc14382851dd5007e05183ab000e23e400f897b014623e40a18a0b000e0a1c13f805f01b20334048808b0102023c014808d034e4b144ad83ad0632245414a8f0b1e763ce46e38f3704da11d427d840101da0edc1da861f2055069e05188f90286282c003828704fe0dd44ad83ad01b203340478319122a0a5478583591e69028e00388f9050a0a1c13f80d9019a005c0478029011a028c4ad83a3034e4b141d28319049a3bac1ac8ef8834f001c47c80a312b60e8c00fc0db01b2035c00f80cd051e0df419082d6814722fc47c81431416001c142828704fe036401480a304da09ac37981a707522454120c68f058a36443d141a792f640fc3d787b10f861f6c0d382411d121112120c38907bd069e8df926482ef16ec38381f925f1050e57f865d13fd028e45f814302ee028c0458027011e023474e8dbf1dd2) (ReplayFast.packedGroup 6 0x13e427f8d851b12361c22bc48b1f69098e312827f05e207341318d7103ca35d407a809b08c211d423d84811b0a360c22b8d8884c70bc40e6815d1aea078c0f38d731b0202141a5826310ea1e4c07b87d320d635f246dc15d1aea236c6bf49558ad6113a46dc0d101c61acc7d28d7c912300346bd84510c3e467a3f3c2cd0639171e1a2826a883f3ebc64542e1800e107c6c082e1112235ea264c22f0f22225401a441f85ca0bcc20f42e185c20bb420fcd7d1b1e044c2859088806b042c17b826d1f5e1bcc6b882331aea18dc00e8035009a013c3268d7f06b236044d58d831b1211dc1198d7501fa0184085807f12aa123c6c284f507fa236c3f787f320521f9c4158903083e35ec26684cf23d613246c685950ba615ac2e349559b12255424c49ab846635d43e8899782be362a4bac26b005a054244ec10f1f2513ce27983ff0961110e18285110d5d08ce4ba82331b0a22c444e8d8b088636247cf8d7f213a3ec4326801b003205346b88563132e09b49c782f7133f26746c74997a65a2b524bacd7f116225d4084909d1aee0a0c6be9239123a0d7c38d4233916204241198d7f213a01fc6bb848f050635f491c83f706be1bf41c242338466265a412c48d104a3e82119c8b10a2208cc9ef49979b1e265c4cf89a78a1226863588d88933f22c40038109211226763598d7c932f22c44ba80e301ca08cc136863b0e3526161a590070f2e1fdc2b1844c916335e408488b11b1e1acc6be8fcd00fe3ebc6bb804f04f222746c586b108ca25f62468d88916335e408488b11afa25f46c2807f091a216a4bec27d113a362c2218d891f3e360c1fe84710c4e0b8c0848faf213a00d46bb864d043a430244ec7d1113a3622458c2fb021222c419049759afe0c0c1ac91ed1f61256e230847b08b210146c1479b85ee35f418281498d66363a007c2f71afa0c14456400b83ba01841a580090fe2406c81b800f04c90026004800b02911e2e132875d239d18de0e881d304ef35c41b38d80848f035406880d3019a091c645810d121622a46c44247843e08e431c8d850c3e03ac06a803b08ea0a1403a911d0e721cec6c3879b04ee1e2c6be82b522da091c334864d0d76101c6c484df098d09de0898d8904ee13d427c8d850c72363a13bc10f1aea044c6c480eb01a200ec30f808704ee3614849895b05d60bb46c08d8f0c6218dc4ba92bf1ae125d61b3815512df049c9ca495b80be05743fc8d71039e074c6b98d8106ce45a213bc1131b1200ec24088a30c3e1ce480882771af2255631c889884ef087c174827704bd254e0ae8c8a929f361c3b18d848ed305743b4494d8ad61da24a2d0831afd24fe6c4917d021a122c6ba8c8b02d2362a49cc4f91b1124ce6bf90151aed24be0868d89021622a248dc6690561243e7cd8d889217019c08580e89207021c17587f091ff0b8c1748d7d211a35ea47cd17d11e713dc6c648f1881a3e6a475c40922e523966bf88df86ba35c246dc44b22d6187c3138d8f1af24e3c46bc01b1f5d23566b888cfa3ca35ca463c4631b06013c230807c91871ad46be45e78752179a3c4c3eb1afd1da60aa8d708bcf08bc113876905b908ce01482271aee231c117801b00f608cc24486190c9a23248448d83008e123401888c31af6086c46782b3048e1e243cd85e703ce078c6c0829b1ae5179e6c48d8b1aea175c2f38ae4919f089c117801b1aee231c03d823309121864326909f119335ec6bb8d7d05ba0ad446448c7846608bc6bd823901aa042c6be82dd056a231c24486190c9a23261418a86918f00c47df48c3891e22e67df80d500f522d62808d8c91630fdc6bf48ad8d6a363a44ec89d11531aec6be48a381f201d244ecd7f11320bec0848fa491331ac46c744438212110c28985751132126403f4899809e3ec2235c46f08d6118c6458d8b1f5a360a44ac35d1afd22463c8888986b235fa442c0630eae3dec4018011096921fe06a82ff240121e604389ba8f07137c46b409b8c4a1e0c000c0010016026a42dc6bb1b1121260e68152905309e47e68d768fb3001c35886b31b1235f417c885c862b44cc2224201862a0f740e982008f473b4467b81611ca51e663cc82b9056a36623cccd95056e39823c3c7071fc5133e2678e4109a63622267c4d5099e361a3c2c3fd22d51e0e178827f0e991c06288845e8cdf16ec6b745db8bb609fc13c8d0c8bb73bb41428d188b3f3af490245898fa2028a275c4eb03fa07d450744eb955a07cc50c44a782560652051c4eb0146129c27580a31a1515a608693d88a6729ec55744eb85060a1413c8d16894f09f4683447383fa359c2ed43b7826e49aa1bac04f00f50b56085807e85231a3498a40e181c20f7a11dc703248d05162dc935881b3146c2f040179b5a1f62003c0070cc2193c148814505aa440406c823b22020b540138017027e0dd41db813715fe226445c88b524f2102c44e88ad0956146c4f688a2876f0b5411d925e86eb22a41a4c13724bd0b56880817505aa0b5c4be85b513090b5e219915f1bc1051614880070c9e198432c8145131a27e41a4837505ae497a1bac08b011a04c409b81cb11610d2644491ac85af44042cf85b5094e10bc9e24291800e193c3318659028a0a44475857501b60334880817505aa17b42c085330866368c4e44291800e196401380172202036409f82910b02))) (q (q (ReplayFast.packedGroup 6 0x21946c640c384e60f3c8f392c4818335e417782e91b0235ec1ca8d7905c635f4005802705be03044858c8b05de3604010918d1aea03a41748d7b05e2363c01682b106260c5c1ec83330ac204a411840c19af20bc46c7850f1b0e14446c284011b1a00842eb8d8905d235ec1718d7d05de360406480c50186030416f8115005a1a9c15582b1059a0e1c1ce8d771ae608742ce91d10eda1dcc392882f0076172464585d304a1175e1788d8f0016142c47f45618e2219ec36c455f801625148bf44cf83be076c46a447f829e35c222bc2f10ad618ac3c5444d85d635ea1abcd8103ba35c40ec88ce84c7002c0a740bd84f602f2112c51100160bec003890a84470c1c085906483e30bec81e414d829a35fa0a0c2ed274d0416086807e806b002c16f82e7121635f2005c0351916002c23081051b0a03940688224806b002c1ab8d89020a3614072847f08f226ec6c5400b86ae362447983571b1203e411181411aea098c64581f11b0207b46b8800b06ae362407c81051b0a00d46bc81cd01a2057c6c5848f0ea60b546bb90bd1af907c61318c8b020a361407280d1136207c2005c3571b1203e40828d85006a35e40728089010a03046c38d73081a07a40f58d711b02363400585611f7e123c6c54263828235d413180851ae607a4118426386ae362407c8223006a35e40e6827f08ae1d320a0c3571b1203e411180351af2073445881e303ce322c6b98d81010a0bbc3a6827b1afe098c6be8fa71b1d03e607c80fd028109461198d748447187c0828d8506ae36242268c8b046635d42af8489091e360c6c585d704a204146c2876306ae362401a8d7900c607340718d87099e0ffc28f8811101e20343f487fb0ff2088c25882e905c635dc3348d7b1afa08a416682aa8abf04146c280e508b9113630f81051b0a00d46bc81cd01ca157c226845922aa10146c38d83011200f413f82608abf00d422b8d78889b187c4d581051b0a00d46bc81cd090e360c13f803d04c209460448250820b00d46bc844d1ae207b46c082ef06ae36240f28d7501fa0414645846f09ea21a413f871e820b249c1ab8d8909ea11346b881e91ae602140e680351af2018c0f28d7501fa07b46c082ef019620ac3f890291b1a124c6c5855f0209113695f844c8927118424a90b11b0511361ab8d89089a35d407e84f5006a35e403181cd01a2057464584931b0207ac6b9808510d225d43f89029089e118403f497590d20d5c6c4844d1aea36342e984f5006a35e40e682e31afa25d42309255089d25d62268d7502ba0b546454869806a189c6bc449386ae36242268d7509ea03f401a8d7905de189c005444d86ae362427a80351af222c40f181e7191635cc6c68d8101f215ac4344357806a35e41ab8c8b138635f44148357191608cc6ba84931b1611340af8d70889b270c6be83571916113401a8d7901a207b47e68d811aee3ebc177821d003a26fc12f4493938635f41ab8c8b092e0b52226c7970fee25d41ab8c8b006a35e42308497091a124c6c58d851b06189c226855f1b19270e1ab8c8b046635d401a8d79039a09f417180fb12ea11842468d850c4e22d43a849bf8c3e189c7d08d8492eb0d5c645892781a201fa48ed0791ae90f0e1ed83c286af00d46bc891d06ae03d46ba81e51ae236340f38d81124e361407280d120de26aa493c34b04fe189c23a856b124e00448134357923a00d46bc827f039a0d5c6c2862708ea1d4422bc2ef137e36021abc0351af209fc48e81cd08ae361c044897504c626ac6c789bf1b02270c6b89303005e0d5c6bf49c385de0d2c43a861f230d26fe0f381ed046235d24ddd1231b0525d624589aa813709fc178809a923b36342808d8509fa361c22bc4571355235e0ae8d748eb30ac4265838721b509463b18d86843703ec07b81419aea08cc6454035806a038c4ba8d7e806b0504128821b00690e864448d808437034446b41418282363c1318c8a828335c4071814104d64f7c1a28d85006a322c0ae8d751afe078c0f38d7322ee36346c0821b039100d66b88233006a35d46be815f1b161f4442d414181a2006c7d78141191608c60ae8d708283089c1178d7b046205040688d7503c6079c6b983a11b0235fc1c4891d0eb126e624080f909ee09823accd7b1aee35f416e82b514f1086e3ac875f205a1fdc4dc821b044e08bc6bb8d7b05360acc15a91931af926e613693df0c3e3614280847512a926c62478225844a01ea128c0d101c647ba0a0c1411ae20344071825119163ebc00d889504d509460a08d7101c635fc4d8835d23ed05060718251068a0504645826302ba01cc6c78d751362078c113919722ee36349ef861f1b0a07242b585010ebe1fdc227425181a2038c135801b044e3ebc4d88c8a828326e41338141006a35f41418d77009a09442fc87bf1f3e216a4dcc0d101c6235c13649b5863a35f24d8c2851aed07c66c580d101c626ac64582331aea3ebc0af801b1ae235fc0f88d7906ba09aa0f8cd8b1356322c1198d7502be35c40f48d73010a072c0688faf009a35dc02781cd05de0874326827913623dec0f88a1b265a28724d8c9ab191603447d7801d01ca187c313845f1b0926ae6c5917f02d207946ba48db881e156a131c8db1aea07948bf82631afd236e0b48d7f1b16098e3c980e304c635e446d8d7112eb0d744ba47938a06) (ReplayFast.packedGroup 6 0x363c08b844d00f601c46c783051af2018c1808d7b0032034c17d8d7d017e401c1a28250817f09ec20f406380f601c46c783051af2018c0928d73060e36041808d7b0712088417d8d7d043602fc073808501820454017878f206e40b43b587f10542061427d86690189045e03d80711b1e0c146bc83011af6088417d8d7d04360c1c6c080e7024a35cc09481270182187c3178d8504fa175c3ca825e80e301ec3598d7d05ea0bdc6bd8d79059a1e3c038861f204a20a413f8c8a80e30b343c7807b0d6635f417b8d7900c604946b982f51af6088405f808501820e5482f83171b0a045c414807119150c5e03d80e7005e117a166c1251ae601ec3598d7d05f2360417a8d7b07120bdc6bc8221017e039c0608115005e40b43b582a1030a19a433680c58b2a132c6c340bf824a12cc6b9407b804e0084005807b01d202fc6ba917d0716363c44e88c2817f11ac6c3838b1b1e031405f8395062e073e300892a817f04946b981cf017e11ac6c3838b1b1e0b340138021001601ec07480eb018a35e4031808501820454017802d01961d543b7882d10f21a846bd86690eb102fe05f8d8508d60e866c3861f0ec502fe1c58d8f059a009c010800b00f603a407580bf1b0203146bc81251ae603043158503074111ae1c58d8f059a009c010800b00f603a407580bf1b0203146bc81251ae6030427f84891b0a18ac1d0c46b1aea073c1d0446b81d608cc8be846b1246322a244c38b1b1e002c05f87d91b010e860428875068a421a1c5c2cd004e0084005807b01d203ac05f8d81018a35e403181251ae60214094812701820454017802d0e221b646c681db03ee361c27e859d01961d5c3b7880323a20e1c1c582b11af621e430f86ae871719a430085c8859b009c03d80c50ac235e20fbc679231d01ee05f8d81018a35e406a807b04fa35f46bf90e107d60e9418c407b818a35e40fb807b1af602fc6c081251ae604a41c58d850a1a14446c685b11b0e363c0ed859d0cda0b34570438b891236240628d7903ee01ec6bd822109e2018c0928d73010a030408a8c630742363c2878d8d1b0e076c2ce80c90802032c3f887571ef61dbc81488030c5218b48e88181043212d4257838b0aca19ac84743a189e204946b980c1074112ce0ed8d8c891307dc03d8d7b09e2035405f8d81018a35e40928d730182009c28490ab1b0a363c1d0cd8d0c56076c43c41f7817e36040628d79024a04a407c836b1b12141c2d881f71ae603e46c485071b0e36342ce85091b1e19046bc80f91b1214246c2862b15bd07de13e8d7d21f235fa03dc0bf1b0201ec6bf835b109101ee27880d5017e36040628d7900c604946b980850182006406587550fe21d5c3b7900b2052200c0fb8d8f074214342838d851b1218ac03d8011022e09f46be8789064101ee27880d50896215403d43a1824a35cc04280c109e203146bc806301961dbc3ab880303ee02fc6c08115005a361c16682b1070e47446c6407b9916118403d42cd9b0e13c404280c100c61d5c4018669140a0b342ce8d8c859b13c40178019096a12cc20083ff099a36146c184410912121c2af8c8a83ef13c408a802d0a22143c6c28d8d1b0e16748e88401059902fe0628d7900c604946b980850182045401681d9017e0dac1d0876f09f213c4288850f0eae36146c68d87100616748e88401071207dc25a44f987421dbc05f836b024a35cc0ec80c51af2021409481270182009c01684f90c3e18bc6c285610bae35ec8f386690cfa36346c385010b3a22122ebc1d9018204540178221071221e4812818509f61e3c2ca8d87205a132c33482a08ac3002c13e827f1afa242c64544f9817e0dac0928d73010a03040ec80c51af2018c017812909f21d5c40183a10ede04540168d8d0ac2361c2ce91d1071235ec8f386690b9312d4200844c8ac335cc8c780630cd219f43ce8d7a89f33634280844d8e0236121d0c02f024e04a405f81251ae6076404280c1018a35e4031836b0196009c010800b09e203a46c684f70a023614317893f23bd0dae0108027001603ac07c80e90a16362205fc1251ae607640628d79018204540108027005a002c6c7836b01d603e40748d890a12141c6c28d8d1b0e18ac2ce80bf108a1ffc310886b03ef19a48f38d7a817f03e46c48d8d0a0e361c2ce80bf0ede20ac0c085c9033e173c0fb8fc11ae90dae6c7836b024a35cc04280c103b203146bc8063072a1d54416900b1b1a18940628d79018200b400586210cd2479c6bd90e920450e5628184ff129d0dae3778934862f00bc0108027001613c427c8503098e36246c2927f2199031644a80c485d318cc31d86d8859b12d41c3891a84a3002c0a942479b1245f408680c392a635d2060c2471b1e030c35180c105be00b4136424781820b7c016826b05e6360444480c0818b00b413540c381820b7c016826b0182030c6c782f30741030e06082df022a00b4061850b0a22143c6c48d851b1a361c0628273068a03241238d710ad607247de8218848f00b406082df018a09cc094836b06ce36049f0844c819311bc4638c8a818b1aac061c0c105be0084013802d001603a406182b11af60bac6c0826d048e24ca061c02705be0084060802f003200b478c80c304da18c49dd40c3805e0e1c06082df022a00b4094854d025a35c42658d731b0e030c30f86391b0a)) (q (ReplayFast.packedGroup 6 0x322c00880618012098a008c0f51aea086c6be80f91b12002c6bf83f7206645fa007c47522d5003608981f08013003c6c288b51b1a00b40048d7900c20c0c2e380091af2018418180631ae2077c0078d850ad600446b9812d0256030408a802d03921d7c3fb80712036021c044800d1af6361c228839d0c3e493c139867f06d21b62038c02d00f501860048d79005a01c4030821b1afa0bdc03dc0c50c3e09b2030cd8100f6003c6c2811500c635c403881c90ebe1fdc3ad80091af2077c2b580111ae604ac03080c1005a406c481800d1af6114417e861f04e61bc41b8407b801e361408a80631ae201c40e4875f0fee1d6c0048d7903be15ac03080c100f6406c481889080f700446b9812d043635f417b819b0c3e0312038c0091af20d14016879b04d500260318d7100120d2c0648d80801301c46be800f1b0a01ec6c7862b0186018c6b881df0ad6030408a80c50012406a064c0711afa01ec1a28d7f07d620ec1c140c3801e36140318d71022a0bd417c8d7b1b020d2c12881c880f701c46be80631ae2077c0078d850ad600446b980c1022a002c17d836b00f6406c0618345069635d46c083ef021e0f640c5820e80f700446b9802f005a021c0448d7b00f6361a061c0711afa0bec1b580631ae2077c0078d850ad6030408a901b02ba20041a58c8b04463602038c0631ae2077c0078d8500c2030400c821b0186322c1198d7500e2363c064875702be1fdc6c5849300f903260168087011235ec6c380c9019719f446e40718436018c6b881df001e36142b580c10c5609f403840c9802235cc0078d8500c635c408a8387073a36041a581c920c60ef2061c21b00c635c40ef800f1b0a15ac060827b0c4e01c203dc50f0cfa0ac40c984ca80e344ac38e8450802301c40088d8f00c635c4010802700160bec1b580c30022363c0318d7103ae02140078d8500c20304278850f0a161d5c6c38d8d1b121fdc03d40718022363c0318d7103ae02140078d8500c203046be821b02921d5c3fb80710a1e142c6c38d8d1b1201ee200856b01921122038cd7d0436018c6b881d70182021403081490eae20bc82f902d00f635e40658d7f069636041a280711b1a045c6bd807b1af208840078d8500c635c42b581d7018200bc00585cd0b2a16746c384cb0cd20a841c383e707b1045e0078d8500c635c40088d8f1afa36342b5821b03ae0304042806102921d5c417802f0b9a16542ce8d870cfa132a065c00f1b0a22d46be821b022d01c610d80111b1e01ec6bc80631ae2075c0078d850182045401780e7060e0c046c08d7b06960e240388117030a13ec2ca8d870d52132a008c99d0022003c6c2807b1af2018c6b882f505f235ec6c082210696115c6c64011801e361403d8d790c56018c6b881150042009c00580cb002203ac07c821b018a03a46c48d7d0696141c6c08d7f1b1a361c1f590bb10c900464ce80631ae201ec6bc80111afe0d2c6c0800f1b0a140c0eb80c1010a01843ab87f70eaa20b482f876b019618ac08a802f00160fac1ec83870d42061433485951d86322c19090ef01aa3624265907d1b0d00460078d850a06018c6b881d70182021403087570fee1d54805807b1af218ac43a826504fa004410e8d7d089635dc23080731f52322a065c00f1b0a140c03d8d790c56018c6b881d7010a030408a8345019603160078d8500c635c408a8021004e002c07580f901d236242838d8d2232361a03dc02d018a01ec10d847d1af901ee0628149005a01ec08b4149801e22d46c24117801e36140318d71010a075c08a80c101974afc80d40c582e6003c6c280631ae20084013800b022e0c1406284f109ea091c07440c580c6003c0b98117060a0dac6b881d7010a361403080c1022a032c7dd80c50392363208bd3c1034e18f4369812e817b14246c4400f80c635c4007809b83be3632007c25d1af2003c645827f005e009c0318d71017a0d2c6c080c10136187c08b800f19160c5c1a2800b1afe05246be83eb10ba362407c88791af6459c6b980851ef61d3410e84611aee21fc7df4149801e322c08b809b0c3e0304017821b04f605242888fbf08c200043a6431785f20bfc6be8d7b043609ec43c425d813602f41a2802d0c72412c4cf400f817a0d140318d71005a0c5c6c0834b1af20974135848d001e362218bc25d01360084013800b08aa24bc074830705f2267a12ec02f003222e208bc11704ba360208bc117191602f41a280631ae200bc016834b1af209ac007890e84bb045c64584f1005e0084013800b125e03a41838d8f1f3624e208bc4f1017a0d140318d710042009c016800b22fe05743c98d751b1e44a46bc834b1b020c1c47c80e8813700bc22f80bd068a018c6b8802f005a039c27885090a2209cc6c68d891b1e35e40ef80f908b635c423081170136322a05ec0bd0a12362405fc511113102f601780bf1f7d000e13d80bd0006097205fc0631ae2045c645917f0916362447980bf11510b3613f800110e9045e119848f132e35d205fc0631ae20184060802f022e0bdc17c82f51af236046bd81dd010e02fc3f880f91b123efc245848d22fe322a128c75d2045045e0318d710042009c00580c381d2242c08780c2818b00b42e340bfa06e42e4811407b868a09ba038c7710faa1e7c3b6903704420d2c14d825d061642b2031c02f00e2) (ReplayFast.packedGroup 6 0xd4645827b0436000c6c1803d08f2098400080890741000e0388d7b011e018c01d8d8500da00240078d7905c600d4645827b0436017c005840500061fc40448d870a1a03a41808d8f00ea187c00084611f6901d60078d790c4a0e42001c03b1b0a000c7df80111b1200ec6c280090a2222b2038c0111b12018c01d8d850012003c6bc82e3006a322c13d821b00be021c43c87f10c3e1cf40388d83080a000c8ef88ac800700d46458009001e35e413d80111b121cf40388d83007636142308487000501c601e847911450046031803b1b0a01b4004800f1af20b8c01a8c8b04f6086c02f800b0a12004400380e9060235ec04380710fe221e439e861f222a3e8c6c14071802200ec6c2806d0a12002c00380e9060e0d5a031c035191601848bf80611ae213c401d8d85006a322c6c684f71b12122c0ae891c8077018c063803a80c700d464580090436003c6bc82e304f6189c0af403b8012003c6bc82e3006a322c13d821b0076187c45a815e807700240078d79006a322c313839110e23632007c00f060a00466c786b30011003e035800b001e362480f8d87007600446c2403b801e3624035800b0a1200ea008c0111b1900ee00380e88023003c6c4806b001200d4645800b000e03a42858d8f0c460b9c2678726801f002418488a8801335f401a8c8b0012002c003800f0c3e03240088d79018646740a68d770076018c6c2862308ea363c03a850f0e72361c6c687ed043235fc2b588df1299018e17b8035191602fc05e4011801e001c00586250c4e363c6c282fb2131003e01a8c8b001e01ac6bc827f11da35fc007801101be4192008c035191601ac6bc827f00da361403480110012002c6c089eb05de45fc0af84f50ed235fc6c48d7507ee40ca007c0351916045c007827f050a35e46bb8d7f109a0d7c80a871a801f045c6c78007006a322c005800f1af20bc40a0908b01d235ec03182f9010e40946c0903700e201846b8917f03ba0d2c3c982cc80e300d464584831b161e4c2e88d8c801f062c08b8d8f000e00d464580090016422427881851b0a069c0628d890a0e0b846c38d8d001e21346bb819b02aa0042007c0351916100400787f30fa6022423a82f7068a03041a680f5002235d41b3807120a5031601a8c8b08ea001c00480f9033635dc42682270de623ac6c180c5007a1fdc39f88a2830b0bdc003800b0309062e00380351916002c0c58d7901860bdc8ce8d77029a066c6c2885d017e36220a6c0351916002407a8011029a35d20e4cffb04d9066e01a8c8b08ea00ec2788009001601d439c87ed1b1a113c4aa88e51299062e08b8d8f006a322c00582f10282422c6bd8063204a404439c818b1b0a140c0af418b806a322c4ad8035191601d401e80611b0645fc202848708b105061788007006a322c00580e709e205040af8d85030b21744d0415f88ea1c7a0a0c03500c5045e00380351916002c00682fb1b1203a407c84f10a22143c6c28d871b1a41f404487f52052402c35580c9223a00ec6bb919d1af217448128d8105a235ea064c035191609fc1428d79233a35da01ac1410c3e24bc01a80c91af900d649781410c3e045c6c280351b1e001c033800900161aec6c4850b1f3e03a46c1830506020c1c2338d791af636043e8827d02bd050649781171b0a05046bc8627006a363c00380670012002c0648d7d0d7609f46c4850b1f3e03a46c18301060e119c6bd8d810fa2057e6c5898508fd032608b8d85006a363c00382331aea019c005800d019236246c380f909ea11b42008d8d0896174c81488110a3e460c0a4c04f1f5d050601a8d8f000e019c0058305271e24bc074850b1b12179c35d89b4822f00d46c782251afa045c086885a822f00d46c782251afa144400382331aea019c00580e905be0c1418083071af235ec6c0827d0442045c30f825f206e1eac81c8d770d7625f43a94117806a363c1128d7d022e216a01ac0350c3e188c6c289a1022f04344124035806a1ac46c48f9f0fa2362c08b8d79028235dc13c846482831ac46c480351b0a140c7cf8d8308ce0ff422587f52016045c6bc810d0d6635f40968d7b10524092096c2f50fcd045e0968391006a361428186b11b123e7c6c1846707fa112c3fb810d00ca08cc6ba919f1af60bb40a086370eae086c6be82f7233a09b408b93b5063905068cf8d7b23ae45c46be82dd1aee0a0c15a8a88825b00d46c285030d6236247cf8d8308ce0ff4225902900ca1a7400382331aea019c004800b0c8204b402682270066180c31e85310de635c44268791200607446be8d7b1b02086c481412d8d3a00d432086b11b123e7c99681170992267208bc6b11b123e7c3268d77006a36142818d8308ce0ff422587ef205a0434003800b1af6232410f908905ee141c6c3831d0566050201ac9a7000e019c0048035022e35f413e82831af235dc02682270066101420887be822f00d4003800b021642244148d78806b001c00580351af21acc6be810b211100d64ce8d8d046635d40ea8505000e00d4033800b0216422c6bd902510f21e5c07c87d71b12188433688f11b0d032628782fb1215031627a8463215d03060ef81e104ed02fe05f80c100163f7a061c00b211203068eb810f1aea35fc1ae823080070b8c004800b0e7a40dc001917f068a055203dc5fb0c3501c61e18d8080c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4033849f0866239c32488ed01be27aa0e2c43300f5037e1e4802281bb00949c840cf84160172035c38107f1009601283a900450096035806701be033c18e85150145008e011801501ba00940358067019e037c18c824d014503760358067004a037c0678321038a1c7c0348311070a03742cf872503fd037606e80cf075a083a149c5950989009601288d100ba0a4c395859111e91cae90f88f505270a4c0e24727a2a6072a1b6c70527b9094607a80f720b9071612881c50613162c02e41c581ba033c0348067018603140e2820e84a309443939285241204c4012806900ce030c2ba897f0dbe0cac7db8941064e3dac48f42518e4e4a14012871f03de0db448f82511f0221843f1922907ca08e4184872a86db01a4035836d07620094826897e8e5701ac033939e8e4f3eac392c58d00b91c7e38f89710ca6232a38fd2830e3e25dc9bb805c8e3f193c4b886ef00da01ac32c91f512d91c762a28f82834f1b5436886d70c864d1c0d340ef8d021a1418080ee8d43147428d8b828d2f10e46a0467b844e09ba337c5fd1ffe10b430d42278bfe089c30b466b97fe4a2c62c464d811a497231dc63b0cb238f231dcd6b1c7a19745614639810602246d546378b161572319cf7f0ab5158e2b18f468307076488f83890f9e1dac0c146318a9a152c019412f8da604ba2b1cf430ac639ba316c6b31e8918ae545830f15651826349851b26890b4638b85e905a21792253c60905461a0a1cdc1eb0736129a310c0d101ca14da303c60709861a1a0a1c1430001182e21293a28be72f842bd8bfa8bcf4bac0da45dd97c22fa42c28c2e8baf02bc94844fba6c62ccc3478c58899f0b8c53842db899e0eb416d8a5709f60e9451b83290e0e1a4c2eb8a530b1645742ae936d14c9175e1d685d70cb629c22ebc3ad09f6287c33282d714a5133e1d68a1f0cba29c421984ce8ba3143c8ec45c78d26219a16dc3ad05b6171c53845cd8da615142a389c1099517262a4813e8b8f0eb4171c65d143d0b6e27d83ad0872287c17182db01f2133e3328a5285c70eb450f843909f6297c1d482e3208e29cc36985fd128e378487a8385099e3f7452945b1928e1b4c82344fb8b92171c2d883a9075a290c1d28a370652287c27d921b05861f6c09887b1254e263a2e4c5b107520eb452183a5146e29c450f92270f621f6c27d83e48b8f0eb41d28a370e0e4b3c52b85c714e21a5c38787b9244e287a2e3c3ad14ae4b3c2d88a6b074a28dc3838a5f0d26146c7ba85dd0aea15dc2df8a5327c629922d8c3ad0752168652181fd14d515a63d8855e82e316140b845658d46444a2b0c1371471157e3ed8e891fd114c62fd86d88a0704dc51a44ff83ce086a27dc311143d13e644f820f0bd104be0978c9089eb2e842dd8a3689bb0ecc44544d19d1a39240ae8cde899f47149e387d109dd1326056813e896b0bbc1758f0c89670eb45668120895f28e40fe8a4a8927425c2d444898b763f8a168c11105a10b1634782c4883f00b420f447f8b164e02150c48b0541110e31c844288fb0794819446b806e23ea201c507080502ce0e180b288cb125c2b44459810621da22bc10713e111562dd92f288a31a548da444f8d2e1372226c6eb0c7d107e00c8fb887ef1a6490743c387964d0a1dec5b913510e8619892de873b101446d42a18a120a821cac0571fd50e2e09f805922b90dce283887a86d70c0433e913a86d339947ac4367827a04ec648435f8a4e0d7621884e686070c0c138435783ea07f4520434d8bb21f042d0434b83f219ba06cc5b901b10c5e1d982e685fb05cc40f42f590ce1f0c44542f18dd649c48fa923d060a47da176c58f1fe10b9e1968fe085c717e482342e1a2ba1e0c45942d18a16002a166c58126f10ad63789102854f0b741d288dc8543178c8384225844a1e646cb428d821e085a13fc27f14f9066e0a3819a84ff197458a827f0dd61bf42aa932c84ff194c58b41c986e20dcc18181c884f73afc733815d1a3109de181827284cb04dc92d418180ca0602131c0110c7d09760e583a7276d09462c0897e848f05043058fd7239500ee2fd806100f636f4114805305a600ea119c6ef0d561c4a118c4310c39089604987991cbe0af47364223a1fa3efa110c6ef0e2d086e85987168433141c26241f189fa45ea0ebc0e52329023e14a808e83a3185487185fd2521040e4fb8ccc8167040c02880b2833704dc0b587611b49062e0c586470ca22af20c5cabf0cb62bb2001d00f0005061601882a9055e0c044c341818f0a140c395415f809a01f20adc43b0ab505560f981370585053609b8fe2828300bc00e813e822f16fc8cc40f98a4e13ba064ce7d1c6205646a440c783c62572062ce33018a37940b38cc8818b05840ad8cae81870a343d140c186521a2c12289db052a483c0d28340817f0c9c9e640bd8d3602742de8f888137429419e408f8d1217ca03ac6cf1ff901c62ac84910ab5018e0198609054e018625f8684807702c406981070a720aaa01ac1070161004636a86cd06dd003e27b81e10ff1002e183918a800b13dc07984d10b3a06043b9876f10061d1c2578005014100260f593b28007357c5fe400180c235c400080351916000c6be810f11ad000e0308d71000200d464586bb22fa235a000c00100c2026c6b8400180223624031803b1b0a00240078d7905c6) (q (ReplayFast.packedGroup 6 0x28d451c84af14224874913417797162ecc5268abd02ab0c440aa416f8d2205bc0bb4749944e16ec5a647258d461c923a3c295225d1cc651385b716951cae39585bd0b762f72395ca4b0b722912392c9871f7e191238fc71903ce288a364c6ef0d461c6a350c2210005127e06a80e5041d03be1d580ee812f0f2404b849e8cf3449438b4673879e4932077c3a701dd0636374818c8c9b30042c08be28c93064c5d946338cb22fca077c63b0dd218cc31a864917620eb4581824516fa1a444af804f129240fc2d985b90f6a2ebc5d587a5108215144a880ef176e17c414a82c50d6619ca324c6330c6a09340fe863b0c6618d41d6824d0dd21a440c685b30c921514308934c8c93197455c46118d2218420c6c04f106a157a077c5df097e063415c80ee8c23091474386110fb918d6318863a8c6718ec5d9863117ea07f45c583ad162a3a1c3ed87b127322af2318c6e91f9d181e1ea93d48be71ba4168883a8bcf0ecc0fe8fe705cd17763518f908013086c00487168b3f2fdc2bc8be48b23190c982856997b2088a2b3c1f30335005600a86328a6300543264525802a18c2097c015025d0b4600a82d0872b00541ca4367802a0d9a28ac01520a9140e00a8c90888f0054223400d802a0032005c0150015136600a939a89830054498449f802a4f2a220c015279d10a600a93d2853b005414e4413802a4e32203c01526e90f8e00a8d34877700549aa43b9802a49fa1cfc01519810e3600a8428871700548934205802a0812074c01501d10d8600a8524806700540194337802a3dfa19ac1f924350c861888608861307cc1f242ff8b564e0c2d642eb87c61c4a158c1f3026e1cc2152d1090b5909fe252902084a30ac446e82ff0e29093632e8aba832719645dc416f86222b0a0b5c179013a06ca09ac6cf21ce104a06fc43f2386156a034d3ab20b5019e50089370da6018e25f806106c216b202ec6d30d9a16a433c8712809f017406f804f0a8a09fc2ad8063087e01a41d386e90a8a20ec926881f116619e41cd86d8809f017406f806300ce151413f855b009e16ac95091e506fe31a4637815918c1018e06f827f00ba1c0c0318069026a301c37482a4826b01a43818067176e264c06f827f164615d402e870b0d8a1b0c35f870922961be43b3873710ae0c8440a86f10dde23145a88be7180629440a38fe1077607cc0b5857106a215cc0b783b9026a140412c825104c101a638180df00ba064c18486e900d204dc43e8a508327037c13f8b230b1a0c22031c01501be151413f855b16464404033805d0e0a0cd403185fb275e3c6436c90010de21ba42c985cf0b5622cc0c891e507320e5c260837f027231f46428c8318de3224354808705d601940f0824d0a0203a4075935e80c7017406f8545220209fc2ad8063080e22ca031c0150882177c0c98062866b005437786010d461b6419a83371e32340c303839f0b5d0d5e0fc80d886430a9402e43098e0619aa152c0150a8a156c88093af087e4c3478c80330db2064c2b3427f81be0c2418c86e90262019c02e870b0e120a942aa832106ae015c028806900f636f41d2827f071a28e45d88bb3175602740fa838a871b1c2c3628709067e1ec42af8a4b17ea2f7404e81f3071709142f3435781be0c8402e92a5027d01a603387030d8a2edc0348bf88643037c43e805c854b037c02e887d01be15142ab805900ba0c2418c86e900ce0a9419085af03260e2a190c0150a8a155c8808407097e3c6429892d2854b084c3818be717f20a942bd8c7a86331ba42c6829a861304c406f854500ce0174385870906123ed418c89dd0b56064495091e509f215d41bf8c85191231bc2b5925f17d10c6606f805d10fa005406f91010a8a164c2ab805900ba0c242038f19019e019c381821318f612bc15284bf25a617ec36c86f1208a31cc0f98b40861322cc06f42b9802a18d2152c35717f10a6e00a910105a21c4a126cc89116615ac7da8c8483ff1a8c15240df8e0a037c5f986631571037e41d87050e062fc43518bef0ca62ae2067c5f30bb9019e1d1805d8e0e01745c480cf03de17a4033858d172103763518f3c80bb033c383805d16fa0eac0fa8a34819f1c1c02e8b7d0e062e3c3828b8700ce2e4492683cd019e2e2406f852f0d4203741f68c8681bf12fc50085ad075615340ca40dd8e0e14bc3508c78819f0054383805d16fa37dc59d89430e062e3c0338b910dd2439c45d924d041a2e14843814718d5019e38380670cb22e2a033c7070e062e3c32790a7171a377c7da864480bb017403340698ad20cfa033c0670e0e2e240348b9100db1ba42af40678e0a1c1c5c385450d8a1ec419f81310ab61064403870700ce2e22034c7050e0e2e1c36286bf0dea01745c485871f6e04c42c98b2280cf1c143838b870a8a1c0c5c7870b0e1222cc50084a517061a8426c405d802a1c1c02e8b910e0a2e1c3818b8f12861c2c36286bf0e1215144598b851402129426085811f0a2e0c8a58fb710b21f8c0988503100e156c20c84d90a2641542f586a903de451438c405d802a1c1c4a186e91076163416840418dde088438983b10d3a0e343648672804b1c147ca402380820ae410f809f0e920a6a010c96f029d005600a921f00ba163400ac02300d2019c010801501ba009418480c50186033c09f402581ba009447a83810612) (ReplayFast.packedGroup 6 0x3fec5ec83390032104c2ba8288883f0eac0f041938eaa0784330816f00ce4bf42fc83a70dde064c2a2874917b2107c19c8ffb2609064e98f819317d51d563308799009e1e6c37091370cc2198c2c08ab683c3198403392fd0bf207840bb86ef04661ef20f0c1e10cc21e6c3708799009e001c37791370aea0b42395c5f9265a15742ab903b1ffe4e720f0c66100ce4bf4395879b0f32013c436870f10161ee43aa81e1161a2c6458984ab255e1e7442347558dc2198403392fd0e561e64027913700ce4bf4395804f0e1e1ee497d87548f3719843cd47bd85fe1d241cdc39b0e2d1eae377931680830a54020401f803e34aa3d1d3931a9211d47ac479f94c616d452a46798b6e303a0c4c6790312086a144c28924511e7611c841926591e6e0b793408f331a2434a8b188f2f1a3c90943c98dea18ea0b7c16f0dea1e5c21982530c2a1b4c94f83c9070a00442ad479782de1bc43b482678bf2001c9df82670c291d5e9da87610c29184e309875689271b4c24987128f2b1c0438947938272435435384c486e308e4360412982520dc2010c0e300411d762fc91f5080a4c1232ac4eb0caa1d723b6c6630ed91e2e32784988ec310b43b0478984721dba3c2c2310d2e1d343b9c23924690b2e34b861d02760b2a3b8c6890d2a2cd224cc6890d2630721afc4310a4e0d7c8718fcb093109b6018826c8edf186436985568393185434b80118d9a1b5436981c9023a053c07181ed00211db63278ab084db00bc00e826c8ed7034c07385348ed319847f947678bf21bcc003932d087e10b498386a484cf4c1413387618bf210fc3524753887214ba1c6c019087e1d4c165d3bf000e185436986cd059509b6003838d09821852008c5ff04da00423aec1f30f791d5e2a786d88eab2adc2bc8aba8ea7001c30e8617087e13023a6c43922be251a10ac0d501ca0852257c6f107ae1c5a1b7cc1718a909a638384ae848f091c090414b8de60dbc1b88269029640323a4c5450db11cc60bc82908d4b0cdc26c46a1886a128c025855c8c9b0f540744649a0d2127231ac40526050be636983670ab10b2e1ca855a835f1424111416f8cb21e046fb866100ce1bcc33182cb02de06bc56a8aaf0dbe07cc2c0858b05362b7438285b720ba1ae489b42638de60be417d826285971bd416585ca8c0f1a4c1b642cb82de1bd4003863b0466181c10293d682df05bc165463384ce4ee2308c6ad0d5603a20b7cdf70cc605bc557858703fa2b5433186df20ba0c3c1d68a868ac304ec00a41458d2605121e2c57915a905be1658663143605bc2b087810cc61a541e281ff150d15862dd8587069105be165816f035e16ec33183c515421c1c28bd24715a913e62c3875a895f1c0c5d1416f8dea18ec165816f259a16ec2d988ef14c512261f186d887c3073c7c789c482df1bc40038781035e1594322860108a605bc2a284bf0db21364192843522ba156c2ba81311f6e497c36f89de82df198c5508ad502de2b721e2c6630d122bba165c66315c906be3318a1a835706ac165417782ee1d74524403f835e00fc0d943c18d4a476c2869112849b08dc157420990a600520f0c04f162215149b541938b6a2f720b7c179226103be0fe820880cf019c0c985bb01de18ec0b786350499033e0fa857b0335019e03380cf0326013c132419381de293432e8a1080cf019c31d80ef032607848fd874883c3163418c8fed0e61064e033863b01de033c0c991fb03c20e8c59d41e1826e013c8d24193a3f6289a067c0670752245a033c067243e033c324416f949a16ec2db8bf506322fb2067c067243e03bc0b78193078a0f0406785bb0cb22fea067c0cf03c10f1692b83c0832703bc0b7819300ce0f1424484af01de0f840c9448981de495c52643c5832213e20c9ca4d180219343ab418d8de23a220b7c16f17661a445be80ef1472019c02785610652064c0c68489176106364af85f282df019c90f80ef00ce06341e2851717222fec0b78a528a2f19641e2c06701de06341e0cc0117ea161c3a6418d831a03bc1e09257078a12be2db8632878b1a4402788670f8619645c8899b17e605e426e8b530de20b46168871287832634001827f9e7a1bbc168418d8a8a2c8c94385aa82ef16dc2de8bda80cf03bc2ba8177031a2ecc51c81930b1a2eb45d881f50b761a44027888d028a16fc5d5883b249a2ebc34e8067116609fc5db418d82ee0634350858d095e013c3a981f3078216dc1d28beb078a2c4a1e0c1f3078112be350858d01de06340bb8a4b095e0f042d983a5149228841e2c5450c210f0602783c083c31a441c3804f0cb21cb44368835133226545fd8fd910661f6c0f98c5f1fee02940fd83e50a2e078417287550faa376c1e246a18ec206340bb83e10b6e16f400186590dde2fcc5ef871303e6151450088b3074a1a7460384a5163649a49598e8687c31a4402788350fb607cc1f083b10d411d86077925703191d7e0a092a28ebb16d452247598dde140c36c418d82ee03bc5268759031a0e9448b418d8b1a2fd42dd818c8eb31d640bb475b8b7607e48a58c5f0fc61aec1f24759980203bc52685750eaf2f8c36f81f320ba0c3c1d28b148ea707e42dd83c18d220f023a6c04f180229345fa8be303f216ec36f92470d7241720bbc0ef0c7616340bb874d26a2013c348865d09d62aec2dd83c08e9b))) (q (q (ReplayFast.packedGroup 6 0x193c0b7804103c204840998b6d16ae2ddc14485b914d104ce0908075008207840c484330c9e198c14f804502de4cb411c8a93151e16e4360412180ea0624219864f0cc60a7c022816f0aea1dbc8ae823915222a4c2d9823a80eb0114331865902de2a52022c659008a1c0c0908e9704be3134134870b0d8a1b0c38486e10cc6193c0c484610b0e3e5c619914b10ae051c3f18737102a15c42b9834f06a2170c2e082ef07461d440fd8bd0808b062432c864f0cc6048403a8339043a10bc37082d70df2215c40a8461069216cc1ab8291028e16cc370855b229214ec62089d713aa15c44e385732452490c2e085f70bea112c022813305010d5e27c8c24843b0b5c37086f910ae0d242dc8c09183226944d1821c86931b8437c885713ca27a46268c2b043b0c9c9149243008a04cc10e4339824201043708339226e0eb4598433980ea048432c82d78b0e4dca12fc6ef0e061b141ab857518661c5c0a3936e843b1eec0a38fe106a20874177825f0f1e1c842fa853f0d950b363018453084a152c20b41218cc6193c0c4829f00ea0484219932d04720b34385823a859b0624090843324f2193c331829f00ea0b342ba915d0e56161c9ae42cd83120484219833882430624327866300ea2b9c219858702410a7e3448af324f20a7a03ac18904de198c327818902de1bd42c5838100ea0b3456b4121a48648a40988239274a156a05fc2331e7a1ab428a407582a241142a48558808302fc0c486f505ae048405f81890b16010435083490cc6196403a875a8693162c2179161094641fc2f642cb8f3e16f433c4121831205bc37a864f0cc604842e58af3152e10cc38186890e55048632c8663017e06242c580410d4205bc03a812115aa0d242c082ca869328bc3aa834886af09fc9a742d785ae172a090cdb909922cc203ac58b081617e403a812085971b848248a690e0a2b8413fc6ef053502fe331864f008206240b7836f017e09fc165849906ad0dbe05f8253031108ee0c484330cc605bc1b78a9304762ba21b7c5870d8102fe0b781890cb20dbc1b880bf07890dc659886b7075219521b7c16f0312196405f86631b722bbc57287030a2d09fe21992791fa2192427740418312010413f852704de193c33182ca84ff01040c4816f0c9e198c32c80bf02de09fc2498785059509fe219816f24f24cb41e48239245215d48ae8768817f1afc9664041817e06240208527103a09bc0b7864f0cc609fc1abc433152e2bcc11dc7030e55010602080bf031205bc11d85750dee193c1ab84330f0a45741b787050e0631121b7c7710e5621b45188b6d16ae2bec5bb8b6710161db21abc64f0ee219640c4816f0dea3a5c5b88c4b14da2cbc381874d24b621b47e3813110161154591836e8477010405f818902de193c3318771047610cc1ab872b152d0d5e382870316ee13e4622423b8cb2193c0b78e97264e2dc2020c0bf0312010493c8b3102de0d5c2ba8ff10cb208ec9a7874c86af02fc0c4804124f22cc40b7865906920d5a020c0bf031205bc02086630cb20dc450c857914290dc61298a9506e21c0c3b943718aea2074289886d24b6202c0988b2306e210843b9d371189910863b98c13084230ea3b9c579181230943b6c4ab08a90dc63d98b2a86af29bc9938a2e808302fc40e818906e2196405f881d0dde05bc1ab931704d241244338af916e62cf43e1883d00810dc621983712659108604e84ab12e5004e00987eb08411da63b48a130b6a285a3b4c5bd0b6e2b12395c70f20920c9c3dc85750f120cf235fc769085e1afc8b08ff10262490c39591e28d7f1da42ba86bf248604dc533476996d616ec517474da09215d43a6925a8eb7286c2de8ac88eab16045af40bf875202fa11dcb6b16e608ec5af474d8262458205fc189017e1ae616b827f83121e04137c58b000e09fa05fc18902de09bc05f927904621a5c3a684930ee502fe0c4826f0a2605bc32c8655017e15d48f18ff10d721cae2dd85b718751ae61378659031205bc2898655078b02fc2ba8ff1269e45840988663078a1cb492c8b6a817f10bc35c86bf16d6299c5ae80be8d7f16cc2dd8a6309f228ba35cc6b916d64c9c62646b98692296c11d8a6e8cab196435c8689189a2f445378c330af20d2a27cd149052304c4921426f8dea06240b7876b05224ed4129826f0eda1e2c1bf82130caa43bc75f8c771d9209f43278ae709f22872148cdb902de198c32c83570aea4b3428991e3078a30ac5b58c13189a0c9c3818fe310da04c44058b23187614f4255875505210d5e32c8db902de0d5c35f872a86af19649668db9226e1be4381885f189a2f445378c1910660d5a3aac1a509b51cae3708b6b168a1d6c51746df8dbe1b845af44c9885e3fbc8b08ff10a8e152426492908c931d8c3244727885e13ba36ec1ed0e2d164638387031545124e36e8288883f1b4c99184c087930f242dd85bd16a90f2651485b914590b2e50e85bd15950a2636f86e116c106260c4876883c310e416541938d9a124a0c4c189079205bc2fc93b5000e2b3419b93bf0dde08cc36c8fbf034d06260f083a7032608cc377879b0cc2107c0f0816f00ce4bf42fc80070b220a2436b85490446062431e8305040a1d5439585e5087e154c39347558aea153c19cd32f24510a26330816f00ce17e411986ef0b221e6c0f080070db2) (ReplayFast.packedGroup 6 0x180a00dc01b21d52136426847508da3402426cedd090233f2424d2d915e208f459948479fca4102422c5f90dd64c148fb80e7060a3efc9384839826e07d49e8475786160b121dbc1f3076d1d4611c90a6835706ac5f28653156d06ae03381ab0eae4a8458787510d462f9c5c28ab7106f0c341624757835617e44c08756835720dc5878ab703562eb418687510d462f9c16283a3170906ae5878ab7061a1a545a4804f047a4bec9c387b50f721ec45c287a50e1e1f6c1d381ab148d20de55b85f90ea218549da866317d21bac999875c8ea32adc41d866317d10b1611e82c5214a4e622ffc5ff155e0c34584446f8d9e1bf2125c38115861d4423742498496092401944478db208ac0958446905f2abc0fe8ae48a67280c0fe8a7b0a6608f458442ad874e0ab2416c3670ab52006400846708f633f2415c66d0d79136e04984da8caf2a645bc865716a508fe11f8a98905308e414045698ad23efa412c58b22c1107e20f9046903b034c06883d8901f00e488e480783ce49323cad0fd0f29200e07f85aa869f0c441a748019daa11d467d47ff81ce42023fdd1cd25450a3614680e320a51fe68ee92748feb385468081591cad11be6e88c9b08de37523f9d1870e2511a62348f028fd71aec7b2459f8d9e167a280cf210a023ca22ffc311061e2a1a21ec5ff087a37823f4c43306721852350c6a1107517fe2ff82490c3510f63698acd066d018621e8060825304a436c47e78ec6116c20785a88fbb1d6c2f547678e0a16fc3b347d78a8a1f5a3ecc4390c391f5e96592fe8fab09742ad47d39fb606d20a1c00102860af4713439d82820e723e7c13714490a7e0a0829e8e4b12dc1524623827a188a2cfc6d30dae26b2209d37f082610ec09e855c878b0f142cf43c187821c923adc4af0de21d6a2e4cfef0b92458207cc42f01f11f0625e80328f7f14a47fa47bda0ee0fe23d9c03124cd1eb612787888f3f27143c881ce8f3b12bc37883930e251e6e11f82c88f33180426c478f83261e2e0c487488b8305bc2e041f78a1e07da0e4c4390391052e199814a84cf094c13347678d264c4a0c0c46703010b0638682c085470a8c3b3444b88964a8a3c4c7370d4d1e1628788b28ee74aac38946a78dea05bc02085cb0d4e1e444e244699a1a11a4782477197b247323b6d1010a8a136219cc6d30672156a292c8e103290a8e219932c80c30184151852514011dae2de92ac8e6f429c020462b8c5e007c24e80668c4b1cdc31543578d120d5a157c625055d1da635181388c9b0f5c326475b880e0f5438b47558ed643ba2c3c58715b215ec5754751943e2b3c04e8a8a8e6f0c4439b46a7839e1e021c9c6a90d4e03a2196c32d07251d3632e8ace84a308dc12843cb87964f5239bc30d16151cae1458721894a435238dcaa50cba2e921c6c54503260e32385c70b14ca16d452b470b8b7a16dc608412f8daa04ba372c6950d222a1a371c6e516c61b8c5bc46e58dca1b9c61b4107a286041a384cb27013a30322c3c5870b022b4a37bcc4f14e207e45e946cba1c60102361c6950d262c821e1c3c323091b0653a85bb18a51afe34492488d7328942dd8b2c8d6f29c42dd8c4e820716dc08142898b0a0a22350d3db0d5d1a163d180668d0329cc2de8c1e8b87170c62c46798a1e1c4a32ac6850d021aa48c2464990721eb400044179bd64842139c27304ee105a31cc7070e062ea212acf9104aa1c52312c2a906261aa438d4623886a4522058c8811c1233d40ac8e50806b4a4402880350162139c06a927c8c07050c70d41218572048401945f7a53e12bc87f83d5225a0a921b8c37109cd17063278b708b43146c62f406380ba280403192ba844b17042d04133a49e04ca078c22502b203c22fac6950d222cca18fd3ab063d17b68b4881e8b872e9414a8b32842b085493a4185a20214942d54121830a048229fcf770a7d17060fa81f3179d160e3498691183515f63828707173d048625e8684819b022c04880cd01b604822b8c09d23f1158628e8519158d00462fc80108a971444389453f97be146c5fd44f989f2346228bcf2702c2399a27fc4ff0c4a189c7af44ff9e42188c79544f99e4211bc79244ef81a6038c1084463a0ea08421b4c36908c63d5c6a444c9a30e20ea260cc2f03ea297a231cf5508c6350a24dc08b012213a224cc1110a69115641b8170851314741444453887e04f48a4441f82ea10e420f4107931e05d421c93af2522014c00a8a7f0162035408384cb1fa1112e017819483571c3482b830b047a06aa212c5ef24ed108611c82c8882f0c1438a44158ec6139a1e4c98f087229fc1258014878b160c2be8c2c873714f495c438d8dde062436c43718ec6126a1b7c68910690a462df829086af1a44577434f861a2c121a6c4330b250d26217922a8677263c8238339827a04ec260423b847607cc9468bcc85ef440405f426385ee098a04bc3c7012d07de36981f683131b440c442ef810a18e214fc54726d10a462d9834c82071c1c08142898b760cea100c05f13cd03ee07d8200800b076c00241f7882a07da140c707129109a634d845484bf23840a9423b947a07f4533421d826e28ba02cc01d015a016494841fba2c6207a0c4c6d7073616aa099c8dd0c81048629b84e880eb13fc38b4045800e10cc9df838d0ac200ca020c0410d720622020c075008a)) (q (ReplayFast.packedGroup 6 0x399a04fc10b00423afc01e804d040e428a03bd0a30e5d0136002906900423afc085803d042207947338213000a34640ac8e2107524012023c1db1e5100f60028021038e3afa007c00520d2003a013c0511f91003e00280211d7e009c7109005001e0ea4647400f800a008475f80271c4240140e18d19001e3c7c01e810b1cce3ca40ef90a303c6079c74f8f1d010a0d0481882cf0bb612d44dc40279a32008475f81591cce43cc01780270e020132013c0211d7e34640ac8e6703ca054c093859f0c5e0132007c00500423afc0858405001e38840b38f27090e4c0c026400f8386401485181e50aaa145a002c027000a399c0078f1f06123462013c00f1e3e042c0a44005868237040108ebf021607948338153029e47947108027022a3a7c0d28f29000a3c8c02390fe809b1ac4795404785f6143c7c940239e4e145c0b390671c41003e085800f08c211e403f8d18801f3704023804d00423afc0118d1909aa003c159910b0e96204c43785cf051a00841fa8ebe80df07740ec82fc801f008475f90dd1e3a346402f80f30106042c037819f21a2003c3a0406f80423afc86e8f1d0046346402f84d501e6020c085806f101a003e18e82df001e3ca2037c86f0b9e118a026c0471a323c4c6e0804d09aa1d143fe884f247e1ad415982b71dda3cac786822906d60c041558f230cd213ca026cf1308363462023cdc1008e01340258eed1c42183c26a80430046108c26a80f300423afc3a2881121a2147c0cf81a50b9e031c74f402389ee3ca2010c10b004234640118e6702ae41ec710404782163eba009cfcd016a3bb478680470c1e087c0094023a3ca008468c80231c42059479390cf1e3e3a7c71081a11e5201bc2308497091e3c9428080fd0ba613148348dc080df042c03f40238042346408580768043008403781ef02c6388413d811d056a0542010c06f03de05a47938f2902c6388413d80f50dae1b4436a80fb1b8200dc0f4834506ca0cbc1988f1d0aaa3c7c0f680231e421404010832d006e3ca40ea80f50346134c7918f1d006e3ca402f8185013e3c3425a8182813f020c15480cb05663cac04f82f30f19008e08e814f23ca035c74f81a309a63c8c2068763072a18fc77680cb00463c320f6c5551e3e00dc03784610c9611e47da8f25219a479479181411d3e067c26941e980de07bc0b18e21208a09ea0c2c30b1e3a00dc041805f0216435c3f790290e861fc404f82e505660c7478940fb80de07bc0b48f2702c6388413d80f500be113c82281e91d3e02140f68f1d01c601440458f2903aa04741a2832f06620f8c09f83fb033e06142aa80fb1e1a12d41c48183172a1674791840d1e42140432591a083070e2404285c5030503ee78e81ef05520acc16782d31e260fe413a83dd01f62aac2df8aa8824f049c87944c589aa4144868444f84f6049c0a743098a2e0564184441b8e7a0a1a185c5551e3d042e1858f13021e042c75f8d190836058c710441b80de034480c827a850f0a1c23543418d763c4a185c30b0d763c92196d1e51d3d0c2e0868d1902223afc068827b02c6406471043098aaa388217ece9f23ca399a113c2272665085e4038216856300bc42991490989024e0208bd716f60ecc5d4403b81262e9c1d2803a84cb1a4c2d0419ba5d20bf4929403b84ca29cc0498ba700762f5415886810b76314461b92a108fe2de460281f30afe066a173cfd90fc20d0c15f83e485632bd459b826514e600ec5ea830b06122cdc3ed87b126121b14482426581260e9c5d340e1870a167a049c093075a29cc01d8bd501c22de41d982b081c30384539929f076200ec1588bd481c30eb4049c03b17aa2cdc0498c570d324df481f87b50f621e9439987db061e3a1c140938707be2de41d891d50d3a1af400184d70baa307c23f8c508127024c59b869510b5024e59b803b17aa0c3c0498c1f0b6a311c2a285ab02e6038401d8bd507620ecc94f8b78812700ec1c381e1075d00ee1d4803a807f16ec09b8ddb03ea1f4a01dc03b075629cc6288df716f200fc38383a3174d00fe59b86950b76099201dc03b007e11fc8078c04807f00ec62b803f18b617c4381937d1bee2de41938b37075629cc60f8681013a218462384ab089e106420d8c05186e1b8c31b853d026242da01fcb371bee2de41d5803f0d1e311a01fc3ab166e29cc6fb8b79007e307c04e868107462e9c0bc9222807f0e8c5d3803b18ae4df46fb8b79064e0eac5398093188e05e417392d7007d0b9e09b8a7281270eac59b8df70d1e2de201fc5b706821ebc3db88190efa169c0d9803f094a024c276403b87460b9c62383ab14e616dc6fb8b79166e2e9c0bc803b25ca307a01dc2e7188e0eac539832d18b630dc2db803a865b0b9c6238df716f20eac5398b3707462e9c0bc832d10ba1f1a173cb37075637dc5bc82e70d1f29cc2a280630b56307c340817325c90b9e1d58a73166e37dc5bc8c5b0d1e0e8c5d38295186e22cc6ed84a50f6a1ebc42087bb0cea0b9c34e83b10e31218659b83ab14e6307c04e86811bee2de417e922290bb3f6497d8af490b7216c140403b887229cc03d803b0472311c81f81790a7a1ebc93288190e430a2c39085a690b708f457a485589be3e741b9852f1316214c8e491588c072b3c11e8b2089a70ffc26981f126c202820a1c1f50b761782078c0f10286) (ReplayFast.packedGroup 6 0x1e4059d311229101e6073849f031e1c7a035c50f00d61abc261845f00f204440848319113e000c1bf858b0f463dca03cd1010a62002c95e406b81a6008c36785ab01c6492c001d101074601e4035820b040e110403b820d054a03a492687170e321aa436785ab221a03fc01784c708fe082c083800280d701e41d483a30bd60eac03587130ee61c6436783cd012e16a40ca9163213614b401680f3064604e4158406b83020eac84d80b31bee0c643c7871100d506061d48079012e493405980d707f1059e03186ae816717ac1d482fb215101e61d180e500f217ac28383ab054901e611980e501aa0ea46fb83a304161c9415280b70a0e143c28692ef0cf21c64367880307da0fbc016801904ee47fc03c8ded0f1202ca096c1fd028900962c7858b004a30f409681f503fa06045324159a6ca310a096c58f004a04b45948c290b1605640b387b10fb63a1c0c0c3ab1795059e2c78b29266a40fc1d38b9e82b32ca461e92d514ca04dc06792e916d206d437881590d8a15f419f83a30f62157c5e54159963e37dc5e5412d8b1e009409683a50b1e162c5cf8329075a4b540a68a6482931ec43ed921b15c504b61d2857c804b05241d48149004a1c142c7858b0aea05642d98f75111a20d428985bf106203640968349181905662c780250e0a162c5e78159106a1f6c90d8aea82930094382858f0b1615d40a48167165a2f3c74387db02b220d20b3c7050b66223441a85bf0fb62c9c7438bc2829315d42c7858b004a1c141d592d5106a1cb44188fd90292376c6fb8b6f16c616cc94940258b1e059c0fa82db02ce07f42d981f50b1e162c2ba8181098214f42df876714ae00942674181874e16cc382858f0e5a3f640c081830472212421983ab0c3625ec19c41838b661c143968fd9255e0eac5a341818b1e37dc5858b8127322aca0b3c7050b1e162c0ac8167165a1cb47ec8181074e2e849cc8aea830308945358ddb1bee2dba0b3c159074a163c2c5870517420ca47f18165826e0b6a0acc58f0b164b541d6858b0b1e4b541d3858b0b1e4b8496a815903c24b6a0acc58f0b162e845968647007605641f08c5282b3091414a85f1207e49943da8599226904b638288351062052409b8103074a04b20a4ca6b0ade297a096cb9b0ade2e82093cb1f036902860508afc8247205c7e9411d826e29aa02fc8410e8d0096382802500be41ca08cc43321c5042e2fd84b3079103f62a285ab22924b2c94440fb9b7a15148a4804d0bbd03de21986ca81eb015c01340f388964422076c157199d035e6fb83808197015c87640938082024c4258ba8818f4ea430b40b58bfa186a059c275049502ae7a68f4f1c56203c69e40a1847e2dd204fc04106fa212413a8469158501de1068207079608cc074406fa10e1c5a032d045267e156a023c3cb008d017e28984a51fa10136028811f037a04fa024c2590009011e2fc8769230a185a01ec03d0c7605bc1be816f0636198c32c8aaf152a17fc3708ad50b023d1c82e858b105d00f618d824f0c4a21241c28ef880732bac5e78c53165a1d5c5d04037840a008e38983070e2d008613886ef23a5004e8f8924c801f1654265400d8b2a3e72002c0211d7e004c68c8023001e37040098d1901da017c04180051e4a008475f810b0bc6003410881cd03ce07947948f1d1cce00dc230848b09223c842808f1f0ad60ff422490290fee1fc439f82e5096a11ac789812d0bb500de0108ebf0216001479285e3001a1884108400d80423afc0028f250bc6003c6e080131a3200dc076810b033e00343fc85370a5e039c27885090a0e142c2668f211e46028420087410fca12c433484a907520ab2006c0051e4a124478f848b1e420ff40038461033e008475f85e3001e37040098d1901da020c0858039050e11ac78985db051a437409682031e3a12d40068f2b00de060201cc00f1b82004c68c803701da0014792810b0e721cec3f6874322d6028479584cd0a1614d2009c0051e4a1f440108ebf002641fc7104027827e048c2ab4013800a3c947cf8cee801f001479280211d7e009c0e1800f0156004c68c91c51f664582009c0051e4a003c2708f23099a008475f802703723a7c0e18e210232067c0ac81671cce3c9c23e804707d20fd47948f1d1e2613f42ce82e501ee1c8a007c00f000a3c9429780211d7e009c0e18e21002634640ac8e6702ce3c9c0028f2508fa07940458039001a0fbc38c4039800a3c940108ebf004e070c71080131a32059c79382a11e42124478f83fd08c20564733850103723a7c02381e50072021408c808b1e264e1407b820104c2446c16f842909fd004e00780211d7e009c0dc8e9f010a070c7108119000a3c9408591c500923e7c230848d1e3e3c8403283fd00263c4c29a850b0d663caa007c0211d7e009c0e18e21000a3c942f18f2702ce003a013c0051e4a008475f810b20d2346401e82110bc63c9c28b8167004e388201ed0691a32017c0028f2508ae3c7c0108ebf039a078c0f381e51d3e3ca478e8e67010a056471090fb01663c4c26684e101ee0b9479183ff09fa1d3c0f8400fa0d23462002c10b007a008475f804d000a01dc1074005800a41a40078f2100423afc0f28e671e5215ac2898d1909f2145c2c581aa80ef013401e800500423afc085820700ee346404f90052582388400c8159029e)))) (q (q (q (ReplayFast.packedGroup 6 0x16dc455421b807e2492108c085010624b491188aa841716ec2dc889a84070214041820304160e8c4ac92250f921f2c3d288090efa0eac45e85bb036604c48a4820f032710640448083010e0fdc4fe8193087226ca107c3a91225082e10583ab0422083c1d191fb1231083e10583ab041e02141024211841e020c01f420f841e0e8c447420fa44a0ca43e38fd92612220a105c3ab04160ea4443420b810a0ea41d188fd040b453c088420384060ea448442038406021404383a324ca0022101c23d11c508064b3800312d507ee0ff85ca83e320a43c441ed882e1fd20f5c0910f8107a63878fe30f720ca41a18aa5047a2c020f3c3ad25e1078e50181f50ccd077e2ae804b004d0776382839a83b74f940d541438b0a14740a141d9885e4dfc77b41d5861a15c20e9c39d1f7d073678082791e3507264039032838f012c24e407380e62b6a0dec131031103d621c810701ea16c20dcd2ef098d06de30381a58e6e068e7ec92a8804f009c2ae40f381e648f20d0c5fb13050656219843c82cf16d40b341938d361daa0c8c26d0f65063e3028632831305d41e4418589261b8a0c1d2fd03910606379826682cf1a349a441658d2a264209fc5b92355044e2dd82bd057e4bd2088c1370b764bb2087c10f154e0eac052410f82222aec0878a9b03560294031804f0bce2a343768067075a29f40898ab908a61f5c09f85b9083e2ad209fc063021e2a6c0d581111576179c54686ed00ce02941d6804f14fa044c55c87d70abe1ec48d890410d3604c44c78ab4822715ec2d985bf0abe4cec23987b1057e40fa088c06311a616342f9410f874e029605281111576018c3748a11262e2a6c19485bb009e04dc7f18695075229f2052ca110222019c0878aa70fb22aec03186e9009e2ad43498e8901490446031817b1422018c0888379151a044c6ed4111954e2844031831915720dec09b81f327a24a8454d410f942208e40878111151a4abc089c7af00c61eec19381ab266e3f82088c06306f22a9c09b81f306861ec41df410f920e018e03180411585018e56180630472031e39b806680c72b0c0b78a8d255e48a43d787b10f761f6c31d8ac302de018c54d87370bf6031c7b981ff20c21da2031cac3151a1b840318aa707664c64995406380ce018c7b983a9008d018e561810f0f1208e41d18a9b207e3f6455a8ac10d1a0a041b685b91572018c55d410f95863dcc020810d8dde0f0207fc1e100cd03ce9df884481672ee41878b1a813f1a541d68b1a81334e245b740478d461bbc8f48046812b12ac346817927a20c5482081d30f6a1ebc3db884110321f0c3be8f870b4a44f40d986c70a82150c14b82990132025433885050e5101e634a886c80eb178c3fc4023953e0174331935b17410026004802327ca2e8202ec16f17424f940044037a08e0e1400840238cc62a7a004cb890cca2a7a001d1010006008c3778f3d046609fc11080dd0d5a1a7418c805d0012062403185450b16207c45991490e9202cc58e81eb094a138c2f780e9072e0ebc01b821b054e08e403a816f0cd61afc338926f107d01d61d7816f02c9018e004838d0045002602e802301ba0bdc00486d700f1002602e80230dde44041d382f7000622cc031875b09c20022031c8b300460bdc06e86ef0ff50176459802301ba0884377910100ba0bdc031875b0ff64a741b1882680c7008c03a805d804601742fc86ef0f15017625d802304fe3cf402e85551166027c0c4813f00961514031862a813f22cc02e802300eb0bdc2a2806380463cf435680dd04421bbc00191010b5607ac10d840713ba1d7a02ec02301ba3cf435684af22024a8402e84070466456c17f405d8bd6443440f4037821e044c2f54023863200dc02e80032202008c37887dd0326151440f88b322921e3c22383ad0c2e00f2011c0370bd6017401193d701a222cc1b991488047000c1bf80370bd6018c02e9101004603a408685ed1c15008e03a805d006e17ac01186a90d9e01e62d487830ab501d638c90ff00061c4c36785ab22ce1b3441d837f0b521d8c18184ff00761a0c020406b8e12297a031c5070a160baa02ec0370bd217ac25d806b00ea018c02e858b0a4a207a02ec54500ea0174035818900f21ba436c407980ea01ac1d2800300ba12ec09f80df007901d603580370bd601e429180750d9e16ac04f871903d60e5c8b1409f806e17ac03c852300ea1b3c2d487830b561b3429387e70d4217a4880875b00d6119425d80032222059c071830522c60e9409f80fd01be027a03cc06b006e17ac03c87130a1601d203cc5eb0d9e1d7c2d4407580461abc389406b8a8a06fc2d54037a20201ac03a81b70b5616b43678679006d01d603584bb000601e407980750d9e200a079d101032203cc36785a90b5603fc2f2889f053a0f4438c839305c103fe07986cf0b521d8c0358079063241fc00185750bc60dfc2aa858b01fa0da4342873703562d4c5298567177103ce03580030536008c389849f0aaa1e3c07d86ae80f301ac25792a103f501ae03590ff0de2440403c8785006d01e603592a103121bc42fb805d0e9101ae0358079249a172a03cc06b000601e440e831900060e9401e407983ce000c880807900160c1c28783d92462083a03cc1e700d6000c10783ad000620ec01e406b916601ac38c80030e261b3c2d591670272) (ReplayFast.packedGroup 6 0x21c01d41bf836e00ec04383a9164906ee0b7803a836f4f940d5866515ad06b632e8ad6834b4bec8b29056810f1bd40b78b610d2a00ec4e48659186206940438003184e1c140db872d181616dc0d68a5d04720cea043c03b0cb230c4043823d15ad06c638290de835b48a4330857506be06aa0d1c695047a0a020acc37d02b102d621680b481db07b4426848108da03b4659409581e229dc5068a81019e2a12000c0010129064e7578f3507123d020c8c213018505de86280e5029d0566042803a825b16dc3e1881902f21c8489e411b964e1c1438386c518522e6c0018c2f074e297c0fc8e870fb61ec49848ad8823316e439681a3214d044611e81d481d3199406340cb8cb6031e05280cb018e03dc09640c7818e032c03380e90cb20e945ce847f181e1a4c1d682cb03e103a632c8111008207fc074411198762e74612857906560eb409b8a6281d3193c61f40cb814a2fcc571865d1886094c0ac40c7814a032c063811113c62ca45f98bcb0d2a05dc08d8119032203a499e83d307a20d8401285e48237046c074c0e90075026e04d8f7882372f2c59489e324f21a8c35586ad2636064411083b107a6046c1b085150e15064698d8b29187a0e9c0348a6482ef029401e411181960294088812d8cc6018a088c31b007a05bc02087370d960644842837d086208642e88110818f0294063803d025a1cdc0968b29173e2f2c187933504820714624412d847203dc5948b9f179640fc18787b504821e946248f7905162b8c3b48158818f02945f98b11175e2e1c18780c704724e1c0b78b4a818f02940638bf281970294065812d0082198c327804715bd0566329803a825b2b8c594830d01d200ec0238c49058a1eac5cf40cb82b21964020864f187e1bbc35181cf0e2a272c1e38f8e814b076c9f280a5175e487c2c68beb019637dc5a540cb819e0eac52440a5a7ca04b405293e5009e1ba4033812d01962f6c349817710a21ccc1908fcf17d5032e524810f01960e940aa8b86819710e4524804f162201a45f5858d0ede032c2ae412da7ca019c09681e117b504b69f2804f243e15d42c6812d17d501a634a81f900d1044608887eb1e910446358862c8203194c50f40e98ca62b8a036d03f0f5e3f6440c806d0b46181c606406d80da3042044c6f10dd20e02043d22901ee0f12042cb6300922b62041c003189d0206853823900db1a4c1404069947e4d5a01fc3ad1ffd002e381836e8003000432c866311d2198407b810e8003000409b800b02220004042808300d200fc3d3877d036616dc10040698002021404185bb03661dec3d2803f8222002c466803f1202020c0438695061a0b1a005c00b000200fc042808303e604dc0d6877d0fc2486c460400b800207cc187800125ee021404180870eee1e840d8870d058d0006040819302220004449803f110e22ac03488a70a8a01b41d780890106021c0b2800b0f4e1c0c40588b7077a226c25f85df073231fa036c081000201a445388ab04160bb444b865b0ca222bc97e839080d304440008893115600fc44385b300d100fe000808900da040401f88a7115622847be88230f9a4894074403f820201b40888083037627444b3890d0eea1f0c912894b254200fc49441bb8222040404481bb12d6258c7be88230f9a0e9410741bb8b6e04440808081010a02240df89bd0a7a169c41187cd244a0e94011410183260202036c06d022204041d2893c820304040dd8081037f24340fc877d0fc20dda0ddc00300da0e94004410180da0004074c3a5111d01b600080e9020248943e28003115601b40404101826e08a2074c595000204440428201040a224a040c001117a020407485bb020103a60888979000222f40428083010e06ec48981650f4e1df407441bb83761dd43e19225074a25620ddc11112f2000445e8085010603a2080c00313e5020600088bd022225e4042808313c216dc04080e983e606c2040c001117a16dc04280890eea206410140698e0a002a000c001010201a2005c083010e002a040c001010a021c1d3895924ca08f447b4069875a244a000c11103260002005c69523e500061d383ad0102021404386e904224bbc000924d10764f6c0fb81011d5a03a440e877100163a340349299231d01a622c8085010e100c0348eab1d4a174c4b5830f121103a61eb80e8820319f412a40e9810203a4042808708b23a9c1c5810106b61342000c2110dd20eb400082550cfa20ea000c1c10106021c9268dc9136e365c0df81bb0002055c6d74211875a08440e0883b011202140438ea9075a493418982351f1e3a8c2ee83910dd2021404487950c4e3ada108d24d0dd2020c04480871b9609541778313046a376449d8dd30f2a26dc6eb831b1b3615ac6e7834f11b1083e912893c8327163404085f28223044431883ab117a0ea448982111412083c4fe8689010a02240418087074625644ed87c90f4a202442081930592109433b42038406169a107c2111412083c89c88430f521a2c47b8083010e1e6a108c3ab117a0ea44898083010e0e8c4ac92250f921e9440483f713fa064c03d86950841080e29e89cc8223080c108821f011204447be8083075637dc10d88a082230214411877f0f9a044491283a30756223a114d1332449087e04283a3129648943e5877d02220eac4534211840637dc4e883ab0422)) (q (ReplayFast.packedGroup 6 0x127201bc0110e4e02a4056842f278a139c2a282ed0c1612dc1d0803307520e1401ac64d029500563da86b90d82017c35b4011802a0bb400892791bee00f2008c035085e005417691490096498c01b801107ce4a7a025c01505da00f421791490a721bc41d591e1053e091c38081c6806b005437887d6802b03840a4804b002a10bc029817524f20d741b884cb01ce03940858035232e053c2ad859f194e0f9c1c2414f9bda15443788394806b05d42179263131e0ce401a40e18cde014e02580e100a5052602580e120d24ec4029d1e10079012e00a842f18ba392c2a38053009641a47d7929709d1038600a842f01c2392c37686d72696139a070cdf7002a10bc070849d1f960d7401e40e1a0d24ec401e4015885e1c9c2739069002a12744e2876280a710bc2c784a2802b052400a842f0ab61b3c2ae84e70cfe19f4393906907463e3c31f810e802b10bc2ad8c5d278a1c9c0708015007a014c4c740e1845e03820a4c42f09ce4f1439384bd20d201440a48fef0f32043e087849c82931c9c028842f09ce19fc33e93c520d2154419b8371045e11344b2859e822304dc52f410f885e122c20a4043885e3b2c26684610e4e36c424b848b008633dc766841d244211aa085d019029e15242ad40ff8e4e13b424b929a81e707940e540e9a2e20122065c50903a502ee330804e80e701740274063844e018a005c0bb009e01cc0b683ab0015031e216843f07c50296328804e80e7032c0638073014a03a43328a8281d30eb400540c781d201cc187800b15ba031c56d93290fbe078439986091589031e318807380e6198406340bb88c2031a040c253009d01ce08780c680d3148425c40238a32013a005c0c70016198407f80f3001604443308bcb03e604dc011823902920d0a011c111001619840798bcb03e604dc3ec870b18221a4c93d92e9173e06d404e81d4801718c401180690222002c5bf8111018e19845e580cb178e1ba451d828912d21a2434a869317922c1c0858bba801701a401181ab0b7607e406580c70a3a198403980bb06961784188830f10621ec40058a9d15ba2b845419041010204c40c48ac480e714740fc85bb18862e7c2be8073037e3dd2039c69516521a4c60881bd03f20b0c1888ae2804704445e28069004629840aa8ada80d301cc034411ba7ca051a034c06902e2046c3318b68823705c433181710222046c5e58c3d03f206940eac3a5165106fe2bb8c2882e3031c3308ae2823701cc5328663142d01ce0398069818e01a43328ada80d305bc0b880c7022206ac33983a5165206fc0348577023506ae07980c682e3031c088816d8cca2aaa088cdf7022103fe07f8c42828f19940274111818e04d4039810f8cca2b8a059c661016503fe32f8ae2816703dc0274073a43e16349f2804f243e15d4059807327ca013c07f8a2b03ea04dc5488455028503fe9f2804f019e03ce3328a1681674f940278b5b184629646ed81f5026e1edc39a817115a101ce5308b65026e376c0a387b70e6a01cc0b6409f868a01043cf878080db0c6c312837d1b99019e38181670b6a202c03c40638f22272a02ec6510cc200ea027c04f0c62018c033806d009e01748fd8bb480cf0174036804f00ce47ec91e85f91b46257c02d93bf2616136202ec06d00ce0604036804f00ba018c3398b8c80bb017411c806300ce48f4087823d02aa2c5c1d68a4e80bb043c81f87b10fb60174188932880bb013c036898900c62fdc37680671b4648f42fc8439087e10b411c8bdd0eda0f8c3498beb0b6a0a0402e92c90c2611ba036c04f00ce1ba40368da305e220ec49d84430eb901b60d5809f00c62ed45a78bf700da179c1d38b8c813f027c0d583ab00d9027e02780f300cd01b60318b4f17ee033c52740638ca6043a030c593128d013e0318663009e294c1d68b1b00da013c529809f00c20a040ed406180c22f7c2dc85b503e101b611e806280c3013c07f8a52809f02cc027806703ee075460385fb00c22fec0018bf3035614f409687af0b8e40fc4ab8bde80c3019c0ea8c070bf607dc05981111772266c0278069163601b4040806117bd01b6088804f177201a458d81f903aa301c0fb806701662fcc9e8813103121d4403641d581660ca4027868903ee0532059cb9101664a845a940b382222ee41d280b3076d044603381d50bf608041d18b9107522c6c34a81111052411a088c3a317220ea458d83ab14a62f7c0879399214a04420eac3a317220ea458d81d5180d08061d58a5303ef16dc2dd81f197e6000c5fd41dd9052429a0d8d2b11fb206c20edc3a71721075641b8062838b434c00441c1902a1eec19381dd028e0d443148572837f031c5948bcb14ca1474187834a82331a4c08c41bb8ca62a620dbc561021d0686098927a826b0ea4353873703421a9c09a83ab1bda41b408341a1826a0684353413583761a9c0db8737037e05bc02085fb0caa04d43b8822b055e1e4a0dfd31703771a9c39b8fff0d4e06ec0db83a3037e1e4c02041bf8d4e0f0c39b414182824eba0ddc6a70d9a185421c86a6836f0ea43d6873725960ea40db8b23075643b20dbc6f5037606dc8a441bb8aaa1b2a0dbc003069903b6076810e835b14f40964087837e2f0404381ad186206dc01d873704722b5c0dd8b6122e20df4002827d074a4e1c5cc41bb836e06ea043cb25036e) (ReplayFast.packedGroup 6 0x2141d284fa810b014c5bd80830036000c005806914ea16dc98d870f0f7249b2041c0530006002c0348a750b6e4c6c193807901064f240a6408380a6041c1d2813125e2496a03cc05307b601e40438c53010a08e404187d92791021e03480790b9e021c002859301e9021e029806900f218e461c8a750b762ea41948c21279209947f185750aee04c489f804e810b014c5d4806914ea000c005817901260634425407980a601e462980530d7e020e029806914ea000c00585b7175205e4194863910ce1f0c26e838f031a2dea03cc05317520ca431c806914ea16ec35f814c80d30e9c1d68053175201a459c81a315ed01a602980690106000c00585b500f1020e0298c530b7201e60f08c2080d3014c03c8c530b7201a203cc0530006002c2da806998420014335405f8a8a002a029c66300a50166876855a80a705bc0598659013e2a52028d1490015010e41686d8806f16a40054035903e002a018c0c70c2500a60f98137024d006e02c8a71026e00d435b8029174a006c93d4029806e002c01a8c4f00b21adc538813700522f4c018819a806f016401a86b7189e29c409b802917a607cc3828043006e014201ac05914e204dc0148bd303e6000c01a800b02061c142db80531749016602c819f05b50166014803c806f00dc58f92f48053017c61a8059000a013c0348083001614f40148ba502f20ca409b857f062a0cfc1d887af0e2e08846fb86db007607045ba406980b200a45d2870707522ccc2dd8079104230d42d1800b0a8a280440f8c5902e61e5a02cc05900bf0eac53840599bee2dd41938137183616f42c183a30f0e2e92029d2e9036a2c7c028c3a51665012e002863a808300b410440378e1a0b0493987790efa3f643f0834302260f9201aca71026e1c3401a8037174a0e8c5e981f3074a2ccc16081b50ef21df41734037801604dc386904102f24f443d787b703e61f0c3be8bd3227a06cc15d83a9166500c61d285f480372e941948c4f0b0600c45388137067e1edc4198143003500d62e7808280531eac01d865315e1009e673859d1aa9007e02787f3003d009632d804e802b2aa408d80151785006e002804e802b05bc00a801b177d005637a8014803702ec37a873715520e0c5a1825301d2021a00ac65917850046001800a800b4f9400280f7002900160088035002a196401480050082027c10e401580360054014842f0aae458401386d32385005600d9279007600440c28015001600a401a8575004a29ac5b78c2f1bb614f40e087ae804b15d400d801500160014014803525aa004401b85bf004a12941ae85130462176434b8239240620c2012c123022e07d4519401b802200d4014801b002a4b540058691004a1c14028804a804b00540128029006a0044217806503be0ea41c1819080a304743e78137036228ca025cfc524b60282021ca710dee4f445d240418cb2012a01ac82501f201442c585c9005311fc0f0842f0052156c29d855d0aea001400a800b002200d409a86590dbe1be442c885710be206c3dd883300820a445df8b9701de2d7a020c009179a30ac18b8b6a806b10bc014855d002a0094018c3ad0be900a61d68011085e01041d583830f7e00d4014813d02760ae4034803100ca0c7c0218053007a49e433d845f0c4a158c0ac4053800a04c4008865903c2012e16b804a8087001400881310aea010c32c81e100971b7c37c88590f624a52021c01503c2012a020c035006200442178065002a175c02083ab25220df483492f10386010c0614035827a04ec2178015006a4f14276841303d6074402086bf008701040124035815e001409e813b0116104c09080150082079c0124005874e11fc00280410cb210bc87180dd013e1702002c0350022006c93c867b070200ec00280850202026406781ba806b005421780350aba1a440124035806a0e9421780530e4e010c24b81de80a7183400a80510b92012e2fa80248087183400a85f5004a076201ac60d006a07fc0534035885e183400a86bf004a45840138059014d006e5ba8c4f186a033c5384015885e452401a801500a6006c16692792202017c0198051014e00d400a80531fe2012c00880410b1610bc8a483a9070608941098042814f0e8c01e405f885e12ec8a440538a8a10bc8a491010c4604ec1dd8758802b012c01a92790022010435f86ef059a10bc8a481310a8a440400a862302764e841b380330eb23fec1d683250c7e1a7435686110772029c27484a5067e01043da87af10821eec02992690b8619d2029c04118722dec7448fe0802b012c00880410c7200d493c86bf1fe210bc8a481310b1622cc252805300be410400a927a80bf2cfc27a925a80a7012c01a801100823fc42c5842f22920ea41c182250426010c026881e808749e421780ff008633dc14288631d71012e21780fa806b10bc2e5823103c203f2008cdf700224f941c28182802300446fb803d0b1e487c01e4011885e004429085290752012c2c7848b075a4f141c283a503060a7c2e5818f00a6017c05680350065017e0c786f3070a060c276805f05ba218c2e6855a80bf47ac099405384c643ba025cff122c20eb42e48059085e077c06e81d8802310bc39390690022043c1b8403794be20e45cd4011806e004439380ad085e139c9e2922b053e012c30086a50d46129a025d0691f96))) (q (q (ReplayFast.packedGroup 6 0x45634980fa821706d40278d48820b1b54368863f0a22209a041d32d0075005e00b808281e732dc0da8e3a815b02b411e808681cf35942ce8d6c81c7067c50c40d79dca3b8c2ce8e948193067c7ba40c58d3e3cf401d40bd8dde00ea058c851214e202411c82690e5602f204ec6f10911026634980fc812f1a4c05d4091a4f6111409881730b3a136c0e540778ada028441b80ba80eb024400540719d76343c0ae8e6280ab00ec32980e880831974074403381fa0c44050402d8ca600ea011c11f032d007e2558068802f02b404e8102801b197400d4007801a005c2f580070a56148c1d4801f012e1ef2003c0170bd6001c470801f802e17ac0988007001a37dc0a981051c15005e3188131000e00341d58207005a157408585e3003e005c01192410191007e098802d0aba178c24d8131005a156c367855d0bc60834003807700fe007a016c207041a18c40988007001a0eac1ba8df702a603142f1854f0192008c00b91410c75005e09b80f4801b18c406b40078c6204c42c583ab04ae1b3c09b812105a100160a880050dd63f3c0ce800d075a054400b802d0082001c00286eb1f9e00cc1f191fb001a3e7c02a831b0db20d9c17c807100ea072c8f280b1004a17fa020c005005a054437588a50082039c28591d30c810106002800d002e00b40a886eb1f9e001c04c850306ce01c402084e501c614dc06983ab074e0f6492640e38a06061c079812e8133001401681510dd605fa019c427085614ba016d30b00090036002818f114a00140a886eb1f9e003410983f304590036006802d000a05443758fcf006500b60028151045a0f9c926400d800a005c0a886eb1f3e3f3c003800d005a479490f822d23f6153c0d3839f0db2214c8e3860109be0ea41d183f1049a44240c280e323a61622006cf9f006a00340ac8099036a3b6c2ce8e90813333642ce8cfe805b229400281510dd63f3c10a88550c42187c38e8099032e066408a81250256047c36c85ef0c023e7c0198159074a0e5c598802d0e0a33fc67e8cbf19f2165c2cd83472231056668281b51dc1026600281510dd63f3c310871d10aa00da019c025047500b60da922e802f00140a886eb1f9e10d421d852e800b005c2198033000a0e0401640338302054200bc01b000a05441378024800b067431d819d0036197424884850132001429a84a10932075c019805f0a92154c12e819702b2161c00b4033833a1214213843509220544003841902c2156432287830016047c377850300663fec3214161803600140a1851302c219140344161800a07040298705206902660ce801b02a2144c20c85070a12142c0b086f30c7a476c31d86d300d2001401b805302ce12ac40288190cba03a47be809882c3067400d80250a0e05a42a980370a1215540a88f9f0a161904073819d00360014029826b0f221814343806909560e040b0416982a21424285864101ce067431d826b0c0a18f43678070805b00b40b4415182a200ec05281510866172a0cec4330ea505460a8818f028e14bc21c818a831f124490f417b80be15620a8c151086618c42e541518c6201ca016c17b000e178c2aa8f9f1c16029401d88a5005a18ec21c876104bd00b6016818f02a105a67cf81691a9606d44528f5a82d33e7c0ce81b3114a35120b0cf611a8e05a40b08ecf20ce39ea0e0c5b30b6a03ea0dfc05f006d06f63b88292809f11b402741bb8902013a0dac475009d06ce238804e836311dc02741ab88ce013a0d2c47b009d067e28e804e833b120c027419b8aee013a0ccc595033106462ca819c801716bc005414f8986002a094c54d0015049e318821680c7018c33d4123866604a2040c70705e90186332808080bb08f4074400380060014027806100ba006c32f80f680c3048c030404b80ba012a091c5b70021000e0308003029d0176002804f25fa0172030c123000a049c2a2819100c2006a0c8c123000a00920c6c6ed0fa21bf2084d06900fe3a6c08480d10fa90626400804e830b093c02a85550129060e7fd827280a7014c3a6401b80a6006a036c05300d904460298110823b014c08e410180a604020bac05303d101ae029806a82e3014c112403980a600e201dc053007505be029860282db014c32b415980a60b8a0aac0530e35053e029870a829b014c29f414b80a618e20a4c0530d85050e0298582826b014c312413380a60b6a093c05325a9048e02992ce8243014c45f411b80a6244208bc05313e9044e0298c2e821f014c5c0410780a62f3a081c05316b103fe0298c0c81fb014c5de40fb80a6305207cc053135d03de0298a1e81eb014c52b40ef80a62892074c05315d503860298b2c819f014c58540c780a62452061c05316dd02ee0298b928167014c58040af80a62cfa056c05315f902a60298a36814f014c55240a180a62b3a04fc053164d02660298ad88127014c545408b80a62aca043c053153102160298a5e8107014c519407980a64f22034c05300f22f5c6fb80530106314c0348a75010a2dea041c05300f22f5c0348a750006002c041813706861ebc61c853d010e2ea40bc93d1109607bc6fb85e907622dec2ba82210dce070401d408780a601e41d18bd68107014c04193311671020e029807907522f5a03cc083254201e2041c05316f601a453a808318a602160678c388107014c5bd80790106) (ReplayFast.packedGroup 6 0x6406881970ab61b4c30c83a90e0a051c372802b03c60054501402b851e009450d401f8002487c00f86fb120d007e0008631243e163c1d591fb0dfe0ea41d183f300ca007c065852f0056260c30e86970da6015c02c402b8312093c0f1802c803f00ac00f80e51f6a06fc884801a8067344c0d28f08805b01c40d281ab1a2100ae2b4801f804e007c014c1a503563572013c1bb0362013c6a9401f9aae3a140ae8ed68037006c00f8027034a039c67640279eda167475a401f837606c4013401b803606ec0d88d58803735b40d28f6e802f241c00040158b660322006d24d000100266a2810b03763d62003c6310001000e04680748003012c00080090e0e01e400180ff0b7204fc90b872d10ce202c3d28fd90f860054042800700d6027c1de84a5001a006c1fb864701820a2c01d90d900d1003609f880b0b7200340df40078752001a001c015002e0024000857b0b9e1c1c1c380030262146c3b3814502f601440b181570b2612542488035221e334a001c009002a000c03c927a802f000c0048079005900561d580078002002403c80070b72007c00b8001000e16e42e7800900f246c43ed927b015e026400a81fd1d0e0eb404f401780be03640008007001201e400b401fa36220c200bc5b90e0e096c20c81a100a100467da81be800f00cc07f8011020603f400483b30002173c003814d0e0e01e40cd801707be1f6c3e281110889005e2e781c100550046008800700e608e4151863a800f001c21980110472005c0504011801203f4000903f0f621f6c0199328800f014c00d40018002007c03480070052006c02980110b6a12ac810869d018900a60048079075a000c014802da18e03d2014c3ad000600240348079005200ec414923c805300442558003001201e421b8841242d001e0048079000e0a0411c8041003648f402a40078002000c074865d0036051c9da80448003007c0048387000200e400480690e0e01e40088007018e15b425585b50b8e485c40c87c3107a202421b803b0dde027c29e92e70e6203bc38b82d1017e0ec42c5851311c240cc0484007802201a4003800900220e1c2da8076800f002414a870700f2485c8d8914723361c3c3d288410fb60ec43dc80071f1a19d407c80fd095a0ed40b28e87048621ca000c01f00d2002400080e1106e03a2003c69d0d3e02f438a400180d200040048295000e00441c39041108e1ed41d88841011e00ec99e869d1f1a01da000c007002200242b6811b0b6a00041d580ee803f0024014802d020e00f400f800300be01240bd855b069a011a024c11300be045c098813d0276410415c87af0f760c5c061809d029e00da023c01b005a010200fc01f075a00b40048079023a49ea01ec02d00121c1c07d81c10b8e1f0c02a8009070e1a8c4e5828b038a0ec4364402d81ba007c014803b075a00b4323801b15fe1e7406a801100120e1c0a090a70526377a016c009002204cc0bc83ad000601e41be802d0116021c1d98080805b00ec323801b15fe018c0ca804902d900a61d4801f803e00a40168041003500b600f8029008e0152014c009000e41043d787b70efa00a401d85cb07560044004803d020200b4096853d013d00f607a81ad01fd00b60018007002205ac0804029800e00441c386ef0d4608cc364860112c20ec4423828b037a1a1a00fc029020e00f4070830f005a0384004805d0382007a02ec07b0bf6038405a830f00ba045c0049387018610fc02f809c805b17ec08b80fb00120e1c03c82390caa0a049c385b50186017c0a780df013900a601e8011001200a401680fd0b6a068c045402d80f200f401485fb0012077418d830f0022002419483870b6a05bc050938701364c941c2810305160ec437884af0326048c0c840298022002403c856d0b6a077200fc1a301d10036058801f04d1002603080090746003200bc653010500361d3831b001a01e400192a106fa3204436877d002e024c045802901ed005e18d837d190201e4001870f0f721f8c01e802d00da019c957801680cf000c056823d24b6033c07781a907c900b639780b7124202e4069932d04e209d2006c3a30269002603080790176029c01680970166029c11e830d00121a8c0aa8139008e0a2c087809b0d8a3e2a004c0a7001a029c04b814b028e05d409885f900ce146c205800880cf02cc053823d061a019c20c8614812f16d42dc80110011019e0a5806900ce02a400485b9012d02a6008800702ce43c41a1409790da21447c5880b0e6620ac7834067829601a40878067002200242dc825b08a219b47c5406180f2025c0348703074a02ec0be83a9021e018400485b90e1e1f8c053865d066a006c0a387e90151018638180110b6a12ac2e3883d086e00ec053865d00c2006a088c173006903662528036815f05c4088811d0af6036204bc3a5012d02662bd8766812f01e404b80bb06da3f640998099003604dc3a88342813319740534097812e07ec0aa4097874a029c04b814f0aca00b204bc3a50022002405d851b014e2bfc2fd8097003204a404e80af0752043c1be81190622321c3aa8c80812f2bfc12490a680f3052403c83a5012d01e63498329023e004408a80790286052485383a90472026401993530679047e3498121012e047c07a8079028603fc29e812d0f5e1d4481f4121874a052208fc3ad0291)) (q (ReplayFast.packedGroup 5 0x10402b8065044603ac02e80ab22de0eb40314003802e002c02380070092005402f802f001a0f5c1e7835307aa094400185550022102400480ed0082015c030838b004e019c01b40278aaa011c024815b08720eb497f80f1269a2a1a004c0050007005c02f8049001a0d4c36c802f0006011c00a800700a20044013802900d2062402c813d06720eb497f8009005900be00b835b253d002e023802f001604340c5400b805e011c2ba80070a5e06dc0058131006201440128ac915aa1d9c5724031808e001c0db852f001604c401790cf10a60114322818a805f012487190a715fe00c2011c0270051008602a850b00b9006e86781088017005c044804b002e00d401e802f000e022401d8e9b0aaa154401480531f6a006c19286d5065e041498281d3007e00cc99680210046002c02681cf09d20d5c2c8802515923f8c2dc8ae48047005c01a803d00763a6c044802f0aaa1544014801b000e1b540299305020a074c01f803300424cb41928705039e0d5c0128fe30b662b9200dcfb504461b6406d80e5037e0d9c011801a805300a4035405386aa0ba2017c0170112012c00b803b006a01b422d91551d3600bc2088405081e00f422e8053037e03940c8801a80db3a6c014855500d7355c0da8f68800306340004009801214ca034c00903920002033c1b9000101960008009024d018e00485fe80c30024146405d8d42000202dc8070001016600484ea80af00248ee405590760002029d2c90001013e90f800080971bf400040498dda0002023c58f000101060048212807b00241bd403b80024f9401e803b1c56010471b81a505aa32da020c03d007601047154045800200242c690c502ee47740f6404180121ffc862403d9c7603cc0d981ab1c86433c71b403b807638dc0d282d9196d00ee31a86b31c8900e60048ec320a607b201ad3e5000100ae004837b002d008613c82850506348c87281cc803f13240004015a78e3a6c02840138c9206ac3b24009875200040098015243e163c00486fb06f215542a783ab0c620f2c0378021006a007c32086430d563f540158001278e028c00280ed100e0e2c04a401f8002487c00486fb002a152c8914013802a00140008015243e153c00486fb075200d41bc818300de163c80093c70aaa0eac3188013014603b42778807003d00d602d92fe8027004c000402b87d61c5a00fc00100120de490f81530b1e005480093c70df615542a783ab0c62028c0768fc10716025411b82ab214e062a004c015000a000490f80150b1e4f1c0008015243e163c116810b2002002200ac0010756487c2c786310aea007c8e28e9b00fa01fc920815f00a2) (ReplayFast.packedGroup 3 0x15804f008e051c003800b008e000c002800920d2490400082d900fe3a6c03e801b01a2035400c801d00b2065c007801301c6035a004c017000a011c02480090046007c119822306a60032004c017000a002c0238007009201a429780cd001a00841a98359035e062432180590da6010a002c005002e002c2aa854f219e011c0038049002200341e7835b07aa00241288439002a07b4012819f15c900562a790cf000e010402b80610716009a008c04901ca016c36e90c501d9002600b800b008e00940528007036e15542a790cf009200341a9835b07aa10240f6803900ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28368 : (runProg 6 (evenMask 217) (s28368,get4 s28368 0) p28368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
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
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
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
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,Z4695,Z782,Z782⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z7065 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z194,Z3967,Z194,Z194⟩,⟨Z982,(R (R Z5064 u84 84) u107 107),Z982,Z982⟩,⟨(R u52 Z1837 52),(R Z6495 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7254 u28 28) u111 111),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6788,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7517,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z621,(R Z4480 u107 107),Z621,Z621⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5519,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2252 12),Z6892,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u42 42),Z5748,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2616 52),(R Z7097 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z269,(R Z4087 u107 107),Z269,Z269⟩,⟨Z1049,(R Z5109 u84 84),Z1049,Z1049⟩,⟨(R Z1869 u116 116),Z6725,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2851 u63 63),Z7325,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4324,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5266,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,Z6812,Z2057,Z2057⟩,⟨Z3319,(R Z7590 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨(R Z1499 u125 125),Z5570,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2316,Z6920,Z2316,Z2316⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z879 26),Z4987,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1761,Z5824,Z1761,Z1761⟩,⟨(R Z2662 u116 116),Z7158,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4123 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1092,(R Z5134 u84 84),Z1092,Z1092⟩,⟨Z1911,Z6750,Z1911,Z1911⟩,⟨(R u57 Z2941 57),Z7416,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4374,Z493,Z493⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5431,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2100 57),(R Z6839 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z686 94),(R Z4598 u107 107),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1577 u63 63),(R Z5620 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2406,(R Z6961 u28 28),Z2406,Z2406⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z5029,Z941,Z941⟩,⟨Z1818,(R Z5991 u28 28),Z1818,Z1818⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7204,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4162 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5168 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,Z6768,Z1954,Z1954⟩,⟨(R u57 Z3022 57),(R Z7471 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4434 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1377,(R Z5476 u107 107),Z1377,Z1377⟩,⟨Z2196,(R Z6866 u111 111),Z2196,Z2196⟩,⟨Z3433,(R Z7755 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),Z4643,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5673 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z7041,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z4715,Z799,Z799⟩,⟨(R u65 Z1694 65),(R Z5719 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7071,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z991 u28 28),(R Z5068 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1848,(R (R Z6559 u28 28) u111 111),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7274,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4227,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z6794,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3181 62),Z7541,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z629,Z4488,Z629,Z629⟩,⟨Z1461,Z5525,Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z6896,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4955,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R Z5794 u107 107),Z1741,Z1741⟩,⟨Z2629,(R Z7108 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,⟨Z1070,(R (R Z5118 u84 84) u107 107),Z1070,Z1070⟩,⟨Z1876,Z6735,Z1876,Z1876⟩,⟨(R u127 Z2866 127),Z7337,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4339,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5290,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2069,Z6818,Z2069,Z2069⟩,⟨Z3324,(R (R Z7594 u28 28) u111 111),Z3324,Z3324⟩⟩,⟨⟨Z663,Z4535,Z663,Z663⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5582,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6925,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,Z4994,Z897,Z897⟩,⟨Z1787,Z5833,Z1787,Z1787⟩,⟨(R u52 Z2668 52),Z7176,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4136 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),(R Z5142 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1922,(R Z6754 u28 28),Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R Z7434 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R Z4388 u107 107),Z519,Z519⟩,⟨Z1355,(R Z5445 u107 107),Z1355,Z1355⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6843 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z695 94),(R Z4604 u107 107),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u127 Z1586 127),Z5628,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),(R Z6972 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z5037,Z961,Z961⟩,⟨Z1822,(R Z6131 u28 28),Z1822,Z1822⟩,⟨Z2719,Z7220,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z4167 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5174 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1972 u110 110),Z6772,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7489,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z564 12),Z4440,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1385,Z5486,Z1385,Z1385⟩,⟨Z2206,(R Z6871 u111 111),Z2206,Z2206⟩,⟨Z3441,Z7798,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),Z4651,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 Z1635 94),(R Z5678 u107 107),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7046,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4909 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),Z5730,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u58 58),Z7075,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4068,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,(R Z5094 u84 84),Z1028,Z1028⟩,⟨Z1855,Z6716,Z1855,Z1855⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7300,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4245,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1200 56),Z5250,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2022 71),Z6799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3255 127),Z7577,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z641,Z4495,Z641,Z641⟩,⟨(R Z1471 u30 30),Z5530,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2285,Z6901,Z2285,Z2285⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4961,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z5802 u107 107),Z1750,Z1750⟩,⟨Z2652,(R Z7132 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z294,Z4100,Z294,Z294⟩,⟨Z1075,(R Z5122 u84 84),Z1075,Z1075⟩,⟨Z1894,Z6739,Z1894,Z1894⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7344,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z440,Z4351,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5299,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z6823,Z2078,Z2078⟩,⟨Z3333,Z7617,Z3333,Z3333⟩⟩,⟨⟨(R Z676 u30 30),Z4546,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,Z5591,Z1553,Z1553⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6936 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4998,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1791,Z5845,Z1791,Z1791⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7191,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4142 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1107 94),(R (R Z5157 u84 84) u107 107),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1928,Z6758,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z7449 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4403,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1365 u28 28),Z5450,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2166 106),Z6850,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),Z5639,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2459,(R Z6994 u28 28),Z2459,Z2459⟩,Z3609⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3878,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z968 u84 84),Z5045,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1826 52),Z6199,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2740,Z7239,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z6776 u111 111),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7495,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4450,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨Z2212,Z6884,Z2212,Z2212⟩,⟨Z3447,Z7822,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z769 12),Z4666,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u94 Z1643 94),Z5683,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2512 57),Z7053,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4914 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1712,Z5739,Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7079 u111 111),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z265,Z4076,Z265,Z265⟩,⟨Z1041,(R Z5100 u84 84),Z1041,Z1041⟩,⟨(R Z1865 u116 116),Z6720,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u62 Z2790 62),Z7309,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4315,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5254,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2042 56),(R Z6808 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7582,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,Z4507,Z649,Z649⟩,⟨(R u94 Z1481 94),(R Z5554 u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2304,Z6906,Z2304,Z2304⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4979,Z864,Z864⟩,⟨(R u106 Z1755 106),(R Z5812 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z7152,Z2658,Z2658⟩⟩,⟨⟨Z298,Z4108,Z298,Z298⟩,⟨Z1082,(R Z5130 u84 84),Z1082,Z1082⟩,⟨Z1900,Z6744,Z1900,Z1900⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z7401 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4364,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2082 u120 120),Z6832,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3351,Z7636,Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4592 u107 107),Z680,Z680⟩,⟨Z1558,Z5596,Z1558,Z1558⟩,⟨(R u62 Z2362 62),Z6942,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R Z5021 u107 107),Z926,Z926⟩,⟨Z1814,Z5858,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7198,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4155 u84 84) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1116 94),(R (R Z5163 u84 84) u107 107),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1945,Z6764,Z1945,Z1945⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7465 u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z548 12),Z4415,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6860 u111 111),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3424,(R Z7749 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),Z4628,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5654 u107 107),Z1600,Z1600⟩,⟨(R Z2475 u64 64),(R Z7024 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3923,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u52 Z974 52),(R Z5059 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1831,Z6331,Z1831,Z1831⟩,⟨Z2757,(R Z7250 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),(R Z4184 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z6784,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7512 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4463,Z609,Z609⟩,⟨Z1427,Z5501,Z1427,Z1427⟩,⟨Z2248,Z6888,Z2248,Z2248⟩,Z3454⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨(R Z1657 u128 128),Z5689,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2535 121),(R Z7058 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z4702,Z787,Z787⟩,⟨(R u1 Z1675 1),Z5698,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z7068,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z983 52),(R Z5065 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1838 52),(R Z6535 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7265,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4208,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5235,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z623,Z4482,Z623,Z623⟩,⟨(R (R Z1445 u76 76) u84 84),Z5521,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2259,Z6893,Z2259,Z2259⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4931,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u42 42),(R Z5789 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u52 Z2619 52),Z7100,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z270,(R Z4088 u107 107),Z270,Z270⟩,⟨Z1056,(R Z5111 u84 84),Z1056,Z1056⟩,⟨(R Z1870 u116 116),Z6731,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u127 Z2862 127),Z7326,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4334 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5279 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2058,Z6813,Z2058,Z2058⟩,⟨Z3320,(R Z7591 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z654,Z4529,Z654,Z654⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5573,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2318,(R Z6922 u28 28),Z2318,Z2318⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z881 26),Z4989,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z7163,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4124 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1095,(R Z5136 u84 84),Z1095,Z1095⟩,⟨Z1914,Z6751,Z1914,Z1914⟩,⟨(R u57 Z2943 57),Z7418,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z494 12),Z4376,(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5434 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R Z6840 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z689,(R Z4600 u107 107),Z689,Z689⟩,⟨(R Z1578 u63 63),(R Z5623 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2408,Z6964,Z2408,Z2408⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5030,Z942,Z942⟩,⟨Z1819,Z6031,Z1819,Z1819⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7207,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4163 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R Z6769 u28 28),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7474,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4435 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1378,(R Z5479 u107 107),Z1378,Z1378⟩,⟨Z2198,Z6868,Z2198,Z2198⟩,⟨Z3434,(R Z7759 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),Z4644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5674 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2498,Z7042,Z2498,Z2498⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z800,Z4716,Z800,Z800⟩,⟨(R u65 Z1695 65),(R Z5720 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7072 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4062,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5071 u84 84),Z1023,Z1023⟩,⟨Z1849,Z6713,Z1849,Z1849⟩,⟨(R u62 Z2777 62),(R Z7287 u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4232,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,Z5245,Z1193,Z1193⟩,⟨(R u71 Z2013 71),Z6795,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3182 62),Z7567,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z631,Z4490,Z631,Z631⟩,⟨Z1464,Z5526,Z1464,Z1464⟩,⟨(R u106 Z2279 106),Z6897,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4958,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R Z5796 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2632,Z7123,Z2632,Z2632⟩⟩,⟨⟨Z291,Z4095,Z291,Z291⟩,⟨Z1072,(R Z5119 u84 84),Z1072,Z1072⟩,⟨Z1879,Z6736,Z1879,Z1879⟩,⟨(R u127 Z2868 127),Z7338,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5292,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2071,(R Z6819 u28 28),Z2071,Z2071⟩,⟨Z3326,(R Z7596 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z667,Z4536,Z667,Z667⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5587,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6926,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4995,Z909,Z909⟩,⟨Z1788,Z5838,Z1788,Z1788⟩,⟨(R u52 Z2669 52),(R Z7178 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4138 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),(R Z5143 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1923,Z6755,Z1923,Z1923⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7445 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z531,Z4391,Z531,Z531⟩,⟨Z1358,Z5446,Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R Z6844 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z7699,Z3380,Z3380⟩⟩,⟨⟨(R Z700 u110 110),(R Z4614 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1588 127),Z5630,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z6976,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z5040,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z6175,Z1823,Z1823⟩,⟨Z2729,Z7222,Z2729,Z2729⟩⟩,⟨⟨Z334,(R Z4168 u84 84),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6773,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4443,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1387,Z5488,Z1387,Z1387⟩,⟨Z2207,Z6874,Z2207,Z2207⟩,⟨Z3443,(R Z7800 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4654,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5680,Z1637,Z1637⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7048,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R Z4910 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1703 65),Z5732,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z7076,Z2596,Z2596⟩⟩,⟨⟨Z247,Z4071,Z247,Z247⟩,⟨Z1030,(R Z5095 u84 84),Z1030,Z1030⟩,⟨Z1857,Z6717,Z1857,Z1857⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7301,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4247,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1202 56),Z5251,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7578 u28 28),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z644,Z4499,Z644,Z644⟩,⟨(R Z1472 u30 30),Z5540,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6902,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1752 106),(R Z5803 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2655,(R Z7133 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z295,Z4103,Z295,Z295⟩,⟨Z1076,(R Z5125 u84 84),Z1076,Z1076⟩,⟨Z1895,Z6741,Z1895,Z1895⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7356 u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4352,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),(R Z6826 u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3335,Z7622,Z3335,Z3335⟩⟩,⟨⟨(R Z677 u30 30),Z4547,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1554,Z5592,Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z6938,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),Z5000,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1794,Z5848,Z1794,Z1794⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z7192 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4144 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5158 u84 84) u107 107),Z1108,Z1108⟩,⟨Z1931,Z6759,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R (R Z7450 u28 28) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4404,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1368,Z5452,Z1368,Z1368⟩,⟨(R u106 Z2171 106),Z6856,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3386,(R Z7736 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4624,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),Z5641,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2463,(R Z6995 u28 28),Z2463,Z2463⟩,Z3610⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z969,Z5049,Z969,Z969⟩,⟨Z1827,Z6219,Z1827,Z1827⟩,⟨Z2741,Z7242,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z338 7),(R Z4176 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5183 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z7496,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4451,Z599,Z599⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨Z2213,Z6885,Z2213,Z2213⟩,⟨Z3449,Z7823,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z770 12),Z4667,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u94 Z1644 94),Z5685,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2518 57),Z7054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z4915 u84 84),Z811,Z811⟩,⟨Z1724,Z5741,Z1724,Z1724⟩,⟨(R (R Z2611 u118 118) u122 122),Z7083,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z266,Z4079,Z266,Z266⟩,⟨Z1044,(R Z5103 u84 84),Z1044,Z1044⟩,⟨Z1866,(R Z6721 u28 28),Z1866,Z1866⟩,⟨(R u62 Z2792 62),(R Z7310 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4316,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5256,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),Z6809,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7583,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z650,Z4508,Z650,Z650⟩,⟨Z1485,(R Z5557 u107 107),Z1485,Z1485⟩,⟨Z2306,Z6911,Z2306,Z2306⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z873 26),Z4983,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u106 Z1756 106),Z5817,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2659,Z7153,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),Z4114,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1086,(R Z5131 u84 84),Z1086,Z1086⟩,⟨Z1902,(R Z6745 u111 111),Z1902,Z1902⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7403,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u106 Z473 106),Z4370,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u26 Z1296 26),Z5419,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z681 94),(R Z4594 u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1559,Z5600,Z1559,Z1559⟩,⟨(R u62 Z2364 62),Z6948,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R Z5023 u107 107),Z935,Z935⟩,⟨(R Z1815 u107 107),Z5864,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7199 u111 111),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4156 u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1119 94),(R Z5165 u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1948,Z6765,Z1948,Z1948⟩,⟨Z3018,Z7468,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z550 12),Z4416,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1373,(R Z5473 u107 107),Z1373,Z1373⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6863,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3425,(R Z7750 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z5655,Z1606,Z1606⟩,⟨(R Z2477 u64 64),Z7037,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3939 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,(R Z5060 u84 84),Z976,Z976⟩,⟨(R u52 Z1834 52),Z6335,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2758,(R Z7251 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4196,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5217,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z6785,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z7513,Z3107,Z3107⟩⟩,⟨⟨Z615,Z4464,Z615,Z615⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5504,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2249 12),Z6889,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3455⟩,⟨⟨(R u12 Z775 12),Z4680,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z7060,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z4703,Z788,Z788⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7069,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z986 52),(R Z5066 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1845,(R Z6543 u28 28),Z1845,Z1845⟩,⟨(R (R Z2770 u118 118) u125 125),Z7267,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4220 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5238 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z6790 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,Z4484,Z625,Z625⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5523 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2260 12),Z6894,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z4935,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1739,(R Z5790 u107 107),Z1739,Z1739⟩,⟨(R u52 Z2620 52),Z7101,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z271,Z4090,Z271,Z271⟩,⟨Z1058,(R Z5113 u84 84),Z1058,Z1058⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,⟨Z2863,Z7332,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),(R Z4335 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5280 u107 107),Z1235,Z1235⟩,⟨Z2061,(R Z6815 u111 111),Z2061,Z2061⟩,⟨Z3321,(R Z7592 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5575,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2319,Z6923,Z2319,Z2319⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z882 26),Z4991,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨(R Z2664 u116 116),Z7166,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4130 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1098 u30 30),(R Z5140 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1919,Z6752,Z1919,Z1919⟩,⟨(R u57 Z2944 57),(R Z7420 u111 111),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4380,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6841 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3375,(R Z7692 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z690 94),(R Z4602 u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1579 u63 63),Z5625,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2412,Z6965,Z2412,Z2412⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5034,Z943,Z943⟩,⟨Z1820,Z6103,Z1820,Z1820⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7216,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4164 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5172 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,Z6770,Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R Z7480 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4438,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1379,Z5481,Z1379,Z1379⟩,⟨Z2200,Z6869,Z2200,Z2200⟩,⟨Z3437,(R Z7762 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),Z4649,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5675 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z7043 u28 28),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,(R Z4904 u84 84),Z804,Z804⟩,⟨(R u65 Z1698 65),(R Z5723 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7073,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1024,(R Z5090 u84 84),Z1024,Z1024⟩,⟨Z1851,Z6714,Z1851,Z1851⟩,⟨(R u62 Z2780 62),Z7295,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4235,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1195 56),Z5247,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2016 71),(R Z6796 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3191 62),(R Z7568 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,Z4492,Z632,Z632⟩,⟨(R Z1469 u30 30),Z5527,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2280 106),(R Z6898 u111 111),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4959,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1746 106),(R Z5797 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2633,(R Z7128 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z292,Z4096,Z292,Z292⟩,⟨Z1073,(R Z5120 u84 84),Z1073,Z1073⟩,⟨Z1885,Z6737,Z1885,Z1885⟩,⟨(R u127 Z2869 127),(R Z7340 u111 111),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z6820,Z2074,Z2074⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩,⟨⟨(R Z673 u30 30),Z4540,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5589 u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6928,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4996,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1789,Z5839,Z1789,Z1789⟩,⟨(R u52 Z2670 52),Z7188,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4139 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5144 u84 84),Z1103,Z1103⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z7446 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4392,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨(R u121 Z2128 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7713,Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4615 u107 107),Z705,Z705⟩,⟨(R u127 Z1589 127),Z5632,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2427 u63 63),(R Z6982 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),Z5042,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1824 52),Z6183,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2735,Z7227,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),(R Z4170 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5178 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6774,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7491 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4446,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1388,Z5489,Z1388,Z1388⟩,⟨Z2208,(R Z6875 u111 111),Z2208,Z2208⟩,⟨Z3445,Z7803,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),Z4655,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z5681,Z1638,Z1638⟩,⟨(R (R Z2506 u110 110) u128 128),Z7049,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R (R Z4912 u84 84) u107 107),Z808,Z808⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7077,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z262,Z4072,Z262,Z262⟩,⟨Z1032,(R Z5096 u84 84),Z1032,Z1032⟩,⟨Z1859,Z6718,Z1859,Z1859⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7302,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z387,Z4248,Z387,Z387⟩,⟨Z1203,Z5252,Z1203,Z1203⟩,⟨(R u56 Z2036 56),Z6806,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7579,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z646,Z4505,Z646,Z646⟩,⟨(R u94 Z1475 94),(R Z5551 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2295,Z6903,Z2295,Z2295⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u65 Z854 65),Z4967,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1753 106),(R Z5805 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2656,Z7138,Z2656,Z2656⟩⟩,⟨⟨Z296,Z4104,Z296,Z296⟩,⟨Z1077,(R Z5127 u84 84),Z1077,Z1077⟩,⟨Z1897,Z6742,Z1897,Z1897⟩,⟨(R u56 Z2888 56),Z7372,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u12 Z451 12),Z4356,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u121 Z1279 121),Z5303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),(R Z6829 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3337,(R Z7633 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z678 u30 30),Z4548,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1555,Z5593,Z1555,Z1555⟩,⟨(R u62 Z2356 62),Z6939,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5006,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,Z5853,Z1797,Z1797⟩,⟨(R u52 Z2675 52),Z7195,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4148 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1113 94),(R (R Z5159 u84 84) u107 107),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1937,Z6760,Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z7461,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4408,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨(R u106 Z2177 106),Z6857,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3388,(R Z7741 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4625,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),Z5645,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2469,(R Z6996 u28 28),Z2469,Z2469⟩,Z3611⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z971,Z5052,Z971,Z971⟩,⟨(R u52 Z1828 52),Z6231,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2743,Z7244,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z339 7),(R Z4182 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5185 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7501,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4452,Z602,Z602⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,⟨Z3451,(R Z7827 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z771 12),Z4668,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u94 Z1646 94),Z5687,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u57 Z2524 57),Z7055,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4916 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),Z5743,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7084,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z267,Z4080,Z267,Z267⟩,⟨Z1046,(R Z5107 u84 84),Z1046,Z1046⟩,⟨(R Z1867 u116 116),Z6722,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,Z7320,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4318,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5263,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z6810,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z651,(R Z4520 u107 107),Z651,Z651⟩,⟨Z1487,Z5560,Z1487,Z1487⟩,⟨Z2310,Z6917,Z2310,Z2310⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z875 26),Z4985,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1757,Z5821,Z1757,Z1757⟩,⟨(R Z2660 u116 116),Z7154,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4115,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5132 u84 84),Z1088,Z1088⟩,⟨Z1903,Z6748,Z1903,Z1903⟩,⟨(R (R u56 Z2902 56) u64 64),Z7412,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4371,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5425,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6834,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z7646 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4595 u107 107),Z683,Z683⟩,⟨Z1574,Z5606,Z1574,Z1574⟩,⟨(R u62 Z2368 62),(R Z6949 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z938,(R Z5024 u107 107),Z938,Z938⟩,⟨(R Z1816 u107 107),Z5959,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7202,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4158 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R Z5166 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1949,Z6766,Z1949,Z1949⟩,⟨(R u57 Z3020 57),Z7469,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4422,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1375,(R Z5474 u107 107),Z1375,Z1375⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6864,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3427,(R (R Z7751 u28 28) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4631,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5656,Z1614,Z1614⟩,⟨(R Z2478 u64 64),Z7038,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3955,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u52 Z977 52),(R Z5061 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1835 52),(R Z6455 u28 28),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2761,(R Z7252 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4199,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z6786,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7515,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R (R Z1442 u84 84) u90 90),Z5509,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,Z6890,Z2250,Z2250⟩,Z3456⟩,⟨⟨(R u12 Z777 12),Z4687,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1663 1),Z5693,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z794,Z4704,Z794,Z794⟩,⟨(R u65 Z1692 65),Z5703,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7070,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4055,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z989 52),(R Z5067 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1846,(R Z6551 u28 28),Z1846,Z1846⟩,⟨(R Z2771 u125 125),Z7273,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z6793,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z626,Z4486,Z626,Z626⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z6895,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4954,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1740 106),(R Z5791 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2623 52),Z7107,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,⟨Z1067,(R Z5115 u84 84),Z1067,Z1067⟩,⟨Z1873,Z6733,Z1873,Z1873⟩,⟨(R u127 Z2865 127),(R Z7333 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4338,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5283 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2067,Z6817,Z2067,Z2067⟩,⟨Z3322,(R Z7593 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z661,Z4532,Z661,Z661⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5579,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2320,Z6924,Z2320,Z2320⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,(R Z4993 u107 107),Z887,Z887⟩,⟨Z1779,Z5830,Z1779,Z1779⟩,⟨(R u56 (R u52 Z2667 52) 56),Z7175,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4132 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u30 30),(R Z5141 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1920,Z6753,Z1920,Z1920⟩,⟨(R u57 Z2945 57),Z7427,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4386 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1353,Z5441,Z1353,Z1353⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6842 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3376,(R Z7693 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u94 Z692 94),(R Z4603 u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u127 Z1583 127),Z5626,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2423,Z6971,Z2423,Z2423⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5036,Z958,Z958⟩,⟨(R u52 Z1821 52),Z6107,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2686 52),(R Z7217 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4166 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5173 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6771,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3034 57),(R Z7483 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4439,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1384,Z5483,Z1384,Z1384⟩,⟨Z2204,Z6870,Z2204,Z2204⟩,⟨Z3439,(R (R Z7763 u28 28) u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1633 94),(R Z5676 u107 107),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7044,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z805 u76 76),(R Z4908 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1700 65),Z5726,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2576 52),Z7074,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4067,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,(R Z5091 u84 84),Z1025,Z1025⟩,⟨Z1853,Z6715,Z1853,Z1853⟩,⟨(R u62 Z2781 62),Z7299,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4240,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R Z5249 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2019 71),Z6798,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7571,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z635,Z4494,Z635,Z635⟩,⟨(R Z1470 u30 30),Z5528,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2282 106),Z6900,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),(R Z5800 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2651,(R Z7131 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z293,Z4099,Z293,Z293⟩,⟨Z1074,(R Z5121 u84 84),Z1074,Z1074⟩,⟨Z1893,(R Z6738 u28 28),Z1893,Z1893⟩,⟨(R Z2874 u120 120),(R Z7343 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z436,Z4344,Z436,Z436⟩,⟨(R u121 Z1274 121),Z5298,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),Z6822,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩,⟨⟨(R Z675 u30 30),Z4545,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5590,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6934,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4997,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,Z5841,Z1790,Z1790⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7189,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4140 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5146 u84 84),Z1105,Z1105⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z7447 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4400,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1364 u28 28),Z5449,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2164 106),Z6849,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3384,Z7718,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R Z4616 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),Z5636,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3608⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R Z967 u84 84),Z5043,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,(R Z6195 u28 28),Z1825,Z1825⟩,⟨Z2738,(R Z7238 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5179 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6775,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7494,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4448,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1389,Z5492,Z1389,Z1389⟩,⟨Z2209,(R Z6878 u111 111),Z2209,Z2209⟩,⟨Z3446,(R Z7809 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨Z1640,Z5682,Z1640,Z1640⟩,⟨Z2507,(R Z7050 u111 111),Z2507,Z2507⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R Z4913 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1706,Z5738,Z1706,Z1706⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7078,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z263,Z4075,Z263,Z263⟩,⟨Z1038,(R Z5097 u84 84),Z1038,Z1038⟩,⟨Z1862,Z6719,Z1862,Z1862⟩,⟨(R u62 Z2789 62),Z7303,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4314,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5253,Z1222,Z1222⟩,⟨(R u56 Z2038 56),Z6807,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7581,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,Z4506,Z647,Z647⟩,⟨(R u94 Z1476 94),(R Z5553 u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2297,Z6905,Z2297,Z2297⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4977,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R Z5809 u107 107),Z1754,Z1754⟩,⟨Z2657,Z7147,Z2657,Z2657⟩⟩,⟨⟨Z297,Z4107,Z297,Z297⟩,⟨Z1079,(R (R Z5129 u84 84) u107 107),Z1079,Z1079⟩,⟨Z1899,Z6743,Z1899,Z1899⟩,⟨(R u56 (R u52 Z2890 52) 56),Z7377,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4362,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6830,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3339,Z7634,Z3339,Z3339⟩⟩,⟨⟨Z679,(R Z4590 u107 107),Z679,Z679⟩,⟨Z1556,Z5594,Z1556,Z1556⟩,⟨(R u62 Z2358 62),Z6940,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨(R Z1813 u107 107),Z5855,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2676 52),Z7197,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4154 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5160 u84 84) u107 107),Z1114,Z1114⟩,⟨Z1939,(R Z6761 u111 111),Z1939,Z1939⟩,⟨(R u121 Z2963 121),Z7463,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4414,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6858,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3390,(R Z7743 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4627,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),Z5648,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2472,Z7016,Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3919,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨(R u52 Z1830 52),(R Z6311 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2744,(R Z7248 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z340 7),(R Z4183 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5188 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z6783 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z3079 52),(R Z7502 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨Z2247,Z6887,Z2247,Z2247⟩,Z3452⟩,⟨⟨Z773,Z4675,Z773,Z773⟩,⟨Z1649,Z5688,Z1649,Z1649⟩,⟨(R u57 Z2525 57),Z7056,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4919 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨Z2613,Z7095,Z2613,Z2613⟩⟩,⟨⟨Z268,(R Z4086 u107 107),Z268,Z268⟩,⟨Z1047,(R Z5108 u84 84),Z1047,Z1047⟩,⟨(R Z1868 u116 116),Z6724,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u56 Z2826 56),(R Z7322 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),Z5264,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2052,Z6811,Z2052,Z2052⟩,⟨Z3318,(R Z7589 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z652,Z4524,Z652,Z652⟩,⟨Z1490,Z5564,Z1490,Z1490⟩,⟨Z2313,Z6919,Z2313,Z2313⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z877,Z4986,Z877,Z877⟩,⟨(R u106 Z1758 106),Z5823,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2661 u116 116),(R Z7155 u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1089,(R Z5133 u84 84),Z1089,Z1089⟩,⟨Z1905,Z6749,Z1905,Z1905⟩,⟨(R u57 Z2938 57),(R Z7413 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4372,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5429,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6835,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3359,Z7672,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z684 94),(R Z4596 u107 107),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1576 u63 63),(R Z5619 u107 107),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2402,Z6959,Z2402,Z2402⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z5027 u107 107),Z940,Z940⟩,⟨(R Z1817 u107 107),Z5963,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 Z2682 52),Z7203,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4160 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨Z1951,Z6767,Z1951,Z1951⟩,⟨(R u57 Z3021 57),Z7470,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4424,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1376,(R Z5475 u107 107),Z1376,Z1376⟩,⟨Z2194,Z6865,Z2194,Z2194⟩,⟨Z3430,(R Z7753 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4642,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5661,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),Z7040,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3966,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u52 Z980 52),(R Z5062 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1836,Z6471,Z1836,Z1836⟩,⟨Z2764,(R Z7253 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4200,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5223,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z6787,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7516,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z620,(R Z4478 u107 107),Z620,Z620⟩,⟨(R (R Z1443 u76 76) u90 90),Z5513,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2251 12),(R Z6891 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3458⟩,⟨⟨Z778,Z4688,Z778,Z778⟩,⟨(R u1 Z1666 1),Z5694,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z7064,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28368 ok28368)
