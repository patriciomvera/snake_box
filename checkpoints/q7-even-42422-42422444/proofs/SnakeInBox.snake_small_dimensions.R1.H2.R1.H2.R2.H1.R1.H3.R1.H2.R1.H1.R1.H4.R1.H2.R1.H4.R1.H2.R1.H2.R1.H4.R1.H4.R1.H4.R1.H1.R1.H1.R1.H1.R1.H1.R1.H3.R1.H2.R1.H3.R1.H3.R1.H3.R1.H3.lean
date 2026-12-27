import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s27127 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035944471588290644) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 136347495612468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5033730061) (lf 1103489671180615706) (lf 5033730061) (lf 5033730061)) (node (lf 3244301) (lf 7674728322658879438870) (lf 3244301) (lf 3244301))) (node (node (lf 1269899) (lf 8264961085922410414108) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 123157785346134) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 114362363281476) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408201) (lf 7969885243834116915238) (lf 3408201) (lf 3408201))) (node (node (lf 10537312403) (lf 116560715481128) (lf 10537312403) (lf 10537312403)) (node (lf 855787295844221082) (lf 1026937269984608340) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401457315920) (lf 828755799051681800) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1008892084880637963)) (node (node (lf 121506572230797) (lf 12483657772) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 82472499068936) (lf 1613893) (lf 1613893)) (node (lf 1958097) (lf 7453376395475658784780) (lf 1958097) (lf 1958097)) (lf 900819990092513334))) (node (node (node (lf 1204363) (lf 136348770959446) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 2080820) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1103500666968145956) (lf 14027448523) (lf 14027448523)) (node (lf 3162395) (lf 7969885237237047148570) (lf 3162395) (lf 3162395))) (node (node (lf 1187979) (lf 954848888681562140) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 2080954) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987498056) (lf 1103503968992739416) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178841) (lf 7305793455477668479024) (lf 3178841) (lf 3178841))) (node (node (lf 12282224791) (lf 1035944469373550632) (lf 12282224791) (lf 12282224791)) (node (lf 1432179870104141854) (lf 1144040763417215060) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15504007331) (lf 7969849198544423469064) (lf 15504007331) (lf 15504007331)) (lf 105562176487464)) (node (node (lf 1826975) (lf 1026915279752052780) (lf 1826975) (lf 1826975)) (node (lf 56630687883331) (lf 81373255860236) (lf 56630687883331) (lf 56630687883331)) (node (lf 1728691) (lf 8781388850795878055956) (lf 1728691) (lf 1728691)) (lf 116560715898964))) (node (node (node (lf 10000343173) (lf 1117015862219309152) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1144030865799151670) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1103512761730449446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3522857) (lf 7674638258362913259556) (lf 3522857) (lf 3522857))) (node (node (lf 5435957261) (lf 9150593952646429409308) (lf 5435957261) (lf 5435957261)) (node (lf 169328347742228) (lf 8412724209487914467392) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066955) (lf 6493920521460625080328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359079) (lf 972886383511928902) (lf 3359079) (lf 3359079))) (node (node (lf 1777801) (lf 15033172008) (lf 1777801) (lf 1777801)) (node (lf 7084410014100092207262) (lf 139653278367830) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 196819964190758) (lf 6124994649384040972300) (lf 196819964190758) (lf 196819964190758)) (lf 94561490010123)) (node (node (lf 12953297041) (lf 17047060524) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852101) (lf 1103512759985618956) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130777) (lf 7453367392674450538516) (lf 16712130777) (lf 16712130777)) (lf 954868683179196480))) (node (node (node (lf 1237127) (lf 85765396955164) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 186922882998292) (lf 13154844740) (lf 186922882998292) (lf 186922882998292)) (node (lf 3359031) (lf 7969930278730879074340) (lf 3359031) (lf 3359031))) (node (node (lf 1812111379) (lf 11543085096) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1144030867007111240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 8191029983444245594120) (lf 53332690001999) (lf 53332690001999)) (node (lf 3219847) (lf 7969885260326791331908) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 1008900880973856812) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526449) (lf 8486529217773582450784) (lf 12953526449) (lf 12953526449)) (node (lf 1876169) (lf 828755799320117260) (lf 1876169) (lf 1876169)) (lf 9060401204)) (node (node (lf 12013854883) (lf 12885426228) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 91269531746326) (lf 14564270277) (lf 14564270277)) (node (lf 140204243271870) (lf 6494001593950499291158) (lf 140204243271870) (lf 140204243271870)) (lf 1008916274136809483)))) (node (node (node (node (lf 548875) (lf 1117009263874179083) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 1785908) (lf 56628540153895) (lf 56628540153895)) (node (lf 182524299477004) (lf 1103500666297057306) (lf 182524299477004) (lf 182524299477004)) (node (lf 3260687) (lf 7674755344256643710998) (lf 3260687) (lf 3260687))) (node (node (lf 3020136461) (lf 1144014371379658780) (lf 3020136461) (lf 3020136461)) (node (lf 11745452199) (lf 17047175254) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1103500669249847366) (lf 1777753) (lf 1777753)) (node (lf 3391821) (lf 8191327237512327004198) (lf 3391821) (lf 3391821))) (node (node (lf 14295474325) (lf 126456320278568) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 1026940576035799124) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212121) (lf 7969786148149640167432) (lf 123710025212121) (lf 123710025212121)) (lf 10469212171)) (node (node (lf 121506572181645) (lf 7822320301741961707564) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 1103478674856214536) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941681) (lf 7969930265536739541004) (lf 1941681) (lf 1941681)) (lf 1008906381149601846))) (node (node (node (lf 1597587) (lf 126458468032614) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 8412580088802280210486) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 1103475378334548006) (lf 13893198023) (lf 13893198023)) (node (lf 3440925) (lf 7305658340891777351716) (lf 3440925) (lf 3440925))) (node (node (lf 1695889) (lf 1144030864054321180) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 9150485886046581620800) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026697) (lf 6124949611188743929864) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375457) (lf 7969930285327948841008) (lf 3375457) (lf 3375457))) (node (node (lf 14563860629) (lf 14630436904) (lf 14563860629) (lf 14563860629)) (node (lf 140200686117051) (lf 125358956118102) (lf 140200686117051) (lf 140200686117051)) (node (lf 23891583012) (lf 7969876220142187741192) (lf 23891583012) (lf 23891583012)) (lf 9060401192)) (node (node (lf 12819095703) (lf 1035947772606201900) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 1103473177566429196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007253) (lf 7453232284685629177876) (lf 2007253) (lf 2007253)) (lf 14631256075))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 12214517814) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027399313) (lf 1103500667370799146) (lf 14027399313) (lf 14027399313)) (node (lf 3391789) (lf 909828290805055524) (lf 3391789) (lf 3391789))) (node (node (lf 9731940489) (lf 1144039660147474460) (lf 9731940489) (lf 9731940489)) (node (lf 170428463505430) (lf 125357211287616) (lf 170428463505430) (lf 170428463505430)) (node (lf 999920078253867162) (lf 7674512142180183867400) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3285391) (lf 972891881070067792) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 15301640232) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 2080854) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7453160222693544607756) (lf 16040911047) (lf 16040911047)) (lf 1026915279751708683)) (node (node (lf 1843345) (lf 1116992771199516724) (lf 1843345) (lf 1843345)) (node (lf 12101460473106039095364) (lf 1103473178103300116) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007277) (lf 7969885233938512265236) (lf 2007277) (lf 2007277)) (lf 119859652853771))) (node (node (node (lf 9740061023700435124228) (lf 10469310492) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 1026926280639807552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 134704134553680) (lf 121510330785989) (lf 121510330785989)) (node (lf 3375425) (lf 7231916401692590342182) (lf 3375425) (lf 3375425))) (node (node (lf 12013707411) (lf 105557411659816) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 14631370824) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862875) (lf 6493992579054663139336) (lf 140202833862875) (lf 140202833862875)) (node (lf 100064618266635) (lf 8191327254005001420868) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 15944730714125) (lf 1116987273641361452) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 1941677) (lf 8191120057635816423436) (lf 1941677) (lf 1941677)) (lf 125353386082356)) (node (node (lf 8338730055520019054755) (lf 139651399090228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270217) (lf 104463671476246) (lf 14564270217) (lf 14564270217)) (node (lf 3162371) (lf 7969741119849947774998) (lf 3162371) (lf 3162371)) (lf 13422911560)))) (node (node (node (node (lf 1106053) (lf 14630838358) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 15033172020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 134702523777060) (lf 6376005711) (lf 6376005711)) (node (lf 3195157) (lf 7453232287984164061210) (lf 3195157) (lf 3195157))) (node (node (lf 6346382602072256233604) (lf 139650460254236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 15033909344) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 1103496271471706186) (lf 53332287348809) (lf 53332287348809)) (node (lf 3342673) (lf 7969786166841337839658) (lf 3342673) (lf 3342673))) (node (node (lf 47832446984211) (lf 12885426216) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559197) (lf 8412724220483030745172) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 891813890416492552) (lf 15101321425) (lf 15101321425)) (lf 139648446816284)) (node (node (lf 4228112411) (lf 954857684774584364) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1103490769484300296) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 7969669061156398088212) (lf 2007267) (lf 2007267)) (lf 12214951990))) (node (node (node (lf 1409359877) (lf 136354072559627) (lf 1409359877) (lf 1409359877)) (node (lf 96218878664867) (lf 109963377180726) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714439) (lf 1103486373450989606) (lf 16040714439) (lf 16040714439)) (node (lf 3195173) (lf 828755800930730020) (lf 3195173) (lf 3195173))) (node (node (lf 1302663) (lf 1116978477548617756) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 1144030866470240320) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 7231754255613330292744) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795))) (node (node (lf 12416376969) (lf 136347495612456) (lf 12416376969) (lf 12416376969)) (node (lf 140200686117023) (lf 17047437398) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789605) (lf 7674755336560062316552) (lf 15369789605) (lf 15369789605)) (lf 123151745089547)) (node (node (lf 12953313437) (lf 8486511174787770613804) (lf 12953313437) (lf 12953313437)) (node (lf 1035941177349128326) (lf 12349177868) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114783975) (lf 7305703368091958116372) (lf 17114783975) (lf 17114783975)) (lf 1523723))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1117012566570106934) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 3178801) (lf 1071957877390688292) (lf 3178801) (lf 3178801))) (node (node (lf 1187977) (lf 819749693805658152) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 136352327729216) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 6051207670890045292552) (lf 15101305051) (lf 15101305051)) (node (lf 3375481) (lf 7305793463174249873470) (lf 3375481) (lf 3375481))) (node (node (lf 120407194837147) (lf 16643981352) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421881) (lf 15302606948) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 6125057699778824273932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266676)) (node (node (lf 2617548835) (lf 12482953268) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 1103489670777962516) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941693) (lf 8191327227616722354196) (lf 1941693) (lf 1941693)) (lf 12885426187))) (node (node (node (lf 9731907717) (lf 7379472334386467536924) (lf 9731907717) (lf 9731907717)) (node (lf 4228259887) (lf 1117002671233892424) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 134705074077790) (lf 121510330671253) (lf 121510330671253)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497))) (node (node (lf 12013756563) (lf 126450682724392) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150593976835685220424) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202699612319) (lf 7969732104954111623176) (lf 140202699612319) (lf 140202699612319)) (node (lf 819740903148535836) (lf 7969930297422576746566) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 156132597465100) (lf 981884785868062764) (lf 156132597465100) (lf 156132597465100)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 1648378493358686254) (lf 7969786150348663422988) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 425995)) (node (node (lf 55528357437477) (lf 14227767348) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439491) (lf 1103496267982045206) (lf 120410416439491) (lf 120410416439491)) (node (lf 3449251) (lf 891813891356016662) (lf 3449251) (lf 3449251)) (lf 116557292945492)))) (node (node (node (node (lf 1597573) (lf 125353386082390) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 139653278367796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 107763145932836) (lf 7449731147) (lf 7449731147)) (node (lf 3227927) (lf 936849887898239002) (lf 3227927) (lf 3227927))) (node (node (lf 774704907278172292) (lf 1144019868937879580) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 139653279072356) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 1103500669920936016) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473749) (lf 891813893100847152) (lf 3473749) (lf 3473749))) (node (node (lf 10256777044238822162438) (lf 1117002666804314152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356211759) (lf 125358553464916) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764496) (lf 999900281473581064) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9060122664)) (node (node (lf 6375858207) (lf 116559775957036) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 118756383326216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023635) (lf 828752501322055700) (lf 2023635) (lf 2023635)) (lf 105565599621184))) (node (node (node (lf 2483200005) (lf 1035951068658057312) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654346) (lf 8265096208204882935862) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53331750412361) (lf 1103496269055787046) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260711) (lf 828759099465662500) (lf 3260711) (lf 3260711))) (node (node (lf 1695903) (lf 14631010332) (lf 1695903) (lf 1695903)) (node (lf 837769598262853778) (lf 139650862334016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350219) (lf 7969624018563054534664) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424613) (lf 972885284000301124) (lf 3424613) (lf 3424613))) (node (node (lf 1515669) (lf 1785896) (lf 1515669) (lf 1515669)) (node (lf 140200551866543) (lf 139653009899606) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 8781623031379431981064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1105960)) (node (node (lf 15101075615) (lf 125355869110316) (lf 15101075615) (lf 15101075615)) (node (lf 40136939708425) (lf 1103496267310956556) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924184) (lf 891813891221798932) (lf 25233924184) (lf 25233924184)) (lf 136351925231736))) (node (node (node (lf 188423) (lf 2080779) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9150593966940080570422) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 118759067680816) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3424565) (lf 7674737337554715590692) (lf 3424565) (lf 3424565))) (node (node (lf 1712273) (lf 119858310512680) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 8412670170690432434248) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 7231799291609604079624) (lf 15101304989) (lf 15101304989)) (node (lf 3473785) (lf 7969885257028256448574) (lf 3473785) (lf 3473785))) (node (node (lf 120409073901723) (lf 864785690750517292) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575601) (lf 139653413552230) (lf 12953575601) (lf 12953575601)) (node (lf 2040039) (lf 7010510422517748121612) (lf 2040039) (lf 2040039)) (lf 105557411659787)) (node (node (lf 11476967587) (lf 1523764) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 1103500665894404116) (lf 13490512009) (lf 13490512009)) (node (lf 140204310388927) (lf 6125057705276382412822) (lf 140204310388927) (lf 140204310388927)) (lf 954873081494143048))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 1035944475010842708) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1103512763341062206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227975) (lf 7305793449980110340134) (lf 3227975) (lf 3227975))) (node (node (lf 29139004465171) (lf 1026920777309929512) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276699) (lf 1144040762611908680) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621381278) (lf 7674593206973476683784) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 900805696709787676) (lf 8191327257303536304202) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 14832345243) (lf 9150404810258172526636) (lf 14832345243) (lf 14832345243)) (node (lf 15235342531) (lf 17047683192) (lf 15235342531) (lf 15235342531)) (node (lf 140203773452463) (lf 936849886958714892) (lf 140203773452463) (lf 140203773452463)) (lf 136348770959412)) (node (node (lf 125905692565667) (lf 123151745466420) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860392116362) (lf 130851950936086) (lf 119860392116362) (lf 119860392116362)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913)) (lf 1008922873824018516))))) (node (node (node (node (node (lf 155653) (lf 14227767307) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 123159932829748) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436383245) (lf 1103490770692259866) (lf 5436383245) (lf 5436383245)) (node (lf 3162383) (lf 7969876227838769135638) (lf 3162383) (lf 3162383))) (node (node (lf 1400971) (lf 8412535038512355262492) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 125356808634454) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1103500669115629636) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457353) (lf 8191246172719034187814) (lf 3457353) (lf 3457353))) (node (node (lf 14295408787) (lf 12482953256) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844155546) (lf 14227783764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556818520) (lf 7305676339897124077576) (lf 193520556818520) (lf 193520556818520)) (lf 1026906486007955484)) (node (node (lf 10537312397) (lf 8412580083304722071596) (lf 10537312397) (lf 10537312397)) (node (lf 6778560579) (lf 1103466580228128776) (lf 6778560579) (lf 6778560579)) (node (lf 1958065) (lf 7969885229540465754124) (lf 1958065) (lf 1958065)) (lf 954863185621057590))) (node (node (node (lf 1335435) (lf 17046757462) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 1026922981836488758) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 118758262374436) (lf 14027448519) (lf 14027448519)) (node (lf 3244315) (lf 7969930273233320935450) (lf 3244315) (lf 3244315))) (node (node (lf 1187975) (lf 8265096193911231774748) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 900825484362317888) (lf 12953460911) (lf 12953460911)) (node (lf 123709622493385) (lf 1103512765085892696) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277145) (lf 7969876242132420296752) (lf 3277145) (lf 3277145))) (node (node (lf 819742003734659206) (lf 14227767336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 136353669906516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1035953273856082082) (lf 7305793433487435923464) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 109960223064104)) (node (node (lf 10671579287) (lf 11543429164) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 1103464381473275916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108019663920054450) (lf 6494001592850987663380) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 116560715481099))) (node (node (node (lf 11074084997) (lf 139653010219104) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 119858981945398) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 1103478677137915946) (lf 14027448521) (lf 14027448521)) (node (lf 3195179) (lf 7969786163542802956324) (lf 3195179) (lf 3195179))) (node (node (lf 3288473609) (lf 1144037461124186140) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 828743704423596040) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408231) (lf 999907981276201030) (lf 3408231) (lf 3408231))) (node (node (lf 1777849) (lf 1117015860944044072) (lf 1777849) (lf 1777849)) (node (lf 9371810785588751483038) (lf 15435874390) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 196819494158374) (lf 6272568601973985820684) (lf 196819494158374) (lf 196819494158374)) (lf 864785690750451723)) (node (node (lf 15100780689) (lf 119858981683252) (lf 15100780689) (lf 15100780689)) (node (lf 44535120437257) (lf 1103464382010146836) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130745) (lf 7674728321559367811092) (lf 16712130745) (lf 16712130745)) (lf 954868679756480523))) (node (node (node (lf 1368199) (lf 864776894657396764) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1144040761403949110) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 186922681532436) (lf 134703463465030) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522871) (lf 8191291207615796346916) (lf 3522871) (lf 3522871))) (node (node (lf 1812127763) (lf 1116987273641295912) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 13422477384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 7305604282303086018568) (lf 53332690001951) (lf 53332690001951)) (node (lf 3416479) (lf 8191246189211708604484) (lf 3416479) (lf 3416479))) (node (node (lf 8043618171440365453450) (lf 1026915279751774252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 869299194305118384) (lf 125359358771296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2040009) (lf 7305676342096147333132) (lf 2040009) (lf 2040009)) (lf 14630838324)) (node (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103478675795738646) (lf 13490495625) (lf 13490495625)) (node (lf 140204243140798) (lf 828753600967917590) (lf 140204243140798) (lf 140204243140798)) (lf 1026930675263766600)))) (node (node (node (node (lf 286739) (lf 1117009265149542484) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 136354072559668) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 1103473179177041956) (lf 1695823) (lf 1695823)) (node (lf 3293455) (lf 7969930271034297679894) (lf 3293455) (lf 3293455))) (node (node (lf 80999653353768227677749252) (lf 102265051070492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 123159933567072) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 118760544075846) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440973) (lf 8781623047872106397734) (lf 3440973) (lf 3440973))) (node (node (lf 14295408773) (lf 1523752) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 14631469140) (lf 12685107373) (lf 12685107373)) (node (lf 15101321437) (lf 8191147077034557440008) (lf 15101321437) (lf 15101321437)) (lf 1116978478555529244)) (node (node (lf 8117414155484147122316) (lf 900814489246040108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778691653) (lf 134702523547656) (lf 6778691653) (lf 6778691653)) (node (lf 1712305) (lf 8191327223218675843084) (lf 1712305) (lf 1712305)) (lf 1026920779659116598))) (node (node (node (lf 1597603) (lf 1785867) (lf 1597603) (lf 1597603)) (node (lf 1333088032240467976) (lf 105565330604086) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 1103478676869480486) (lf 14966972619) (lf 14966972619)) (node (lf 3473693) (lf 7674593222366639472676) (lf 3473693) (lf 3473693))) (node (node (lf 1302667) (lf 1008892084881113116) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1144024269400375360) (lf 12953460881) (lf 12953460881)) (node (lf 14564368585) (lf 6272523563778688778248) (lf 14564368585) (lf 14564368585)) (node (lf 3408225) (lf 8191291214212866113584) (lf 3408225) (lf 3408225))) (node (node (lf 1237129) (lf 123151745466408) (lf 1237129) (lf 1237129)) (node (lf 106115691372703) (lf 126458467762262) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848296484) (lf 7674737322161552801800) (lf 195719848296484) (lf 195719848296484)) (lf 14630838312)) (node (node (lf 14966579351) (lf 14631141420) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 1103475376589717516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114800375) (lf 7674593213570546450452) (lf 17114800375) (lf 17114800375)) (lf 125356808921188))) (node (node (node (lf 13221601413) (lf 1117018060974129252) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 1116992771199778870) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206673) (lf 1103512761998884906) (lf 15101206673) (lf 15101206673)) (node (lf 3440941) (lf 936849888569327652) (lf 3440941) (lf 3440941))) (node (node (lf 1187981) (lf 1144040759659118620) (lf 1187981) (lf 1187981)) (node (lf 170427993604118) (lf 1144039662563393600) (lf 170427993604118) (lf 170427993604118)) (node (lf 999920078253801626) (lf 7969660047360073564168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309935) (lf 999913478834339920) (lf 3309935) (lf 3309935))) (node (node (lf 10404098780955983101962) (lf 1117018059967332392) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926223028272) (lf 15034171488) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 7674521151578461880332) (lf 16040911015) (lf 16040911015)) (lf 11543085067)) (node (node (lf 1843393) (lf 139650190983220) (lf 1843393) (lf 1843393)) (node (lf 12101460469257547055112) (lf 1103475377126588436) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007261) (lf 8191246162823429537812) (lf 2007261) (lf 2007261)) (lf 1008911878707740736))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548240924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 954873084648259656) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 13960151120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408193) (lf 7305703377987562766374) (lf 3408193) (lf 3408193))) (node (node (lf 14161191059) (lf 5771788328) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1117012567778066504) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862863) (lf 828752500516749320) (lf 140202833862863) (lf 140202833862863)) (node (lf 9060401163) (lf 8781623064364780814404) (lf 9060401163) (lf 9060401163))) (node (node (lf 156132597514260) (lf 139649519878188) (lf 156132597514260) (lf 156132597514260)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 828759097855049740) (lf 15906676909) (lf 15906676909)) (lf 125351036878859)) (node (node (lf 1351717) (lf 116554004594740) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 1103489670912180246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3195139) (lf 8191102048734865047574) (lf 3195139) (lf 3195139)) (lf 1117002667811340360)))) (node (node (node (node (lf 1138821) (lf 123154362794070) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1117015860944044084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747535) (lf 12349374500) (lf 7449747535) (lf 7449747535)) (node (lf 3227925) (lf 828755800259641370) (lf 3227925) (lf 3227925))) (node (node (lf 702640716170477700) (lf 8412580074508629049372) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 1117015865373425760) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 1103500669518282826) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375445) (lf 882806693443436586) (lf 3375445) (lf 3375445))) (node (node (lf 47832447049751) (lf 1116998268757737512) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 15101305049) (lf 909828288926007304) (lf 15101305049) (lf 15101305049)) (lf 139648445939723)) (node (node (lf 6375596059) (lf 981901278542725164) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404162) (lf 1103492968507588616) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007251) (lf 6125057704176870785044) (lf 2007251) (lf 2007251)) (lf 1116992772206690358))) (node (node (node (lf 2483101701) (lf 17047437447) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 9150485880549023481910) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 1103489671985922086) (lf 16040845519) (lf 16040845519)) (node (lf 3309861) (lf 7010528450110397169700) (lf 3309861) (lf 3309861))) (node (node (lf 1433735) (lf 139648446414876) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1008911876090413120) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 7305541231908302716936) (lf 16711885001) (lf 16711885001)) (node (lf 3539297) (lf 891820490707484740) (lf 3539297) (lf 3539297))) (node (node (lf 14563860617) (lf 17046356008) (lf 14563860617) (lf 14563860617)) (node (lf 105015911309487) (lf 1026943867054456918) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676933) (lf 7969930263337716285448) (lf 15906676933) (lf 15906676933)) (lf 125353386082344)) (node (node (lf 15100797085) (lf 123156845821996) (lf 15100797085) (lf 15100797085)) (node (lf 1646665) (lf 1103489670241091596) (lf 1646665) (lf 1646665)) (node (lf 17114783927) (lf 7674638249566820237332) (lf 17114783927) (lf 17114783927)) (lf 1523851))) (node (node (node (lf 7231862348606289805445) (lf 139653412872294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 139652607950902) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 1103492971191943216) (lf 14295916691) (lf 14295916691)) (node (lf 3244337) (lf 7305793448880598712356) (lf 3244337) (lf 3244337))) (node (node (lf 11879456905) (lf 864785690750451752) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 17047224384) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 6124994647185017716744) (lf 14832853205) (lf 14832853205)) (node (lf 3408249) (lf 7674728344649111994430) (lf 3408249) (lf 3408249))) (node (node (lf 120407060603027) (lf 2080808) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 1117018066544164964) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892581) (lf 828752500785184780) (lf 1892581) (lf 1892581)) (lf 12483354676)) (node (node (lf 2885984291) (lf 14631256116) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 1103490770289606676) (lf 14027399367) (lf 14027399367)) (node (lf 1810621) (lf 828747003898052630) (lf 1810621) (lf 1810621)) (lf 1116998269764829248))) (node (node (node (lf 900799099506311300) (lf 8264916049926136627228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 139651400024136) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 134706147819630) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522881) (lf 936849888703545382) (lf 3522881) (lf 3522881))) (node (node (lf 14161240211) (lf 426024) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 1144037464076976200) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621479630) (lf 8191093033839028895752) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 102265050595339) (lf 8191291226307494019142) (lf 102265050595339) (lf 102265050595339))) (node (node (lf 10537361557) (lf 8264961094718503436332) (lf 10537361557) (lf 10537361557)) (node (lf 15235326147) (lf 17047519332) (lf 15235326147) (lf 15235326147)) (node (lf 17114718439) (lf 882806691430170636) (lf 17114718439) (lf 17114718439)) (lf 1138740)) (node (node (lf 55528894308389) (lf 1117009263874179124) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982089117834) (lf 1103500666028621846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567)) (lf 116557561380948)))) (node (node (node (node (lf 1204359) (lf 126452897726550) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 15435874356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (node (lf 3277079) (lf 972878684917268506) (lf 3277079) (lf 3277079))) (node (node (lf 253969) (lf 109961632350236) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 15436562534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 118761215164496) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490133) (lf 936849889374634032) (lf 3490133) (lf 3490133))) (node (node (lf 10256777044239291965446) (lf 116554004594728) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356211743) (lf 9150611997831264501844) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (lf 3489988619)) (node (node (lf 1302683) (lf 9150539918246993887276) (lf 1302683) (lf 1302683)) (node (lf 1026937276495052932) (lf 1103503963624030216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023603) (lf 7305649324896429572116) (lf 2023603) (lf 2023603)) (lf 105565599039499))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 8412670160794827784246) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223433) (lf 1103500667102363686) (lf 6510223433) (lf 6510223433)) (node (lf 3309863) (lf 7010555471708161441828) (lf 3309863) (lf 3309863))) (node (node (lf 1695919) (lf 1117012564825276444) (lf 1695919) (lf 1695919)) (node (lf 20669964324) (lf 1035947773948379200) (lf 20669964324) (lf 20669964324)) (node (lf 122610379350171) (lf 5534689829625983565832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457381) (lf 999906881764573252) (lf 3457381) (lf 3457381))) (node (node (lf 1777813) (lf 136354072559656) (lf 1777813) (lf 1777813)) (node (lf 140200551866527) (lf 1035953265466703958) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 136348502523944)) (node (node (lf 1286289) (lf 9150611975841031946284) (lf 1286289) (lf 1286289)) (node (lf 48933703852103) (lf 1103500665357533196) (lf 48933703852103) (lf 48933703852103)) (node (lf 3080313) (lf 936849887495585812) (lf 3080313) (lf 3080313)) (lf 17047175303))) (node (node (node (lf 319495) (lf 2080907) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 125356540198966) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1103503966308384816) (lf 1744981) (lf 1744981)) (node (lf 3473717) (lf 7969885242734605287460) (lf 3473717) (lf 3473717))) (node (node (lf 14027202705) (lf 1008900880973791272) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 8486457146985404858440) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (node (lf 3506553) (lf 7969930293024530235454) (lf 3506553) (lf 3506553))) (node (node (lf 120409073868947) (lf 954857684640104492) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 16644784248) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892553) (lf 7305658327697637818380) (lf 1892553) (lf 1892553)) (lf 109960223064116)) (node (node (lf 12013838499) (lf 17047175220) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013061) (lf 1103466581167652886) (lf 119311039013061) (lf 119311039013061)) (node (lf 140204310257855) (lf 6493992586751244533782) (lf 140204310257855) (lf 140204310257855)) (lf 109960223178824))) (node (node (node (lf 352267) (lf 1026906483658752028) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 14228602964) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 1103490773510832196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260743) (lf 7674728331454972461094) (lf 3260743) (lf 3260743))) (node (node (lf 46732801187861) (lf 12214255656) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915530023070) (lf 7969741112153366380552) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 954848891969896476) (lf 8191327260602071187536) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 86322065875085) (lf 1144014372453400620) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 1144045712428351662) (lf 972878683977744396) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 17046757428)) (node (node (lf 125905692565637) (lf 125351037157428) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 1103472078994309146) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260681) (lf 8191210135125922136086) (lf 3260681) (lf 3260681)) (lf 1008922874092453972))))) (node (node (node (node (node (lf 286725) (lf 14228217940) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 125358956118068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524299526212) (lf 1103492969715548186) (lf 182524299526212) (lf 182524299526212)) (node (lf 3211535) (lf 7969885235038023893014) (lf 3211535) (lf 3211535))) (node (node (lf 1663115) (lf 100066027552796) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1523798) (lf 12819243183) (lf 12819243183)) (node (lf 1540282755513507910) (lf 1103512763743715396) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3490121) (lf 7969930279830390702118) (lf 3490121) (lf 3490121))) (node (node (lf 117108525670547) (lf 123157785346088) (lf 117108525670547) (lf 117108525670547)) (node (lf 846779546229620890) (lf 1117009263874195540) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315920) (lf 828759097586614280) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1026906483658555403)) (node (node (lf 12684861581) (lf 105564659515436) (lf 12684861581) (lf 12684861581)) (node (lf 5704851525) (lf 1103472077786349576) (lf 5704851525) (lf 5704851525)) (node (lf 16040730801) (lf 7969903243938975268876) (lf 16040730801) (lf 16040730801)) (lf 100064618528822))) (node (node (node (lf 1597579) (lf 17046355979) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 12483739702) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1103503965503078436) (lf 14966989007) (lf 14966989007)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1103512765488545886) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7969885249331675054128) (lf 3318163) (lf 3318163))) (node (node (lf 1237141) (lf 1117009263874179112) (lf 1237141) (lf 1237141)) (node (lf 106115691405487) (lf 17047388244) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 7453367386077380771848) (lf 1876069) (lf 1876069)) (lf 116557292929064)) (node (node (lf 12819095707) (lf 1116987273641639980) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1103466580496564236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040053) (lf 7231871355800711905300) (lf 2040053) (lf 2040053)) (lf 12482953227))) (node (node (node (lf 13221568645) (lf 1035953267681312868) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1008906378532274230) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 134702523826218) (lf 15101206735) (lf 15101206735)) (node (lf 3260715) (lf 882806693040783396) (lf 3260715) (lf 3260715))) (node (node (lf 5435957257) (lf 8486529180390187106332) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 9150593972437638709312) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7231790284410349322248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457383) (lf 1071965575314260038) (lf 3457383) (lf 3457383))) (node (node (lf 14564139145) (lf 139653009899560) (lf 14564139145) (lf 14564139145)) (node (lf 9371810785588483047582) (lf 139653412601942) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1612349146650951718) (lf 828744804203675660) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 900814492534374444)) (node (node (lf 15101075613) (lf 1026920777309929524) (lf 15101075613) (lf 15101075613)) (node (lf 48933166948361) (lf 1103466581033435156) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711884985) (lf 8191237155624174780436) (lf 16711884985) (lf 16711884985)) (lf 105562176667712))) (node (node (node (lf 1630343) (lf 1008892084880736284) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 136351656640566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522401300) (lf 13289062470) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244351) (lf 8191327236412815376420) (lf 3244351) (lf 3244351))) (node (node (lf 10134659219) (lf 139649519812648) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1117002666804428872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393488019486) (lf 7969687068957837836296) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3383707) (lf 7969903274725300846660) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1035922479140732972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 136354878750920) (lf 7453250294686092181516) (lf 136354878750920) (lf 136354878750920)) (lf 14630158347)) (node (node (lf 12013887651) (lf 13422362676) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 134702523662358) (lf 14564335817) (lf 14564335817)) (node (lf 140203706269886) (lf 7305658333195195957270) (lf 140203706269886) (lf 140203706269886)) (lf 1035937874518523976)))) (node (node (node (node (lf 548883) (lf 139652204912724) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 17047437364) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 1103475378200330276) (lf 5436465227) (lf 5436465227)) (node (lf 3326223) (lf 8191327228716233981974) (lf 3326223) (lf 3326223))) (node (node (lf 95118293082253) (lf 1026922980091658268) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 1786042) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1103503967784779846) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490125) (lf 828759099868315690) (lf 3490125) (lf 3490125))) (node (node (lf 117108525670533) (lf 1008911876090232872) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 1117012568583372884) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179345) (lf 855785093397463048) (lf 123710025179345) (lf 123710025179345)) (lf 1116978477548142603)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 12349145096) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857723101360) (lf 6051207677487115059220) (lf 130857723101360) (lf 130857723101360)) (lf 1035927978913873974))) (node (node (node (lf 7158066364012550996100) (lf 1785995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 1144019870682710070) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714443) (lf 134702523793446) (lf 16040714443) (lf 16040714443)) (node (lf 3490077) (lf 7969741127546529169444) (lf 3490077) (lf 3490077))) (node (node (lf 1433739) (lf 1026906483659030556) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 116561118134336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 6493884492663606050824) (lf 16711885013) (lf 16711885013)) (node (lf 3440993) (lf 8191327243009885143088) (lf 3440993) (lf 3440993))) (node (node (lf 1515671) (lf 125351037157416) (lf 1515671) (lf 1515671)) (node (lf 140200686117047) (lf 1785942) (lf 140200686117047) (lf 140200686117047)) (node (lf 195719848296484) (lf 7969885227341442498568) (lf 195719848296484) (lf 195719848296484)) (lf 14630871080)) (node (node (lf 14966841503) (lf 1117012565899018284) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 1103478675124649996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712130791) (lf 7969741118750436147220) (lf 16712130791) (lf 16712130791)) (lf 125356808634379))) (node (node (node (lf 11074183301) (lf 139653278654564) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 139650191245366) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 134702523875376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3457325) (lf 972878685588357156) (lf 3457325) (lf 3457325))) (node (node (lf 11879456909) (lf 136349911810076) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 126456722931776) (lf 105015777091763) (lf 105015777091763)) (node (lf 990912328639266970) (lf 8191020976244990836744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3482023) (lf 999917876880851032) (lf 3482023) (lf 3482023))) (node (node (lf 1270031589404983306) (lf 139653278367784) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 21475369022) (lf 1117015867520909408) (lf 21475369022) (lf 21475369022)) (node (lf 15503777959) (lf 6272586616372495335436) (lf 15503777959) (lf 15503777959)) (lf 1116987274648551468)) (node (node (lf 15101075601) (lf 105565599039540) (lf 15101075601) (lf 15101075601)) (node (lf 114912455614661) (lf 134702523645972) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007229) (lf 7674755343157132083220) (lf 2007229) (lf 2007229)) (lf 1026926277217255488))) (node (node (node (lf 79791760605864921497911300) (lf 139648446038044) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1008916280176803912) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 134704671424600) (lf 121510599237829) (lf 121510599237829)) (node (lf 3440961) (lf 7969786164642314584102) (lf 3440961) (lf 3440961))) (node (node (lf 10403111059) (lf 14630158376) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 8486511190180933402696) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862815) (lf 7305649318299359805448) (lf 140202833862815) (lf 140202833862815)) (node (lf 85770966990876) (lf 7674755370644922777670) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 156132597514252) (lf 7822239236948668891180) (lf 156132597514252) (lf 156132597514252)) (node (lf 13356277955) (lf 17047486560) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 7305703363693911605260) (lf 1957999) (lf 1957999)) (lf 126452897726516)) (node (node (lf 55528894275619) (lf 1008922871206674484) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 1103490770423824406) (lf 1663051) (lf 1663051)) (node (lf 3285391) (lf 7969786155846221561878) (lf 3285391) (lf 3285391)) (lf 1117002668079775816)))) (node (node (node (node (lf 1204357) (lf 123151745466379) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 15301640244) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 1103486373316771876) (lf 5302214727) (lf 5302214727)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))) (node (node (lf 774698310208405636) (lf 105563585773596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1035953271103864932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882121) (lf 1103503968053215306) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391829) (lf 972878685991010346) (lf 3391829) (lf 3391829))) (node (node (lf 10256632915856606773254) (lf 954873077803057192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864795044787617948) (lf 9150593983432754987092) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305041) (lf 936849886690279432) (lf 15101305041) (lf 15101305041)) (lf 94560953106443)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 1103496267042521096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2007219) (lf 6272631656766815633428) (lf 2007219) (lf 2007219)) (lf 1116992772475125814))) (node (node (node (lf 4630585349) (lf 17047437323) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 1144024268729286710) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 1103490771497566246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162407) (lf 7305676355290286866468) (lf 3162407) (lf 3162407))) (node (node (lf 1695879) (lf 1008926173768187932) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 12885606464) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454554312) (lf 7453115184498247565320) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375461) (lf 909834889216999492) (lf 3375461) (lf 3375461))) (node (node (lf 14564139159) (lf 123159932829736) (lf 14564139159) (lf 14564139159)) (node (lf 105015911309471) (lf 15033172054) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676901) (lf 8191291192222633558024) (lf 15906676901) (lf 15906676901)) (lf 125351036780555)) (node (node (lf 1581215) (lf 9150593961442522431532) (lf 1581215) (lf 1581215)) (node (lf 44535120453701) (lf 1103490769752735756) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144050661371723958) (lf 7969786154746709934100) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 136351925198968))) (node (node (node (lf 1105927) (lf 16643981323) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 8412724203990356328502) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (node (lf 3309873) (lf 7674728330355460833316) (lf 3309873) (lf 3309873))) (node (node (lf 14026940553) (lf 954857684640038952) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 954873077937373256) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853149) (lf 6493929528659879837704) (lf 14832853149) (lf 14832853149)) (node (lf 3424633) (lf 7969876249829001691198) (lf 3424633) (lf 3424633))) (node (node (lf 120409073885339) (lf 139654620708904) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575613) (lf 139653279334500) (lf 12953575613) (lf 12953575613)) (node (lf 16711999717) (lf 7969732107153134878732) (lf 16711999717) (lf 16711999717)) (lf 12482674699)) (node (node (lf 2886000675) (lf 123157785346100) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 1103492969312894996) (lf 114912455614601) (lf 114912455614601)) (node (lf 134156258083004) (lf 7010456384819777716246) (lf 134156258083004) (lf 134156258083004)) (lf 139650862735424))) (node (node (node (lf 1138699) (lf 8412490002516081475612) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 116560715497556) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 1103492972131467326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 136347495333928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 125357748158536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 864776899422322716) (lf 8191327255104513048646) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 10537361549) (lf 8412535047308448284716) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 17114718415) (lf 891813890684928012) (lf 17114718415) (lf 17114718415)) (lf 136348502523956)) (node (node (lf 55528894341157) (lf 139652204494900) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 1103503964563554326) (lf 113263322349706) (lf 113263322349706)) (node (lf 3178761) (lf 972878684648833046) (lf 3178761) (lf 3178761)) (lf 119860995612756)))) (node (node (node (node (lf 1335431) (lf 136348502523990) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 139653412601908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1103492970386636836) (lf 7449731143) (lf 7449731143)) (node (lf 3293463) (lf 8191210137324945391642) (lf 3293463) (lf 3293463))) (node (node (lf 385055) (lf 9150485866255372320796) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 139653413290086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 1103503968455868496) (lf 66526963769417) (lf 66526963769417)) (node (lf 3539285) (lf 972878686393663536) (lf 3539285) (lf 3539285))) (node (node (lf 10671546515) (lf 1008922871206674472) (lf 10671546515) (lf 10671546515)) (node (lf 11732417495893667069982) (lf 1144039663905570900) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 7231979435594699227144) (lf 15369789635) (lf 15369789635)) (lf 100064618266664)) (node (node (lf 1302679) (lf 1144030865128063020) (lf 1302679) (lf 1302679)) (node (lf 1026937276696404100) (lf 1103512759717183496) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795)) (lf 109963646132296))) (node (node (node (lf 4630814725) (lf 1117015861950873696) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 116560447045686) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436416017) (lf 118758396592166) (lf 5436416017) (lf 5436416017)) (node (lf 3408169) (lf 7231916400593078714404) (lf 3408169) (lf 3408169))) (node (node (lf 7600842271574581133446) (lf 8486511165991677591580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669964308) (lf 14631305280) (lf 20669964308) (lf 20669964308)) (node (lf 121510733439179) (lf 6051198663690790535176) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506533) (lf 1071964475802632260) (lf 3506533) (lf 3506533))) (node (node (lf 14564139157) (lf 17047437352) (lf 14564139157) (lf 14564139157)) (node (lf 140200551833775) (lf 15301640278) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231)) (lf 136348770959400)) (node (node (lf 1581213) (lf 1144039661221216300) (lf 1581213) (lf 1581213)) (node (lf 44535120453641) (lf 118756651761676) (lf 44535120453641) (lf 44535120453641)) (node (lf 25233924184) (lf 972878684514615316) (lf 25233924184) (lf 25233924184)) (lf 17047175179))) (node (node (node (lf 581639) (lf 139654620831864) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 9150611981338590085174) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 134702926594110) (lf 48933972254741) (lf 48933972254741)) (node (lf 3506485) (lf 8191246171619522560036) (lf 3506485) (lf 3506485))) (node (node (lf 1204243) (lf 1026915279751708712) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 116561655005256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 7674521149379438624776) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3539321) (lf 8191327250706466537534) (lf 3539321) (lf 3539321))) (node (node (lf 6862900449933387776138) (lf 94563771777068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559225) (lf 2080986) (lf 12953559225) (lf 12953559225)) (node (lf 16711999689) (lf 7453232280287582666764) (lf 16711999689) (lf 16711999689)) (lf 109960491499572)) (node (node (lf 15235063971) (lf 119859652853812) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 1103472078725873686) (lf 14027399365) (lf 14027399365)) (node (lf 140203773386943) (lf 7453223278585886048278) (lf 140203773386943) (lf 140203773386943)) (lf 119860190306376))) (node (node (node (lf 614411) (lf 10469408796) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1117009268303659092) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1103492972534120516) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293511) (lf 7969876236634862157862) (lf 3293511) (lf 3293511))) (node (node (lf 10182836931262867980292) (lf 1116992771199516712) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 17047289928) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 8191102041038283653128) (lf 1843297) (lf 1843297)) (node (lf 85770967367708) (lf 8781623070961850581072) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 103914386186389) (lf 954865387127341100) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 1958125) (lf 7305793435686459179020) (lf 1958125) (lf 1958125)) (lf 17046077451)) (node (node (lf 94569074278532) (lf 126450683002932) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436432453) (lf 1103475377529241626) (lf 5436432453) (lf 5436432453)) (node (lf 3293449) (lf 7305793441184017317910) (lf 3293449) (lf 3293449)) (lf 1026937272333533268))))) (node (node (node (node (node (lf 155659) (lf 1117009264881107028) (lf 155659) (lf 155659)) (node (lf 125355869642884) (lf 126458467762228) (lf 125355869642884) (lf 125355869642884)) (node (lf 182523896823820) (lf 1103496268250480666) (lf 182523896823820) (lf 182523896823820)) (node (lf 3244303) (lf 8191246163922941165590) (lf 3244303) (lf 3244303))) (node (node (lf 1155085) (lf 9150404801462079504412) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 136351925076054) (lf 16040468655) (lf 16040468655)) (node (lf 1540279456911376406) (lf 1103496271203270726) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3293515) (lf 8191291208715307974694) (lf 3293515) (lf 3293515))) (node (node (lf 10537312389) (lf 125356808634408) (lf 10537312389) (lf 10537312389)) (node (lf 855786745484361882) (lf 139652204511316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556769360) (lf 7305703361494888349704) (lf 193520556769360) (lf 193520556769360)) (lf 1035913685262712860)) (node (node (lf 14832345229) (lf 1144019870011621420) (lf 14832345229) (lf 14832345229)) (node (lf 6778593349) (lf 1103473177297993736) (lf 6778593349) (lf 6778593349)) (node (lf 1941713) (lf 8781559983183671934988) (lf 1941713) (lf 1941713)) (lf 119858982346806))) (node (node (node (lf 1335443) (lf 125358956118027) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1116994974384062518) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 1103512761596231716) (lf 16040730831) (lf 16040730831)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773))) (node (node (lf 1433745) (lf 9150539909450900865052) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 109964048269376) (lf 12953460909) (lf 12953460909)) (node (lf 15101272277) (lf 6051162634893771505672) (lf 15101272277) (lf 15101272277)) (node (lf 3342687) (lf 8191246178216592326704) (lf 3342687) (lf 3342687))) (node (node (lf 12416376981) (lf 139652204494888) (lf 12416376981) (lf 12416376981)) (node (lf 106115691405471) (lf 123159932829782) (lf 106115691405471) (lf 106115691405471)) (node (lf 23891583044) (lf 7674728314962298044424) (lf 23891583044) (lf 23891583044)) (lf 116553870016523)) (node (node (lf 14966579355) (lf 1008926174841929772) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1103472078054785036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 7305658332095684329492) (lf 2007269) (lf 2007269)) (lf 14631256199))) (node (node (node (lf 10000375941) (lf 15301640203) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1026920777310191670) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1103489672254357546) (lf 15101206729) (lf 15101206729)) (node (lf 3309867) (lf 891813892295540772) (lf 3309867) (lf 3309867))) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (node (lf 170428463505446) (lf 8486529200181396406336) (lf 170428463505446) (lf 170428463505446)) (node (lf 999920078253867210) (lf 7305577260705321746440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162479) (lf 936859785516154954) (lf 3162479) (lf 3162479))) (node (node (lf 972878684649324680) (lf 1035953265466703912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9371806279240076607646) (lf 16643981398) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007335) (lf 7231799293808627335180) (lf 15504007335) (lf 15504007335)) (lf 1008900880973791243)) (node (node (lf 1581201) (lf 12214255668) (lf 1581201) (lf 1581201)) (node (lf 48933703852041) (lf 1103472078591655956) (lf 48933703852041) (lf 48933703852041)) (node (lf 1121531563521802424) (lf 7674737328758622568468) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 119859653435456))) (node (node (node (lf 1122313) (lf 1026906483658653724) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 17047142454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 134703731900490) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 100059182432296) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 139651399204936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 6272631650169745866760) (lf 123710025195727) (lf 123710025195727)) (node (lf 9060024331) (lf 7969930296323065118788) (lf 9060024331) (lf 9060024331))) (node (node (lf 1286173) (lf 11543150636) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1144039664710877280) (lf 4765294659) (lf 4765294659)) (node (lf 1941733) (lf 7969759128750899150860) (lf 1941733) (lf 1941733)) (lf 123154362794036)) (node (node (lf 15235113123) (lf 1117002666804314164) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 12349259798) (lf 14027399305) (lf 14027399305)) (node (lf 1148553160883421374) (lf 7674593214670058078230) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 13422878792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139652204494859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1026943867054456884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1103478676735262756) (lf 5436465223) (lf 5436465223)) (node (lf 3178773) (lf 7231871359099246788634) (lf 3178773) (lf 3178773))) (node (node (lf 95118293049477) (lf 12483526684) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1026943872825852000) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 1103512763877933126) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244369) (lf 7305703380186586021930) (lf 3244369) (lf 3244369))) (node (node (lf 954848892909928580) (lf 1026926274868150312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 139652608196692) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 882806691161735176) (lf 15101321433) (lf 15101321433)) (lf 1116978478823964700)) (node (node (lf 2080595991) (lf 9150485875051465343020) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1103489669972656136) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023669) (lf 7305586274501646270484) (lf 2023669) (lf 2023669)) (lf 12214919222))) (node (node (node (lf 872488965) (lf 136354072682616) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 8265042165009354391606) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 12349390886) (lf 14966972615) (lf 14966972615)) (node (lf 3522845) (lf 6494019616045590200356) (lf 3522845) (lf 3522845))) (node (node (lf 1695883) (lf 10469687324) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 9150539929242110165056) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 828739306377019400) (lf 15101272265) (lf 15101272265)) (node (lf 3490145) (lf 891817192172601406) (lf 3490145) (lf 3490145))) (node (node (lf 1777815) (lf 704552) (lf 1777815) (lf 1777815)) (node (lf 140200686117039) (lf 136354072559702) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789637) (lf 8191246156226359771144) (lf 15369789637) (lf 15369789637)) (lf 123154362794024)) (node (node (lf 1302685) (lf 8412724198492798189612) (lf 1302685) (lf 1302685)) (node (lf 1035941177416278150) (lf 134702523580428) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712130743) (lf 6494019607249497178132) (lf 16712130743) (lf 16712130743)) (lf 126456320548966))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 14631223350) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1103489672657010736) (lf 14698586323) (lf 14698586323)) (node (lf 3506477) (lf 999900283352629284) (lf 3506477) (lf 3506477))) (node (node (lf 14026940557) (lf 17046929436) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 1144040762075037760) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 8781316786604770230280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 1071978769453793374) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 15435874344) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369008) (lf 139653010899040) (lf 21475369008) (lf 21475369008)) (node (lf 131407143297191) (lf 7453178237092054122508) (lf 131407143297191) (lf 131407143297191)) (lf 1116987274916986924)) (node (node (lf 1008911880251736208) (lf 116560715481140) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13490512069) (lf 1103486372243030036) (lf 13490512069) (lf 13490512069)) (node (lf 1941725) (lf 7969930269934786052116) (lf 1941725) (lf 1941725)) (lf 1026926274868150283))) (node (node (node (lf 9740205152082650513412) (lf 774704901304713244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719399) (lf 13423296584) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 14497022040) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473729) (lf 882806693175001126) (lf 3473729) (lf 3473729))) (node (node (lf 12013723795) (lf 123151745187880) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 123158724870216) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612367) (lf 7674584199774221926408) (lf 140202699612367) (lf 140202699612367)) (node (lf 85770967089180) (lf 8191264204709729747014) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 1279038238836817932) (lf 819749695953223724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1144040764490956900) (lf 13624713411) (lf 13624713411)) (node (lf 201218077605934) (lf 7674638245168773726220) (lf 201218077605934) (lf 201218077605934)) (lf 1105972)) (node (node (lf 29140078370853) (lf 1026937269984591924) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486230763019452426) (lf 1103492969447112726) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163)) (lf 139651399606344)))) (node (node (node (node (lf 1335429) (lf 123154631229526) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 1117018059967332404) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1103489671851704356) (lf 6375989323) (lf 6375989323)) (node (lf 3211543) (lf 891813891624452122) (lf 3211543) (lf 3211543))) (node (node (lf 774704907479523466) (lf 9150449837458353291292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 15302344804) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1103512764146368586) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424597) (lf 882806693846089776) (lf 3424597) (lf 3424597))) (node (node (lf 10256777031044682629126) (lf 1026930672914726952) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 8486529211176512684116) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 972878683709308936) (lf 15101272273) (lf 15101272273)) (lf 94567328481320)) (node (node (lf 6375596055) (lf 8486457131592242069548) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 1103500665089097736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651)) (lf 139650191646774))) (node (node (node (lf 1409392645) (lf 1026943869403299936) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 954863182332723254) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 1103492970520854566) (lf 1712209) (lf 1712209)) (node (lf 3227943) (lf 7969759141945038684196) (lf 3227943) (lf 3227943))) (node (node (lf 1433759) (lf 1026940572277702684) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 1116998268757917760) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350227) (lf 7674476113383164837896) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391845) (lf 936856486981271620) (lf 3391845) (lf 3391845))) (node (node (lf 1220745) (lf 126458467762216) (lf 1220745) (lf 1220745)) (node (lf 140200551866551) (lf 1117015860944044118) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369543845) (lf 8191327221019652587528) (lf 15369543845) (lf 15369543845)) (lf 126452897726504)) (node (node (lf 1843359) (lf 8486529189186280128556) (lf 1843359) (lf 1843359)) (node (lf 48933166964805) (lf 1103492968776024076) (lf 48933166964805) (lf 48933166964805)) (node (lf 2039929) (lf 882806691967041556) (lf 2039929) (lf 2039929)) (lf 136351925075979))) (node (node (node (lf 73735) (lf 16644137080) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1103500667773452336) (lf 14698569875) (lf 14698569875)) (node (lf 3391797) (lf 7969876235535350530084) (lf 3391797) (lf 3391797))) (node (node (lf 1450129) (lf 94563771711528) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 8265096218100487585864) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 828744803935240200) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 7674737351848366751806) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 819749693805723692) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575609) (lf 1117019166055792742) (lf 12953575609) (lf 12953575609)) (node (lf 15504023753) (lf 6494001588452941152268) (lf 15504023753) (lf 15504023753)) (lf 105562176487476)) (node (node (lf 11208532131) (lf 125356808634420) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1103496267847827476) (lf 14564270279) (lf 14564270279)) (node (lf 140204310388959) (lf 8191048005539336503318) (lf 140204310388959) (lf 140204310388959)) (lf 954873081225707592))) (node (node (node (lf 106507) (lf 94568469331996) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1026937275756085332) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 1103500668712976446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))) (node (node (lf 1220629) (lf 17046077480) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 9150611991234194735176) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621479582) (lf 7305658325498614562824) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 900805696441352220) (lf 8191291228506517274698) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 12684861595) (lf 100067101294636) (lf 12684861595) (lf 12684861595)) (node (lf 14161600707) (lf 17047535718) (lf 14161600707) (lf 14161600707)) (node (lf 17114718383) (lf 909828289194442764) (lf 17114718383) (lf 17114718383)) (lf 136347495333899)) (node (node (lf 88255274378863047984037892) (lf 14630436916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119860593516682) (lf 1103512760656707606) (lf 119860593516682) (lf 119860593516682)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529)) (lf 119860995194891)))) (node (node (node (node (lf 1597575) (lf 136347495612427) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 16643981364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1103496268921569316) (lf 7449862223) (lf 7449862223)) (node (lf 3326231) (lf 7305793443383040573466) (lf 3326231) (lf 3326231))) (node (node (lf 81605370723245044590002182) (lf 1144024266984456220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 16644522104) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691900407449987498068) (lf 1103512764549021776) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3359063) (lf 1071957878195994672) (lf 3359063) (lf 3359063))) (node (node (lf 12282159251) (lf 1026937269984591912) (lf 12282159251) (lf 12282159251)) (node (lf 1432179870104207390) (lf 126458065109076) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 15369789603) (lf 7305766411889671651336) (lf 15369789603) (lf 15369789603)) (lf 12483354664)) (node (node (lf 1564831) (lf 119858310856748) (lf 1564831) (lf 1564831)) (node (lf 56630687899719) (lf 1103463281961631756) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763)) (lf 109963645616139))) (node (node (node (lf 9463472261) (lf 1117015860944044043) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1103503965637296166) (lf 6510223377) (lf 6510223377)) (node (lf 3457321) (lf 7305703376888051138596) (lf 3457321) (lf 3457321))) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 169328347742228) (lf 1117012567241195584) (lf 169328347742228) (lf 169328347742228)) (node (lf 121510733373595) (lf 6124985639985762959368) (lf 121510733373595) (lf 121510733373595)) (node (lf 3539301) (lf 936857586492899398) (lf 3539301) (lf 3539301))) (node (node (lf 1515657) (lf 1026943867054456872) (lf 1515657) (lf 1515657)) (node (lf 140200551833759) (lf 1117018059967332438) (lf 140200551833759) (lf 140200551833759)) (node (lf 196819964190790) (lf 7674512144379207122956) (lf 196819964190790) (lf 196819964190790)) (lf 17046757416)) (node (node (lf 1843357) (lf 136350985551916) (lf 1843357) (lf 1843357)) (node (lf 48933166964745) (lf 1103503963892465676) (lf 48933166964745) (lf 48933166964745)) (node (lf 25233924184) (lf 7305793440084505690132) (lf 25233924184) (lf 25233924184)) (lf 900825487650652224))) (node (node (node (lf 1122439) (lf 774704900767809564) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 1144039661892304950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 186922882998340) (lf 134703329247300) (lf 186922882998340) (lf 186922882998340)) (node (lf 3522869) (lf 8191264186018032074788) (lf 3522869) (lf 3522869))) (node (node (lf 1543675923) (lf 1035922479140667432) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7674737355146901635140) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 119858310578220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559217) (lf 139654621511800) (lf 12953559217) (lf 12953559217)) (node (lf 2040037) (lf 8781397853597086302220) (lf 2040037) (lf 2040037)) (lf 116557292929076)) (node (node (lf 11476983971) (lf 1026926274868150324) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1103473178237517846) (lf 114912455598217) (lf 114912455598217)) (node (lf 140204243271902) (lf 7969732112650693017622) (lf 140204243271902) (lf 140204243271902)) (lf 1008916276754251848))) (node (node (node (lf 1155211) (lf 1116978477548339228) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 139652205330516) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1103496271069052996) (lf 52232775720983) (lf 52232775720983)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663))) (node (node (lf 10182981046450943836164) (lf 139650190983208) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855787295844221098) (lf 1008922871206690900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018385) (lf 6494019600652427411464) (lf 53332690018385) (lf 53332690018385)) (lf 119857236639755)) (node (node (lf 103914386186381) (lf 1026922981165400108) (lf 103914386186381) (lf 103914386186381)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040960177) (lf 7969876222341210996748) (lf 16040960177) (lf 16040960177)) (lf 102266796302390)) (node (node (lf 125355869642914) (lf 704564) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436432397) (lf 134702523695130) (lf 5436432397) (lf 5436432397)) (node (lf 3326217) (lf 7453367393773962166294) (lf 3326217) (lf 3326217)) (lf 1026937269984591883))))))
set_option maxRecDepth 524288 in
private def p27127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16408b411980b2046208dc0590235045602c81148d631b5c35c46898dc61a22324c6e30c91189e37186268c271b3c30946038dbe180a2f4c6df0bd119d636f86c68ce719d4339465f8cea197a320c6750c8118be33a862e8d5f1ac4357469b8d621a6a346c6b10d191a1635886848c5b1ac431646bb8d9a1b12341c6cd0d051a9e36686ba8d4b1b9436046678cce1a9a348c6670d211a8e35286ca8c671a9431946318d921a8a007c6e1001d17ae3708630801f17ac00745e98bd2003a7e5c05b1f953e3e07180591f1d3efe2118fbe9f5b018c7d64f4181063d0279ec0831e79026603f8098842f018c10b43f5810a0fd21fcc08507f1087e031821e8437018c10d421980c6086210ec063043908f6041823c846f020c11b4239810608e211dc083047511d62d48474875701941d5412380c2048a048c07f0121025e03f80968a73169c29c447b8b5211ea23bc5a908ed11ce2d4847288f316a423c407380be01ca2e3c5a50b8d3c160408f0482bf02040af415d810205720b1c08102c50eb603283ac875f01941d74f2186ea3c82788c0431e213e5e06a8f969567018c5594ff38a3a0dfa326c6cd0c993e7e0618f9e9fe30c3c1304fb38322016c1628fb29e3b144478e409380fe032c04943b180ca0ec27f7c1a109f53dfe2878645834213e2312c6450c490c7613d805b03220c7431b8f7e9fdb174c1b146378c6e1b3c33246218dbe18827f5c02907353fa6073802c9fcf07cc7834fe58ac60bc27e7c1d70522018c7e74fe3833a02f27f0c02b07353f7e0eb82029fbb047c07a4f0981063c227edc28d0af53f6602f804300e51826212858c813f182404f4fd782620b9a7eac3d900e53f4e06d8fd1884a02f27e7c54b04313f3633b85f487ef02141fb4fbf80c60f4c7df43ef86d60fba7e5c2751efd3f26041828101793f1e15480bc8cab027c32a811687f702141fd4fc580c60a0c05e4003858a000a1fbc42107ed3f0e173812d05bd182e04f860b0d4a1b2c2b846078c0e027a7e0c085085a0fda303c6070bf201b27dfc54d075d3e1628b844c8c1b183404f46538aa6080a301c603013d18ee27e84408017015c111803300d100162fc86528007015c00186a50c76083c00580051f09000e02b85fd0c3a000a30cc6190c451816007809f0c0a17aa323c6a50c8d3e2e0418f8a9f7b0764132467f8cce19fa7ddc04904a207640fe4fb99f5e0d3a7dbc0cd05593e460eb8f909f6b015c05f808b00d617e43004fb381c60452117c07b045d3ec614c834e8c8b1b2432243a980ca108c1b683a89f5f1b543364fad8506085a7d5c65b0c7f1b3431f4f7d813e3df403546d58dae1b5234ac6e30d290d1e0d283469f53109c05e4643813e18143214fa78d9e18da2fcc6cf0bf13e7e02d82251f3d3e9604283f69f470aec7d0cf690b75025603f80949f3f00c403446518ca20a6a7cec6e10c853e6602d8f989f37181c04f46798d9e19e233ec63b0d4a19f27ccc1d50421000e034800302293e5e0218f169f2b03642c645ed8bda027a30cc6cf0c31195630c86cf0c0d17b62f68608853b027c305829d0bdf17bc32a46158dbe18527c9c069013e3df67be85f49f230a3c03182d1042d186e36486248bdb17b430d81149f0701fc04946359f0618d27c7c18f02293e3636f86349f17076411e46778dbe19da302c6e10c093e261ac834282c302040b04f87814a0ab231cc61b0d9218e27c2c11500d218547c1c6df0be918463708610840f020c1034f818bde18ea103c28b047107fe0ff8017040d059604081649eff0754107416581da0592328c09f0ca23df636f86029ef7018c14781d704313de6032836d07593dde00c802b03f90f7e02283de9eeb02040b24f7381720d0a331c5730bc117ce2f9866283c707840f185a29ee308246f44f6f8b563db62568f6b8b4a0bbc2e34f698da6195e37186569ecf1ab42f8c5f10daa16e27b2c58d052e3d8e2dc8f618daa17c4336834a9ebf03640e74f5d8b5e3d6e2d282ed0b8d0bae2d785a505d6171a7acc67106993d5e28186ad0d2e1182100c1d900920802334c6690cc31b943304f558d2a1b8c3554f538daa17c435685028cb319641a685f10cd93d4621d85009e9f18a434bc6d70d2d3d362d585e08d27035c1564485890a1a4c34fc6e50d3d3d2e1808303056a08da7a1cf430b453d2636b86589e8f0aac15180bc9e8b15f42ea4f43804e00a42914f4183ce0a3411b4f3f8622175279ec289046d3cee2dc85011e731b5436b86ac9e6f123422f4f35802a00a41ca4f339afe091c7514f318106076414582369e5f0ca41804f2d810a10a41ba83fa9e570c2c1824f29814a02a427a4f27861e1752792c06507513c8e364861a83bb02bc05a802c83b7076c0ee85a29e43019421483a89e3f16ac2794f1d884a3c6e0d084f49e33028c05881ce9e2f017c1f380729e2b16942d585c69e2702dc0e74f1180be034c0394f0f80be0f8c0394f0d8a2a17521f9c08506de0fca27bc42300ca0f341b683aa89e713dc05c84f287bf017c06a83df00e53c2e02f842307aa0eaa1f9c42107e53c2614682389e0f16ec29486d30d6f1b8c35b4f0581e6057a781c49d0b7d3bfe228845300592ace0ef8289043d2a96248843b1dfd2a8e5518493092a2a92551caa3093a2aca554cab7158a12445544f01841208a277fc39f0791) (ReplayFast.packedGroup 6 0x1e028a5c06500c6018402f8ebd073e17741728784a293007c008839900ca1ca439187250e6e1ccc1cf83891d65451e032805f1a2245161128e98a2871f941048781066e1e728a0c06500c6017c00f80111ce239cc67a858b0abe399c1cc8e6f227e0ee471282270e4544fe008801d040544f62af8202a277177c2c08ecaa273018c030832d05b944de05a80a30899437e2e690dea26b16742d081e8a2670c2c180513186ce0edc1d2512f83a244b613e8210a25710c41d5512986de0fea893c5b30bc144962618f74a247078c10b5121819605d4048511f86fa168a88ec17b2119446e064807282fb05f484651198b46445e216837d07e9425618490948ed3445c39981ef0ed1445e0fa81f10e3136366cd8d9f0902363288ac0630432008c05e507fa0fe1b4a889c3090ba944462b985b10bbd443e23a847b08a20e5a886c69d2217197c15f51098b660cb42f15107870e149a882c19f2151440e293840522031a3435e4feb802a3faa87fc4a721013b1602580989d7b3af468d83b91d89380625685c68cc716c43314d4b848e35826a3ce011a960ff46a34e0187fe100470050fd8962171a87dc69b08bd43e61c5845ea1ef13d42f250eb89a243aa87ac2bd0cbe43ce36e85b8a1e301fc00980830046080c13350ef8a5243b6353865aa1bb0c3c03f8083054e4372875c085010213a426550e983e608246ec50e3810a020426990e2a1cf0af4872c65f0d39438e22784cca1c3004c01181fca1bf410c13350dd8ad2099286dc6a70a4d43660968feca1af099c86ac0130046080a2f9c5f30b75434e16490d18b7217ce2f986dc9b7b36f470d81691af5433e14481df0431433614190c6922b247c1c38914a19707940f385a2a193168c0f38304a18f075c10c50c58d9a0c4c7c145e980b607442f450c381ae0d841564e1180fa105c3014e0f9c22100470750c18186031472050bf834a0bec0ae50bd81ae42ee0cf80bca173035c0d080bca16f36ec1e18db6a16b10c41d750b3850208da858ce991d5e067c1428359068117c62f8866ca15f42a405e8081060934ee1ff83fd1a75052e0c780e3029542b61428340a1570a1415650a981060a2c05e50a78a16061c0e750a581e23dd232ac0590ca918660c7814b0c32045a851c051214314dc101509f84da074c120822ea13b02ec0548219002e01ca84dc1a301da048a843c429210d42660d282fb05160d0284bcf490cd9425619182af05fd424e24584608d6b1a9435a509189ae1752847c4d708e54236073815ca1170a2c1a25089889e11ca843c375075542162b385d4873b169418985690ba90e4e1c980190739420e028839ca103134c2278474a0ff1adc293507d8716101a83dc44f08f141e60aa818aa0ef1a243555075871e11ea839c6d50b7541c626f84c8a0df123c836d06708c141ae26a906982aa1322833c69b0db616e2832c6d30b71418e28f851d0059418622784c69f8f0a847e3505f8616175282ec57701793ebe2dc81c39f5e0d320d9c1c3036602f282dc4a70a3141662449057821211d282ac0fb02dd414e153858ca0a30a34827c1d9046d41362f88628a097176c180504980f201dc0b6434785160bec1a3504780fe032c05e4e1d802a07f26fdc04b1f05375e02682029bab37540c78dfa9bab375c6ea81971c39375e0ca81910332375a80ec0d9203937ee0c981911bf535be06280bf018635ba822c1a101b23f42821c5a704053f3601a83b9074e3f340354ea39b0e3a941e28ea09b0f0ee41df8ea29b03361c29e8d80a083020427584e9017a006c0af4f0589863c1281fc0d31e1f0114787503d832a0b1408a503b81ce066c0b9815ca07305740b080f3098d40de2fa806c9def012c04a457f8afe1752777c42509f13bb6777841108363bb2777cef7081e3bba7e5c2231f9540d612c85d49f67136c2ea437986f20ddc2d14639858a3ecc31c820ea067061c7c1503186e20e521afc35f0ba940be21183aaa05b11fc08b502b8aea177a813c28501ae409a814c1d1001618d41074ddd825a3772813c35905590d6e1ad85d4a04b0f1c03585ff0d221102811c5890ba9404e1a18345061a404a810c28705593f8e0308fe2a03f02ec226501d8a22073a80dc1ad068140660238f82a01f0334024900ea02f06440a55015868a404e1578304a0230c4c2b48266864f0c9c05e4fd3850a06b47e9500f84ae0252806c3670749402e21783b0a01310bc1d7500786da10bc7925005837e0c547864f1781aa3c5a801c4231e49400615d86570cd60d2a7ffc54907613ff6211844c9ff7161c2ea4ff980560e5a7fbc5a50ba93fd608b86150c1d2aa655483409fab01247c1420583b608127dac43106da0eaa554c2930bbd098e01f8f8284bf098c2e8825e95470db41e7839884b70124065825b0dcb061404846e38bba0a4c1a246e1807e1b7e06580948daf14dc1cc46cf8092033c7c146cd819e0252365c36d07310dce0c281870ba90dc61b983710b450976024825c81270124049425d84ba0252364c0d908991b1e023818301250b7616e859b05c919f633e83a687df01f41f746c580ee3ed2360caa315511ae60328fd480db015c036406980ae01a2037c05700dd01ae02b806a841f016c107414b80f2052a0a6c07902990e9e02e83a6811701dc04543a580ba0e92109c05b0425084602d8210822f)) (q (ReplayFast.packedGroup 6 0x3a941129142a2bb1134778514d8cae0b028a4c43b076602d40518065229211346e3514988760ecc1dc83bf226e370c8a4914d227e36728a6c0631b56088c0889142a293018c6d581110a6e367411191439e761cea7c9c02f1f25450621d83b3016a028c8a0844d1b75450609d843b076602d40519141022238328a0c44d1d9144ee75f908587723ada7e6c2251d2d1b5e00f80110dad3d768a5914c9eb311bc25a4ef38a6e44fa767c5a721091b9e37386029c1b1274248881c8aab007c00885549bcf02d400f83f49a17018c02f8cfb00aa34e4706827d0c151e2e031805f19f6018466f85b30bae16c42ed8e0d0f16348267ec6d30cae0aea375c06300be33f467982211a151556299839684171bac32a41118222082c2e28555095a0ecc032805f003e00446f38ef31a21379e1d9805f003e00441de83b51d9d1bde4228d108aab082c2aa8de70ac6171403187230ab21bdc77ec209185d15562b180610416171403182dd062e155424487bf0fbe3bf47ac4f559eaa119277ec6af0a051556177820b095a15526f3c4b30f011bde25987e48aab155409d820a8aab082c25985550222007c00886f71d5a36fa37bc555041612243ef8f570fad15566f381bd041612cc0888065003e004477e85550732211437b4efd8416379c7ae81bd096604440328fcd1dfa3b0a7e6c0b50162019400f801109f244e42af8399108a45227aec1bd041612cc088806500c639c477ec3bd0def1bdc3eb4ef3877a0f0c2af83991d65379e10584b31bce3b763eb81bd0ded379e02f801f0022379c767cead1a1d379e088806500be0ed46884dbf80ca379c1de83c31b7d379e032805f198e0ed466243a387461c92422c3bd07863aca3c5c2c50f191cde2b58f268e3b080c21cc56b0ba90b96032805f1a6e0ef477a420b8f160444032805f108a3b3c176820b0e521c742af82e50ac6459c69642e5818a1ca439786e700ca018c03080550022007410182e50ac61c8c21c83bd1c0a156408987371d02002c2fa820d0c050b960328e5b077a458a105c06500c6004400e82e504160ef4740855f0446080c72d420b80c6017c008801d19f6157c1018cf10ab2082a172c55f00c6004400e820305ca38b42b1875b03e61f8a422c78b02220194031805f0022007469b8e891dea0ef48b18223227a39923c5c78b1eba158c422811100ca017c00f80110abe44ec1dd83c707820e5c6914845908a379a756c55f073121162b188449d1712046ec4e8386ce3f323e6c75703e61f326f3c5631bcd381e032806300be33dc6f5ce29044e39aa6f3c111074202d4058806500c61f5c6f58e711bce3a0a6f5c0b50162018c03087db0902378c6f58de789ea04e484043a180ca018c02f83bb078e33da088d15d05da04443c583a1016a028c2b1844d00ca018c030805f19f2379c8af8e7e908b21143ef848d1025211624584970fb51e2e397916309221ca21d0c2e50ab20e84248915a85cb15642b191428417082c0f9878b04122112105c75104121db2088d15d05da04441728ef30ac6082a3b4c221044634222aed0ed0575082e031805f002200742af8203041633ec7428e2d0b16160401987691cda3a2c11380c304e634d4034420b802200742af82030ab2017c703855d0446082c699455d80be33c473082250ab9381e032871d0e6e08343c185811c1a162c8a08e071d493836032805f1a7214f46964e078022007410180650186450472d8769001634d6002829a8f0702c403280611c163bc4162853d1db61b8c77e420b80c6017c67d8011003a162c105455d802200742c5855f0406390a1d1c80104121e0a1d0c789041220e2105cd09044244f46784111a2ba0bbc17280651c0e3bd40318e8900c2383477d8d3522c2457405980b100aa0bb48b286e70e3a044c08882c522d23b741a285ab0bbe16142ae83dd1d5a1cdc774826f0186082c1d183a1006a18128b4c2e500ca381c77a8d3522cf1564391839f0e6d45961128ea78b163ab2703c2e51a6a45848ae806500c601847538deb1c0e0efc17685630e4644ee3c0855922753bce177915c9d4f019469a84811de60b948b08ea70e5e12448b1c5630e453a9e03180651d0608942c58ea6a2c30194030805f1a6e33842408d2e9d571ca43c282090ab2206a69acd3510453a1e17687290f0a1d841128223058a400269ac0630b56177c69a85811d0d34d639485ab1a6a177c11285830b56177c2c08eaa9a6b16ac2ef805f0b0234d28aec2e500be3b3c68c82e51d9e45728afc3bf09021f6a8aec06100ca3b347618df7077e12042b187daa2b7206c3c282090e513b3e05a80b10b8e16ac27c42e58b8a0b9405a80b100c613e473b82e522b602c405a84f90b8a019476585811d8614f4767515b8b8a0b9405a80b1096612b427c801f002215642af87e5100221141cc83891d751bde37b80fb0eb5456615e8f490d59455e1cf8728a2ab136c1ca515389ea178a8a8c4d50ba9453e0318061066e0abc173514d80c6017c67a8e67044e38928a5c225044638e28a4c72322871e0489dc2090fc90b962d584b3095a1714172913aa2831ca41cf872285cb45042d585590abe452489f801f00220e6402f914b05ca1f9440088450712343c1118e4485cb007c00883990412450c172514b80ca017c68882231c8d450e29e914a85cb018c030914305ca) (ReplayFast.packedGroup 6 0x96e24490810fe10616237805f00ca018466d8d1101ee0ecc00f80111b4e36c46958db51a5a11fc24a848d078234bc6918dc70c46347c0c28ce31b1e094e8408394830b017c032806119b6037c0318cf7207a185c30881851f3a09ec0518011206a32cc12d809104a633b411f8d0303a208ba81ac03702d203fa0c2c05f00ca018466d80df02ce061407f80371965188e1ae805f00ca02cc0588dc919c6188c1a0834309d20bb4417462380be01940308cdb01be028c008830b012a32cc01b8169029603fc30986229b9302c400d817705e605726e3cdbb00ca017c5c880f7002217543c58533221d36ee00f801109ae0e526dac05f00ca050c6884db19b4e017c032806119b6144428b8d2f08fe34b26d3c05f00ca34440308cdb1b4e36b60a18d2c9b4f11fc6c8c491092a044441e4cc78b163a5a1adc0b301460d6c81a82ac88df331c0a1846e9b1f02c400d8f7519970c340af4cc7998e0ecc2378cc98a2e44da663c46f198e04ec6dd4cc7998e017c23783bd0276330a663c46f00ca04ec6dc4cbb803e004423683949037206c68883c51d65206e1df83b71a1d11be2378fcd02723322237c0611036331c65d83bf08de04e46c8446f88de32ec2418dc71036331c1df8d8f0272332c6da4d8f80c604e46d64cbb998e01940318cbb0272369a65dccc700ca018465d81391b1d32ee6e38cc700ca32ec09c8db09977206c112846f198e32ec03281391b91331e40d80651b8e11bc0318061198e3b046fa8e751d3a333e2418ccb844a1ca2663c06508de018c03083bf1be239c48a38cbb88fe1ca240dc46f0766019402f8cbb1a22345c23e83b71a1e018c02f8cf500ca344400f80110b020e5c40d8d1a998b0ecc89b4cbb827211bc1d9806500c2017c6638cbb1996120c1db8cc500be018c65f8065198e007c0088581072e333c40dc55310353aae409849d1b9f20741768eaa9b8f459c2c58cc980ca33246e78dc9078e371a6e7c3bf077a373a664c06500be332466351678b1604e47e6481b8a7a206a7e6c0651f9a459c1df9169877a3b228b3cec11ff70f1c75f4e0d99120f1463d4dbf990e0f0c63d4ccd8906204a237ce0d1ff60efc1de8ccd1b7e11bc09c8ec888df33342378dbf1c1a3fec1df851102723b328b2c2c121db43b4296515d9eb2320a7fdcccd1b7e38340328ffb22ba0f1c09c8ebea2bb019409c8ec0a28709d47cc4ffb88de33342888ffaa283088c814513f852e08947034ffb80ca04e47614ea79d4e3bea706cdbf199a383409c8fcd80ca017c6888d1707763452706cccd08de14447064fa79f4e08427d0cfa105793d6600f80110b52169c1cc4e0d80be04e468c4dbf88de333402f8dbf1c1a143409e8d189c1b33342378dbf1c1a3d6409e84a7076a017c68783b30f153d666668dbf00be4502698cd31080232da75dc155055e0c02706cdbf1ff633326e5c5b3229d36fe2378ccd1b7e0ee41e1838100ca38342868dca9c1b019409e913a9b7f11bc66683b300ca36fc286813d094e1e2c4228eb69b9704f47614dbf8766129c3c5813d1d751e2e00f8011072911be7068dbf08de459441c446f8f16044466683b31eb238346668dbf0f1611bc031805f1b9633d468783b51a2a162c2a98d050e5e088489f8cea9b971e2c09e8ccc88df0ecc00f80111b9611bc2a983989baf088c7254dcb87720ef403280630e5e04f489d8e6f0b163f323c5cdbf1c1a33343c583bd077e375c8ae478b9b7e3834088883d016a02c402f8dcb1a6e450c8b2883909f21e2c2dc806500c61b4c35b8eeb0ae615428b2c39f1025450e1d980b50146017c69483b5228545761dc83bd00c63b9c73e858b1b56361a6dfcccd027636fa7fdc06500be04f46884dbf80ca017c6df8dcb1a5936fe6df83b3016a028c0328dcb1dc20f0c8ae4dbf9c1a044441e8dbf1999375e031801d1bae458c3974dcb9c1a04446e5883c9ba3195c15e4dbf9b7e372e24a88129b7f0ecc05a80a3089a007c008839508de0e84032805f003a34b46eb8dd11b390e8603280631d020e8473f4d9d9cb60f1c72c4ccd9c1a0ecc032806300be007c0088ccd1b4e331c6ce8dc71b7e372c1cb85371ba2366a6e5cccd00ca36746e3806500be331c1e38dc91b7e0ecc8b24d9d80ca33346e585111b3937168628ffa9b3b3834666805f00ca331c0318da70b1636ac6d84ccd999a38341d98dc5226e36726d5c2250e5d36761dc83bd1b8636ac7798d9c9b57018c6d58dd184461cba6e2c3b3199a0ee41df83bd1b8a14442878dce9b8b37446e29165803e004425383949993332c1dd8cc8999b017c66680611976330c706814319960eec2408cc90a22204a775c3810a5e149c41b4e0d876602d4051805f09fa10ec7758e0d089a3322003c67b0cf23c8c7cd8007022d383627e8e0ca293082439d463f8cb618fc1155143889a34ca706c3b3016a028c775844d0876044402f91431c1a34ca8a1c05f0876450609e8d149dd74524775813d22813bae21d9143077e3cec775400384f6000a8afc2230e753bae8a183bf0772452421d811100c600748b3885122be3bac8b28dd78a6e375a775cee70b023baa8b3c063003a154c6eb91658e76458e8b18223044e3a142c58e6ca2c738b473082250b16390a8afc3bf076602d405180630a7a113474251438222383421d811100ca018c7788e810b16))) (q (q (ReplayFast.packedGroup 6 0x2d4058819705ca1e2c84084fa8417052c1d9805f006e139469983b51a52027c6dd814d08de037c2078533016602c405186e906820d140df820b0a32410468486e319ca063c21e414b8766017c01b84e51a660ed4694809f1b76053423780df081e14cc0318cfb016602c405182c3058a34841a083450a321b8c0a5904119ca01e4105818f087a3422105c3b300be00dc2728d33076a34a404f8dbb029a11bc06f840f0a6602cc0518589055a0c2c105443d818e342a0a5c1bf013f053401b84e50c3e11bc06f805f1a66103c29980b5016602c40518055039e059c300860f1a4210f431082c30682188c04f86550c36120c8b0814b1e360554672462380be13946998621022610ec4094621829a00dc272805f1a6611bc06f840f0a6610f430780b10146073c300861f00aa17b40cb843b02221f2c7d7883c8c3f018c02f8cfb04de09f468485831a71183e02f80b1014614cc0e7860100c633ec02a827b058a065421e85ec8c0301dc03c8cb902ea3392299c06300be33ec02a836106ae3424690826f018e0b140ca85ed05d21ba2272c03708de0ecc05a80a3089a037c02f84fd0a2234dc1f9c1970836120c12e861f0cce1392105c05f172e17520a6c05f029a0ecc237806119ae037c1f98fcd1a2a00dc20783b51a1e18040cb84830416341430786170c222e2c00f8011072a0e5c22d846d0a6614dc1af8ceb007203fc0b384a71e31082e02f806119ae018c67a826f018e082a300c14d00be00dc1f98d15076a343c7e6848900c633d403280611a32143c21d86010f120b7442185dd0bb6346c171853d0b3e154441c4601822220f402f8d1900c2335c0318cf500ca0b143008d0c8c1f053402f803707e634541da8d0f1f9a1224237806119ae037c0318cf500ca40f4686825d1a32143c21d8111107a180642185dd0bb6346c29e88390aa23bac35386d90b7115562aa80b50146004422690c51b7617520a6c14d018602fc01b83bd07720ecc3008e9b1d2e188c6b546018b16053405f8037077a0ecc051806500223f3489d8c691af232ec2c485d504b21b920a6c037077a0194031814d0c0244ec739800b1de6392a300c46f029a00dc1dc80630c0239bc7cf8cc68c0311bc018814d00d2162c7798f5c829b17d430a85f7006e0ef42378061029a0fcc7e68df301be1804287825d1d9518062378037077a01846f980df1f9a0ecc7ac8611006202c400f801b00220e541cb83a108b611b42998d7901fe40d40b38f190c0238621f9c3b3016a028c7c2805f08de03dc14dc061028d09760cb8483022d053601b83b900c639bc1de8eb70bfa17bc2fa8f8d0166019402f801d0b02162c75e8e970a7a09cc112829b1f3208fc11b8e92806f0ecc05a80a300ca00dc0a6825d07e621147c28ebe8c03444c0ae43f384ba01940a6803700c639c41d98011003a332475f80c507e617d400590a11c8d0fce0a6803708de01840328df101be0ecc12e8cc91d7e03141f9850f1d86065c208860f062e144c63180a30022185431081150586180485885550baa3724186830b1c2e02440a581691ae9180603280631ce20154112826f0dcd0fce01b814d00ca0ecc23780611be209746648ebf018a018c738805507e63b0c0cb84110e723a64300826f1f3e1b9c2fa4739829a00dc237806100ca37c406f83b304ba332475f80c507e63b0c0cb84110c1e318c05980b101460d642aa81cf02ce1ce408a82c306820c34659846d0ba932ce00f80110732157c25a4739806e053403283b308de00c40308df104ba332475f80c501be018c73886171e4618442fd80ff0016116c36b8e468c1f01840328df100c639c402a82dd1d5e09ec16286e90bd90fce0a68065076601846f8825d19923afc24480631ce2137c088843b107a0fcc3078317058a0b743c4460f80ca3a6475783591ec61f2a1f9c03700ca05341d9825d19923afc21d80631b5639c212ec46f00c2053402f80f7028d05360a1814d08de097401b43a18146007c0088f83072a059c3074253803e004412983f284bb0e841d980f7003e00441ca8397210214dc12e872a8c473d640518011206637120a6c03708de01940a681430c4505362c3814c83270e242468ee0829b0e8403283b300c601840a18ea31c1a1ce47028e8101be3e7c2fa86150c4240f476c91371e1a14446e48ef51c42064c0a6473980ca0ecc05a80a300c601841e28dfd1cf2037c7cf85f50c2a113403280611bfa018c73c903d1da23c342888dc91dc6387c0c9902c8743162c0a183b300ca007c00883a10c460e5c29b8d9d04461ce2311c623078e0f1476f46239dc20f0c7784003832a000a309c58906b5183e22d80fe8c03019403191471ce1097689f80651c0e07561118e3e830b0194008801d2086306a01bc06500be11bc6888185006d022e03d81d5001d00de032805f1b5a017c03283b3003e004401b845b08ba0e54691403780be019407b80b10036096c01b8cb30116338c0ba815e8117017c03280f704b600dc65980a300223e0c02f806500c2336c06f818f022e185c30880371966059c07f803919da028c12e805f00ca2e441b9403780be01940308cdb01be00dc671818f1fea40d201bc03700be01940308cdb01be018c67b80b30162006c0af8f7502ce03fc30786130c2a180481e81171a3e026c17d808b1a0608fc12190c31a0d) (ReplayFast.packedGroup 6 0x2cf466688c69d470dd421483f49d373b6c76c83b51da93a4e34a846108be03ec1c588c6999313540aa8cc89d13057c80a46218c42178a455c48f11553a1e0a182e29ce70a4c2c64e6f8b02177a732cf4f2125388e5a58493165936266c485b8820b021477f847308ea0dbc082802c9b4f16a482f4ad19b4e2b42710c1031fb9387e7b385029c330214239847506de3fa270bc30f1fed383600087ee9c1700043f547bf80021efa3f3c0010fcd37ce00f8df29c0f3ee42dc4e0589262c02701c48b167d37f60d780bc9be702d41fd45e7866e16cc2f34ded8d361af26efc42d051a377a6f5c5b10aa1377e11e802b07f5373e247849b15c5372624c8dc789362bba6e2c4991b77123c59a4db5834603b40af4db1a1ca11826d6c3171f5d33f667e85be9b5741340b54da7862e367632c82bc9b23123c4574d8fa16e330a6c5c95303e62dca56ac493093a2b526c4d14d0da5361e5618ad1198a225269cc5ab205534de07d88b89a5f117c231883901f622fa672cce5205534662d182f70bc534362f1859b2265027e04f834e9a1700641014d038bc633962c785d499c710b42c642a5854a09a2670c39f0a7d337e0ec853899bb03ec8494cd987123cda667c0b30059333607d906e999313242c9905e998f125c2458ae28be32c4c5568b2316060d3424985f0998b126465dc0fb1973439c2304cb389323eba572c19b01792b667a482bc8eb700043ad487b81f64434232486f80021f5a430cb0109222b6242fc1df051208f2421c5ab0bc520e624b849909162b92409c19b039d204624c848b14011fe61788c6c8f97172486f47c5870e440a31cc27b0c7111be06b846e8117016c045478b8342429a374c285217918660718618845f09dc11743ef882a0fba362c02f0d89184e26a86e8859f134c30941e183c20b3a371c1ad0dc51e260d0901c8d73034c35c454786123cba079c1a701e5082e2a3820a807f00fc88d4783834e3c12325cf830096192a04ac6230e7202523b8cfa507ea113c1b784788e9b3e941fa802b06f641a411d4739802e0064376c23701760fd2375c5cf0bbe17942cc82fb09911ba60aa84ca8dcf17442e786e582aa1a3626485a10609193e227882a8c970064023907b07f1188e05380a9046e00ac1fa461b8ee2173c03e807700f6188c2b3884703ea0924325864f1e921a34203882b07020e2c401844f0c351b5e219828d0179199e08484788c4715a43a546218b360bfa30fc1f50491186e23c80f70581184e0aa82e48c1f0abc16f460183e21c6a2aac32d224d14ce0f885288a0b0a0c10e44e5804e0054101449f81961b92167c2cf043511be1b081ce887b075c10d43f38b420b8a1d0c0cf012d0d76026810e86b7135c23a40f381e64492107c1d104f6083a131c0c904c50b9622784c884b71524895425383be3cf20eacdeb044a0752108c21104a621bc0f9887484a707bc0f8887a8423217c43381f510c1082e2cb85910b3a078c14182188123012c048414d829a1fe424987f0829b12642478812818341fc2dd40378a7a44b2000c0c1000200dc237814d00c2018c10883bf1bd20ee47018ef31bbe07441de8e0b0b1637b413782251f3e082c2fa421180c2017c0318cdf19a60eec1db8cdd19b2162c66a82110a22338423e8ef319a2088439442119d5611f46c8420b9f1a455c108414b83fa14e207fc5a90b4a12d2000c0010183050c0a640558e4a1bb407d8718800311bc06f814d006e0ecc0318001077e0ee41de915d00aa03047428ee71b76072c0df80ff1d52030c7cf822504de17d430a8f8d1de6398481481d10586084412e87831df503fe05980b100c6006c2c4835b0baa430c6c4830b04aa05748b18e2302d21bb2060c0c100aa1444000803707720efc0318e7d1dd2162c6678d86818311bc07b80550a2213f41d9803700020efc1dc915d01be094c2aa83f3006e0ef42378031077e018c7448d8b1df23a9c03b836b1f3e17d42f48ef31cc901562378001006e0ee401883bf01be05341d980b10146018c00f801100aa0304241825d0c2e207430882ef039e1f140b380ff1d0e116c7568e7c818300dc02a80c1076600041df83b922ba11bc1de80df029a018c08885050d6619cc0a58cc51d0a3b9c12d87d30416408c7548f9f0bea185481e834c84b7018c74283611d52089439d420b8162028c00f801122aa073a0a5c0b101460d743e981cf06261d347d8873a818320f4666811080ab0ecc05a80a3089a00dc00083bd077e0ee477380631d0a11bc07b83b3016a02c402a84831df616e427a86db21021abc36b8e61044614043974055800200dc1de83bf102616fc36d86af0a0d000601b80010776017c02a806319f212040a68dcf006e0004237848101ee126c12d881080ab11bc0008037090203dc66284fd0a2a14440e581bf0f8a1bf402a881d09361fc423a8599013e0d3418b85e31045027e839866c80ab120406f80f70b6e1d8439480fb0fe2127c23d86a10c2a09742c58ef30dd500060a6803708de0ecc02f84e51a660ed42078d290c3e027c6dd814b018200040ca820b1a41000606f805f00aa04542f6861700ee000430883a11971030602f8b970182031c65c86131a11082e0a6820b05aa027c02f84e51a6602c400d8197031e10f41728ce5229e13a47ba443d8766017c01b84e51a660ed4694846f01ee)) (q (ReplayFast.packedGroup 6 0x11d27e0c0f721010136269844f00a2013423c4fb989262c0a336c5670295079e0f3866d16153e662d282af0b5e168a66fccdf046d3e162b490529ec3338c14b8eeb9ec216ea68cc2af060d19b60f38d191f0a3bac2b38fa5085a34e43364eeb9a32079c7cc8eea9f3f0a648004eeb9a323e140f38fa5085a179418b8f9f1dd62d445ad8fad9e5e26aa336c5e5062e19b27cfcfa50ad219b66718297157a0d2c33686d50b762d6a7cccd391f493e160f383291f8217926cdc1f503e6234a310c30906521794310842d0aee366c1fd4ee3842e15423e2ca1514221f144f24ea996a22d2c3e28ae899bf147c66f4e89892e0e2422f4da199c63e926cdc02b046d36461268ce29a33079c5ae474d9b26368429e8d9a8d17057c744830283cf079c2e485cf0ad2159c345874d1e7a26644f88b191e5e2c8a3a6c68b16491bae0f7891e8d17079c2b385690b9e17241f68d191e7a1b9c34586eb118e3b8c46646eb9d522dc46c889be8d171a2c43e46e78b9e1b9c3a6842d0dd5188e6f385690ba202142f28621085a15dc31180bc9e7b16ac4218d390bbe0fd488b837b09920be42d14d1983ce15a479e88cf0ace15a468c4f63a1ce1192686cd0d0d7923960f988e49ebb005c7d64f3d8b9e0fc43734db1891a36c2797c1f51e0d3bd6104839f1cd538167028b1099cb439c84946ed83ea33f2346cf49057d12f62d585de83cf12f40f3868d19921bb4672899916323b6e0fa8eada1de0aea672c4bd03ce1a3466486ed13e133260a58d8a8ddb12f40f38cc90dda339443b88c707163aae0fa8d038aba14aa672c87d1993135418686e519ca1d32376c1e70d1a12f43768d029373101c880852a8ddb03ec66481671372022437683f50052006404c810f17413aa607d8ea89b230e2c0448d909d533b6c83684d10912123c24d8eaa9a070fb4345468d8612340a345c967142a0e2c04484070d1a1a2a0f3c1e716493726024809883cf079c3728dc9119d3a4e0fa82ba8dcb135418686e49b9312f45108e9302960fd42af8b790b4e03ec376911309a215846e4906c9d2712f468c4dc586f6447a6c8c0fb080e1a2c34b84629b171bb41fa4b33891e1264599414b805600640a546ed817602a4659468d8d62149a1f8c68d0e72025412980850e9a0c340aa80bb01720fc40ee84c903163d2c0f28599024a04e40de86ec9a5f0c340aa84c90b261752376c2e30689079e59286ed1a5e079c4674d2f89aa055488985930991079e25e868d03ce346651080fb16e60e2c75689c103ea0afa664c38b1de92b4618482af06460c02376c4bd19922de456884bd19921a340f3809514421bb46c88ea88ddb1354186815503161bb407b906c95a312f45688b791993188c66483f500560dec11b8281051a16342b1844d09a23fdc17a84c8999302ec659c2ad19c52b4625e868d03ce059c7498a208ddb1224264837b1b8a361c1fa468d804e00a437641e78e72079c015814b86fa0dbc0a541e787ea07740f381d90be314e42b08394897f03ec83644bd8616021466484bd0be23fdc25f8303060a0ad4157868d15a234e41fa801f00323f1c89e826095a334bc68c83448d1b029405c83f500323e0c89e82668be31a341858cc9097a34bc56886211a060c5c19d8d8b0be1228624988a095a32c94346c30b199212f4697868d0c42340c18b833b1b1632cc56880fb119a22546e285bd0da61b7432b867305760d2c0f5829704c12b465688edb9b8a41b2659ccb3143d37461c585269b1702142688ce507ea007c7e3904704c922fe24c906c8d1b12f466488bf0d1a233a6c3c4210a311a36664830b1a5e362c2688f3d0d1a16540ac82ff144203ec6c38b789b172dac50880fb1b7641b26c3d06d0912123c24d85190842111c22587db215d27e624789f8917f0c2c66484bd1a3222fa697c0a701760a841fa826500323e0a68cc2a719c6098413283f5009200ac7c180a7019e414c329857a917f12f4664830b16f2233c569849914423cbc14b88bf1eb9343634d8464917f07ac13044bd99920c2c6c585a71e7a3d8c76d8d0320be12f425f8d0d062e17c468688bf143e233407d8ad0917f343418b8cb31a3222fc24c85b90da61a546974d199a1a0c5c6598d19052e361c07d834b1ba219aa659ca11196627827b3c3170bc934662d382330616338c1fa801f06fa34642cd9133067617647ca90ae9ec7362c2af8b2516f2362c51085a71e7a33247b188ce9a5f15846974f639ece0a9c7b14f679ec60a5c5698f2f16d93d8e67183f50ac20df41b78dc90a7207ac7aec0fb1b1134be44d83851a5d3d6667183f49e7b134482f4f2f8932381a671c42119c53c3622b815b09911f1621d87c49e0b16e43698efb8d2a117a77cc2e906c5340e1948d030bc612fc779c59b0a8d3a9e21083f49b1733241858d8b1db63bcc7538ef916463c1c0f989229df30e2c74988cd01f63bd615e8ead8cba1a6c2314e939d5a3a4a753cef31d4e2c62779c9f11dd7287c774ca151dc70e2c0604edb8b4a16ac4218ff70bbe0bdc25e91189d970cdc75ec5b30bc5362e5928a2119920c2c75e8ff709a2362c7658b350ac6331a765c48b16d9362e5b988cf01f60e2c23286990d4e362c2954ebd944233247548b791d5b12246e2848f09361344755c519088e2b8a754cb791d2716e474986d29c07380c5b24ea796e2) (ReplayFast.packedGroup 6 0x126479ec38b1e093c060c58b2313e23c040fa89989e033ee467e48e58d7e1904780418b8d16062c5b1818b1696062c26a88e5136628440fa82bb0cba1a6c59a8b130716158c79b8aee99030abc819860e9383210c28084f491cb113c1f8434b83ea0d2a342c1f32051062e0de818a8c971a1435e434b91ca25aa0c5c34b03162d721f8c109095a11d20c5c34b09aa055418686e70b3216848168305002e094c0c583f10c963cf4176812505c51f16864902c87e313540aa83f109951b9e26a8155061a41ac266864b20b51b7e1468f4c8a8308242a045019e9a10cc4214405885613d21f6cdc507f50d2e18686df0ac61a2c1a583ed142a2bd458c843b09b62d440aa844f059e2cf426684df09de12443b8850101ee45621f6c34b0ac61a2c2d2830d21621f1421d8387216e055426a85d50dce137c640844f099a0fb4811840509122702640c68b0b4a0c3426a8393190142de75589aa8f8b1a2c50489f102aa135422784cd07da1f12858c30d15ba136c2ea8ae90dce05542278c1989de133408487708697158c34585a5061a116c1c9834b15ea10ec1c290b716a10d2e22d83930b4a0c34858838b1832125c21d834b216f1354640434b869626aa60cc98d13ca07d40ff8c18a163169422d8393061a0e2c55e8aa709aa10ec640c5d50b0e3202853c37907613b966f6852c9aff0e147738ee507fe35fa373c4d502aa1b9c26550a181721132845c0bb051a43da83fc42b1f492b561cf8e468cd707bc14c8e4086972b54574866b0d5610ec28084df10860c5c1a58938a0ef416c2664f3d860a422c18046df9e1a055479e468b8abe1a2c36f4f0d86523c32345c4d50d15419621583f49b8f0e1479b473982aa135418690f521e603dc339818b002e40b41a685a1062e133439c8302962b076485946df8ac21b7a4dcc4df0bc51b7e36f8b4b16b6126456a90648dbf26e4585418b8dbe062a57fc01700560e520a7c3f7029e2bfa56ac69515aa117a57fc3371d96449c56bc57509e92b561c28ae886970a641a5464b8156192a41ccad710722b5483b4af1856a0bfa56bcad71b8e2bc256bcaff162a125456b4af195e2123459b5077960a124456f4f3d8b560ca46d38f4d086613d40558f3ca0e73e94837c42b085a12f282dc42b09f14136180830301060ad280ec08101060c0a7b0c5e108663c6a15ac2b5056e00b27a5c51f03d13c3618183010106166c7864ef39de6369a7a0c3170bc53cf60d3864a9e1b0ca47a583031d530a342f04e19817613d26f9c2ff1e82168a6d3c3290bc536461b783f49b13169c15a851f0b4511e626d84789967124c24e8ae6938341dc28049b989b61a2e1868ece8c9702dc0d68f4a8c4307ac7d145e783b607f223cc4ad0c950fde15783370601052e157833705fd04160f782ba813f079c04f83f7020a027c5044105813e0fb40a586210296027c7d2842d084204147c2856907f2006401585b708f2179c2f283171ec22d44101891105e207cc6094479813e2d720a5c105013e0fe47d281e708f20dbc2b4837d0a7202e48158ce30b3609340a544799f4a10b42108f8507f20dbc2b4837d0a7200a46c8830b0ad202e405d85a91f661a2a082c09f020a11e2310cb5b0ac63aa223ccfa516ba34e45ad4105813e04143108b5c820b027c1fc866d00563e9405d8237005210b405c81e7020a057c659902b0bca166c18b83050ba23d8455e410587f20dbc1bd8019005637cc26d810508f2122407b89ab1b122d42325c10908f5027e0f384d3013e113c70c84c8813f079c269809f0c960c247fb856720b5192e0f385a909a6027c6d58f3d059e192c51084d3089e13240a488cf13822dcc0fa86b10d1a05aa358c0f70c4712b4840409f83ce134c22784c902b216a404f91130c462884269844f099205642d491130c460b3c46784d3089e13240ac85a92226188c0a485a909a6444c2b38569089e0fb44e08b73011207d435880f708f20e044dc46b182de1a363468628813f079c269844f09920524167809f143e21f46d38a150b76030436983810c4e11e407b816a813f079c16784d30b52027c32586b11b5715a482f46b189a6113c26481491b562dc446689bf03ea405435886289b5736ac4638f2f10ed36ae269844f0992052483980f721021dc423c8489085a0e042f28dad20dd192e2b3901c813f079c826856916f20c2c269844f09923c341678b6d1b561224249908108e6013c1b783f501520774325823504ca0a5c04f8ab49b57233c0a484d31b5603dc3b880a9102541365bc81e7089e134c16784c902922db482684890926420407b88af20e705ac56ccad90c5141360f382cf119e134c22784c90292413480a89c0a0df0304564506989261274571505b8ac612b4811505383ea07cc46d43f789ae0fdc82d414b805216a42b3814b1e56417c26d815ea08303342c6503583ea07cc471466789b6199a819c25305fd40b61828301051608da6c4c1f51b1140a60fa88d899670fe40158fa5017608dc01480b901521a2c2e88cb28d633d2435882bf1fea14aa811c4d3089e11cc840836f009e0e5a311c3290c45407682f8cc98ace332280ac08902d9261e04489869b4f159c66485671b4d40060f7893e9c3340041fa802b003e00642538e18a003108482d4ff5870203dc23c4fe9855e0ccc17f4da783ce134c6d34fcd8956)))) (q (q (q (ReplayFast.packedGroup 6 0x16648c645c38ec21cbc7a9877b0952124c2dc86d10cc2170c42585b305961d422e1c5b10eda16cc3a884df0906170c24985b90db21aec7b883290ea53dc62f2856d0a893d4e254872f0ec237a624985b909263d4a425c5b30ea216c43b685c384121c62254c4a90eea16ac3bd44a9909612a42e18de90b661e4c2d88851103a43f4032806322923a040a18e70909712a42e1881d109637a42418f7117c3018c0308be09ee316c442885b322921e4a425c4a90b86207487e872f1096201a73bc381086e0faa6f4c4a90b862172425c5030d561a5484980fb037a1c2a2e1c5af0162017c00d80111cee170a41bcf710e7d12a6032806300c2000442581110b5616bc2d687970fde12a441190e910a61cfc10488371bd14636269918b9bce131a874c06500c6120c23f88530e7e0824740484b800201940318061103a1fac42590e91bc639c424084ab1ce943a6425873b21d21e4c89c885ca1d3082442885b110b9212e39d80010fd62074008801d21d2156c2b088511096080c0f9918b04120ba43c9518b80ca018c7148481095638b28c4c4811c593cfe26d8f3ea1d346243c9806300c2004400e855b0ac22144425820321d146262d9885ca06f126470f4e77837a043a6f2c06500c639c42418e7699eb018c030883d8b3e165c17147df99ea14f46884767806617a481b472f8e5e1d9c41e80010ac61f7a41bc47d1bc91d9e00087df0ac220dc7f38766a1fb0534403848b107942262a790b6882f137c20b4a1589aa28521f8c4db07e11e2e065878a9f53134c8444e738b5e0bb487e45ed80b217b2003c059000d19f629e867d006d28ae1e1803500d525de2d585df0526210a2bcc5b10af2178247dc39f1d811e4606c8fa88d171784146868b060603c40af478f91f61e443c789770bbe178c8158a25852646224bbc4e9149d23ee0e58a2b1ce6163c2d58a65144a25dc2dd86dd0ce63ec447d4a259b56289282ec4a706b5070e0e185ba9ecb15d482e4e738396135c51e850b0a2a173c5158e73231640ac18b85d90b562924532848f1ec939ce2e785150a1639cc3c8878f0bca06dc0e485750179462e2e785150a1639cc3c8878f2313067c8c3c1c9017939ce8c382851ce5461e2bb85e4a30b13ac815518386c6460614390b8a2ff0cc419780bc854b0234152517d81020214266517b9d9a120c7604ccf8b32166c07a40ad815a333a8bcc59f0b2e0b828bbc421089945d622784531ee945ce1898ecea2df45bc18991731d9d3a4628f8e90a2e713545ae50c9855243228b8c26704d20a8411e516f8b4e159c8b78aa119030c34640516f83162a82335c43b0cd54556040808306093a462b391549c6f45842c64d4b9d1a352c7184d71835a0c026b3cd671d2235c41228e429acf38dc12082471acd38de6aa82431c6d45b605080ad055945ae1408238a2cf19b41fa516181764582850c0a52141458e14c822c9f0f02dc7c3516181520ab28aec0a7017640ca8acc1a51ee938760138e1ca2af0fe428e836f0a71455600b802b0be1453e06f81169ddb0a9c1344417882e3bb28a5c28b0479451e1888ecea27f136c76746598cb20aea89dcd171d3a089473a51378ace169c896c30d1902062a09ac2df026a0b9a892c28f0431447e149857aa23710bc1d5511985ce0bc2887c0cd2191054e26a845702a63aa4886d06509993aa626a8ea909920fd40a981dca207054426450fb8002389439150e79232249424b8942a1bf246421d89429ccf00c40354e259cce33ac8a58e24845307bc11450c99f3e1632158c2b121910d0e03180b306853e7e05380a90af5399e7cf8e66a1930acc01650c5884a113285ec0010e4542de148821882f7136c22784cd02f64202858c43b0a0d416673a8e4d0446345a819c44d0b193e7e113822119e93cce406848b10453c062d082de8b87170c2e08123028d399e733914b1a0903ae15c837081d303a407585a29bfb06ec6fe4ea989aa131a6e7c43b1b9d2da64a1820916d10d0e03080b106860b726e7c385092e3b9a640c4d90ba90c9e0468264864b0c941934c1988aa0fd24c5cafd092a2d224c4c9890936123c4c54989932212544c44abf9b9e2b7424a8b02942b055426649ad99e2089471647c59e66395a3b8c1c503151ce619c85770bc11bb627585e48d170ce475482fe859f136c23a418b859e1a2c5b182cf03161a2c5b886ed09262cf2376c68b059e1ce45a8868b03160b3c5b88a150dda1f1239cc68b059e1ce45b942cf859e168485884db20b20b3c85889ad0ee240cc376c4db0b42055483584cd08561bb407b90f48ee3062c5bc818b16b642c426d82cf0b421dc24d6ca21059e42c42d08a0909b61dc60aa8c1920d51bb626d8770859f0b3c37687c516951bb6167873916d90b3e78082cf0f8a26ac71186ec859f06f416746e7866e16cc64042cf83160b3c0aa8b5a859f42dc0c5830d06020b3c18b8a0b135a2afc49d86e71f3d1f160aa82ce8dcf1a1450542cf861a0c042d4844f059e1b9c2ed87c48e7342c439c868b16c51ce6858868b061a1ce4786815516a11ce685b868b21622c6424c8ac916a21ce450a50b7a162062c3458b708ddb1bb450450b19e022c4c85890b713662cd40fa848f19f942de7808a10a163062c5b550338d0a33f2780cf0120523c040c58a1f137e2d1c0fa848b057619741c590faa053) (ReplayFast.packedGroup 6 0x26ba7e8c25703fd3f362d385a50b522c147d9cb011e0e169c2d4891b160207cc4f54fab8b4e16a4588891d03e627b27d3c0511f133f841014f719f0a062a7b5c3c5078e31fa7b4c0c514553cce2d28f329d87169c76189fa9d9b00947664f538b4a30cc63d8c850a7a2dd2799ca010b4a16a458280fb11613c660a6881c8d9701143654f018b4e16a43654ecd8b4e16a4009839a9d8703ec456486581f62192757c393171d39de2e58593015e45f427a46fd8b521fc437e80fb0ec13236240847f191908a67d582289ce306840cd8ef29c430ca428088431e9a0c248c14e0785fa1e0c6f94df7811a09a26f8c5a906263eca260c37b09820fea6f1c32906c533be67783bf1cb1361e00b8ff89ae310cc8c04cdb834e35c25fcc5a706e615ac77b405d80ae016402e8cda97d3113c157815b1c412f860da832d224e2e060e38f64942f16a426985d4937312f47e98f4c92af129c23d48bd8b9e174c1324485890a117a3c8c083051a1e42429c5991e012146146823c9097108c1d74837a2fe178a419d003105300640394823929623d40fa88e2901b07bc0f88a16900320044e281ef12e920060f981f112ad1fd602185e6822f00cc03540e381c6045a3f7c495079b16e47b4810487530f341d447d5805e01aa3e3c4211b211eee00a87ba8f8301ec03c8d4c8f7700a41cb40eb805600a407547af9ce20b1475742899102219410488bc83bf077c14482168f4f10a41ba83b08f43082c866853885970dbc832405b80b2016c16547998ad23fc23cbc4d109d213223c6c2910439139e2738d87098d1e1e0618d3500d91e162ce84c9099a0df4832468783360572323c6470d0d1dfe0cf8f888c0f015c303476d83c6086a38bc08300fe097c38b4767883644c23b1c0d500be06b47e8473f882a0dac1d2472b86aa1752172c4d305c91c462568f148e0f26e4281454584121512340c6950d011bd626a8ff68ddf439484946658ad23c9a1a2c31713710c7e061806c841b088c3b340b38ef602cc1068823028612241a285b90da61a54000831f0fdd0d162dc86d30cae018c02f87d5057607ac70382971c4a1cfa106c85d016612cc70640b3800202cc3f7820d00021fbc411872f00ca017c24985b90da61b6c34a86af10664204395880c816704e4059420d8ac62172059c0b3104601bc397820d092621747b681091e31083641180b5016213e4377820c8167208c07b806f0e5e006c0088f33101a043c849869b0d2a1b6c35580b30dde140a059c0b5016213e405987bb061a16e442e8f6b05da20cc1a2906b02aa168418045c381ee3e82106c06500c237dc76684811d8501be2cc85c300de0fc42e185ab0e5e3ccc106406f80de3c622e1c06f1e3208342e1859909120e8c0a645c380de3c641068599103a12241d190fc841b01bc05880a3041a170c08886650dea073a378c59b0b321bc237ac59b0b3220bc3da86f182aa41ac186904a8ccb08342e1811110b9170e10685c3103a16ac41145c38b86083442e85b300de16c4428859905e21e4c41784df016602c4032806300c21bc46f88e71058a19941a0906b1e311bc60318061090645246f146ef80ca018476084831be9170e2d585af0b5a1e5c00087ef0966214c031806121d220da106c06f0dde1d5c2e184df0b321f1c3df90f501ee1bc410687c08de303ec37a906b0f311bbe37886ef0e0e16e436e86730da6195c2db806f057607ac17887108e57117c73b85068e23018c02f834f052e389439547078b6620ca378c06f0de2135478c46f18b86166426f918a8ddf170c26f872f0b3216f436986db0dba189c34a86af0ce61d8c1a683170ea641ac37785070cfa05240b6918b09a61d7c34fc40308bd19f62cd85990992174c180466580ca01846f784831d5d17ce71287248b87387c39744db82aa0c341804487883a074433e406f890e01ba254c0010fb5121e2e184a90e5e124c24343a389b6415a037c06f0e5e387c254427b9b56062a037c5c30e5e12a4037827b090e16c424985b90da6195c26f83a310521ebc2d885990be641ac26987071002155e07d82bc874716cc24985b90db21aec369848309be155c1d187a70eda1e821d1c0010b3202c400d8ef30746057c3ee87f50c6f136c0848fcc87470ca42f2856d0b6616c42f984d3074615122f9c5992315155e34a8493212603ec2ab85990f0e1bc4835877e8aaf116c03280630be6155c10481431d01155e22d85568be737941048557837a0152243c0010fb615843948fe7103109ee41187bb09521cbc24980010fde20cc26f85c30b3241ac388827b21e90c86269911284f703dc07d820d101901be2e1872f095216dc037827b092600043f7832105d216d439f8cfd03e6155c426432184f612a439784930b721b4c34a806f00021fbc2e180611bea0c7e255872f101a424c07d81bd0e2109ee0378822841b12ac840406f895216c42d9806f0f0a456c2f982ca80df16cc2d885c30e5e12a424984e300de1e342dc90d30da61b4432b866105960d2413d806100be2e0415d8321044607447d3866480df1cbc27184a90926170c1a4806100be16e436886610d3e121c1cf831f0596434c104820d170243d419080310cca17e4037431f892616e4368869f090e1b4c32b834917c2018429e831f0bb22fe218fc06100be2fa45c082bb063e088c31b820e8edb)) (q (ReplayFast.packedGroup 6 0x84e02585a70b52084a21ac257049e303461382790c76306c1de840f086e17ac03d807f0542305c01a83fd183a379c21a842b217110d62c785df184a1c9c60a86e90efe027c21a472780ae06647be463b84ae18e614b8f328bd7095c14b80c51e6517a61c98c168ae30ecc8c18c7f077a4602214c5a70b5209f6028839a842f013c087421386de0e6a08fc3fd1839047683283fd176d04661dc8c871d4604062008c9081db169c2d480171fc103762d385cd055215a47e38fc900fe435a01bc0dd027200da06ec03702320a9c15485a709ca304401980dd003600847e3840b020204ec0e78c6d01cb13f42228b3b18d1037605c803701ca039c5ff85a709ca304408c801b0042009c15086e9013b2f942c7859505c2317410b8c2d0446074431c4037823a03b409780dd0b4e139408c80ed003600847e3811f0bf600a400a85a9006e307c5e38bdd006202741d983d700d6306c2fa861504ba3094215839b183a0ff460b409d8816169c2d285a90732305c1e18213145500de2ca859301ea0a9c06e85a7023203b4150801b00423f1c08f85fb0052005401385a904fa00dc1cc809c842717fc348863b0969027620585a70b4a0a5c2c185650bd202742fa8117001628ac1de8c330a9a31ea04ec5a50b4e159429d840b0c2a19d410985eb013a10a42a68c3707fa30ca04ec53b0b22163c77182c3022a02742b845eb8a7632146208e830a9a323a109cf8d0c2a088c81e8213225e450c1618c792132312a2f4c53b17ee2fac5f18a2b0a9a17d45ef8f8d044644ba01bc1190066102c06e8029002a009c2d385a905420a5c11f83b307ae01ac2fa85f70c2a3e341cd85830ab6086401b8bf717da2f7c29e8be2806f00dc61a8c3304ba0ff461f842b186d00de2f5803300ae16a411181d103ee00dc63d838b07061c9c007403784ba00dc6428ca507fa10ac64b427d823200cc06e80ed0542006c0108fc7023e17ec0148015004e2fc44fe85f50c2a09f41eb8c8704ba3274215855b1922086403e836b0bd230e213ec40b00ae169c2d285a9073231fc2c18565193e14ec7418c87085210bc2a68c91193a30e40cb827d1c2127f608c8029002a169c2d285a9022e002c1d98c39073215942a68c7f0772321a2fdc0c5028631a208fc5a50b52110c22284b481db03b408c80670b4e139406e82a7184200cc3fc82c3023e051c5f9809b022a3c8c2fd89fd00d603142c58c9893fb046401480150b4e16a41d983990b16320c1e18c9881370b0c04e809b032a450463b82d118751fe62d287f881db046400d802105520a8415380ed13fa02f408ec5950b2604740cd80f493fb16942d48443088a20e2076c4890b4e139400d80210b9608fc4fe84fd0a3242e4217842b081603b40968b65178e2f5c0198b3a96cb00c44b08b3b190e12045f84b3b818a4092076c48900ce169c27280dd004e051c08f80ed042e2ffc6348c1118c6319c6168079018a0f1c1b5820c93fb16942d488390766169c27285950b2627f407a812d18221ae45e649fd9026059c0ba86c5173e2e9c35cca0f12c104662d384e5002a009c15482a1023201cc1d985830d72156c1f4903f043204fc09589fc941f16942d48a0f1676122c24989f29677283c2d2918f1f55283e2d385a5141e3eac2478b6503e6250a507c5a70b4a16a42458493141d27f62d38c1118be31cc6368be518c630b41b384810a7a121c4fe81f316750e9e21883b0823304642c58b94823316a42d38feb1d0e0a9c15482a1171e10dc8c9811f16fe006c01080270b1e16542c18b9d082604642ad821905ce0b8c374814302720fac5cb8b7d085e258423f8b9a823310dc8c9811f16fe0b0c06e85a70b4a159429d919517220d9c1d3867b1e46100c7c7811904ba2dec5c18481173605d4409850f172d465608f801b0042172c2c785950b4a16a42a682e705c61ba40a1842f172e146441c4e87854e00548c9811f0052169c2c785950b4a16a41d983990aca2e3c1da83c117222e5c2a68e86a32716941788b8aa32304f45c5518f891e284a8c6c39318fd1f2e01580190f95462e1c98bb29e03012c78051838b4e16a41c95181976631ec75183ff18f9456e06281171456305a2b7c2790add195632a8007001b00341d251558a2a1b228a4c0f102b923a64748d9b121d44c606987fb808a01ca3f9c7f3091e126440b47f38fe6124c3fd4171811203ec0b85119891e1182181c0850106020418183070ba6168426644a389ae128c83a501180fe020c80845ed84ee17b2874c2450486365a656c0af0156438c25284f4994f020c04082af1e5518fe31f90e9194e090465650e98486091467450e589a21332869c08301020cdc68c50578f6633fe04180811955339e041808106160c0a655c309060518fe6558ce7048e33fa15fc63f057d414e015802905713fde2b48ff6a0970c2c825823515e1412e016815b209903e607c82bc9fa3169c7e850038b2a17348aa87b29f9b0ef46444be397c62fb45f580c51d0525867e68961200316945a3496188ba25842d380c116653fe62628f1a9fe303140618c549f67163c2ca85a50dd20d847e2911897c72fc42c58be29e67307c2c58c0e8427074411182129d8716942d48838941f2c6c0f9892492c306fc799896108ba03047614961837e3ccc2d385a91f6523be4778a0f03e225827e9d0532002) (ReplayFast.packedGroup 6 0x8620e9c0d503a50d9606a8832823b0db408e431f88563fe213cc4250a1a13d213bd13304a60c1a13ac225063d001e00383a484af0ed4806420f858a083a127d0cb047908be1e8884a83cf06a409141d387aa20a478541af80be034c05e418d818a01b20c2cf5d00e5060e21584c0823b0f3c12d411b88ea0e8c8464101817a3d94304902a81db03b469483bd1dcd03b61da83b91a65039660f8c1708062e9a06ecaaf112e03ec4f1409d89aa440a04dcd3b1b85011e0238dcd080234fa023c40307fa34f201bc0371c5e09c4719403784da09dc71d400b8016011c04d8139028604b45be8b9716fe2584240847f17222e6c03280368137002c5c58047854e011c04d81410ff1026e15385a5008e0bc40958be5026e2f3402f8961090211fc6318c71006f068401b4047827e011c045c14118d9011e09b8bcd00be2584095858f0b2a2f94170848108fe067c6318c71006f10bc06e400f886242242a7802b0761002e15385a5008e0bc4161800b049e01fc04580370b96163c2ca82a9054208fc09c8143025a003c27e81b7037e02740728f2b01da0b9c7e2840b088a14642178b6517e6026c63b8c9901be0314624807b0bd903b627e858f0b520b443bf80ed00aa461437440ed8066088c61d858b0b0630e46208413167503962e585950b9a16a42c9868702be0bfc27382d11f66019402a86fd04462f7c61a8481187502762e585950b9a164c5ec8bcb178602745e2868702be0bfc27382d11f662f24032822317a61204394409d83a60b0c7c786170c3a3e747c0822f01c9003e02385a5054e04b40a1813905e20b0c005824f011608fc0078bd917962f0c50781d3013a059c0ba8619178903965e782d11f962f2204ec46f031a067c08d8bcf0c2e3e74117400f808e1694153812d02860bc4161800b049e022c0198057047e1ae46248bf300f6074c06f809b022a185c7ce800f013a11bc0cf822f18ed02761b285a70b52023c1cd8c8306ce0da46448ea31925013e7e68c98808f16a401b800b008e093c03f808b0b2a0aa415082a7047e31140e98bcd009e059c0ba81bf035e3cac5ff86b901c231b4097809d18ba08bc3129016813b2f945ff8c450b1e16541a0901305860b8c7c780631f8a18747b2840b0d4615bc639404f801601fc045803305520a84153804f025e3f8c0ce8c6d081603940e7404f8b5200dc0058047049e311403f808b00ce0aa415082a7028e013c28b81cf1026067c5ff809d002e3e0a027cbcd17ca019c0a381d300f6015c11f8c690bf6013c0e7818d0342067c6388c5d082209dc321822e809f015c2878c71082203b42fa804e81db31c40cb80df00f61854301914f04ba09dc13a82791bca318c62e8c7308621ba2023c183008d013e2d385a9022e28ac1d9839318bd002e045803303d600dc2e682a9054e15a4133800b009e031403585f50c2a04045d7814302722e7c5dd8961141e06fc2d282f1058604b40768ba31f1e2e92080c04f001600dc11f86c508060ffc08e82a70552002c11f86c5009e022c20185690b9a07ac1338037030a04e4005823f0d8a059c02783ff080600dc2e585a90b262f440808bd4830b059c0b485a70b52050c09680ed180230245ed839312c212041e78c0281db020c85f819b102603b40af411d82ce172c2d4859318be319c080c36f03cd013e00580370b5208fc08e8185021e006402783f90b9616a42c9858b03ce04020c2c1670d8a0fe208ec11d0b162f5a08ec00b0ad2173404581eb04ce00dc15482a7047e162c0418bb90d8a059c0b48c07217e066c0af881318d203b62e5858f0b2a16942c982f1028604b417384e71f89002e04585a70b4a16a41d9858b0b06159429d80ed1772327c0058c390a9a046664383b92319002e05f800a81db16942d383b30aca160c04580c5077a03b41de83c30766169c2d483ff072631f47908c7a81db14ec5e08bb50a9a2ea4005c223001618d4897408b8116046421b80ed078615c2076c119011603b412687cb030a169c2d4827d018a015c5d983fd14562edc2fa85ff0d22084c33b8bab00f62f0408e8ea3082609e45df8bb50882180c1b384e30749084e21683f4830b046404580ed049a1f2c01b85cb0b52164c11f842907fe100c1098c7c8233022c076824d0f96169c2d4827d0b4e03b486a808b054204641b58257177216145e0841f083a2efc0c2904484af04641b582a7006e03b4045824d0f9608fc362816704ae04042c287890832325c20f8c94883310642008c848203040463f41198116162c2b8811917710dae04583f9017e022c1b583f98b162ee21b5c08b01da09343e58037047e095c1b5840118fe311c2c28c85005e01ac2fa86750add0dae2c58c9084af172c2d485930427079c0b386c483cf0fd483283f90172079c08fc15d099103b631c808b174e00bc07680bf054e01ac2ff8691047e1b140b385a70b520aa41ff8403183a305c1b7811f0736306c027840f178e11040b484fd10262fea08fc3cf230503b62d385a9052e0ecc79983c30bd1022e045863b04ae169c2d480ed011e2a8c08f40ed811618ec12b80ed0096047e60b8ea3023d03b61548f828117160c0454047808e043a045c63b04ae306c1de85eb049e303415482a1086a084c60e836b0b4e16a41c980ed1bf6156c0ba818304322fec5e38c0b00620384035808b0bed))) (q (q (ReplayFast.packedGroup 6 0x6fc00d401f803e018402f81470fa703dc1a18e0b1f421d6a00fc0010686382c05880a3003e004400e84890fa6129c39781cf0fba113c70f84df1d511f4e1a18e0b091216e4369869508be21ba3d7c7d300ca018c3d782c5090239d23e9c0610fa637bc2408eb08faf199c0e747258e524464392457d8afa126c24a87f08afb1f6c24787d68687018c030857d07e633d47cc83431e2a12cc2be806100c60fcc67a8f9900021e723dfc7bf1c8d15f62b1857d1c191f4e032806300c21f4a616c5ad0b8d3076031805f21f515f678a85ab0b4a02c40518011003a157c258811109be182425e85830afa073c1018373225a0c3413447d38f5e37e23e6c06300be38923dfc53d1ca11d5e26b85188e431efc60e87d30ac21c843ab87cd1f45309e1138cfa983b158c3df463986120ca480e86388537017c14d41e78516079a604ce390b8a390a603c15b0629300e06881410ff611ea477cfd311dd2f4e75c8d7b08063b22572c08115c9195605080728ca709046a9400980862f4c03980a7218e075c32940078caa00240034c0180ee01f46a74bfb86160bfa5fbc56104052f8e03d807700fa35925e9c56117a52f7e2d18bdb88ae115401646339a8e18cc6a484031c1124ae247849912552f660cf81ce97ab010c1014bd380863f7a44bc5e3112e14625e7c35d042e14e25e5c3890d321a9c34186bb0a560f2c111854297930bb42d78e0080930124101442988961632183c429060d2f160ad845701e91b5e04186d681c711fc0714bc1834a0be48a44bbf83e614aa5dbc329176b0c2417f48f7813e17aa1a5c34b11ee07c40f9896a9753125424d8990973f10cc2c64b83a1d22e825b2c5e11ae2178a136c07b04da3e6a557c07b00ee358a340c38b1a1a37421e4c48d1e6e1a041e446698cd20d32554c1a702c12a8e2f186af1457137c2814a2581a23f6250fce4d1d3a088473a4a1b844a187250ac26f018e3da41128d348037004400d805f1429276e2db82f0851f104c14783f29123276c44880fb14fd2856087814694233cd410b477f8b3e1dfa4ffd1491e8605724fec5d30ba21e1429c488f911e184a4f8c0fb1b39223e44780fb14f5271e88b84c6849f0f9c2c64149829241c20f3c59b0b2a168412740ef81de079a085c1630999040e081810b00591f1e26987c6912f036444b44e789a2139a0a9c02702a50a9618882a48fab02dc4e344a589ae12923b7c5910edd185e02f861684af103c12b420184a208020c2c0d3030902fe05f87d48f330a9c3cc4967815639da3b3c47d0ecd1f062b489668bd7134c830417382e617aa0d1c0770f8105960d1816493cb033c6fd468b86721a2a4f0c56922e117c62b385f082a700540a949c7865e422a4b3c30f1dd923ce1848f0c90fb1354697481383fe080c0ec88bc831f032c6fd40e3831e038a305c1a521510fce2cc83f287f3066430540ed87f203b41df83bb076e349a1fcc3f910260f141e08d2a90273b7c1e38d2287f30fe477046f78dee3afa3b7c5970b3e17a234fc28f043919f62df86d30d6e43d47fa85268c2728844ec881314221dbc4f0863b143e27fc2498e1f09be16e436d86af0a0e282436986950c4e027c30981c310fa0c5c2f185990cfa131c0a484d302da1a7c4f846a9895641d2325c64b154909ee26a827a8c7727fc3b789e110262844479856313ca42c435486b30ce60d3418b8a210cc63d3450d856d073e18ea48bc5691be124561cf82090a8523ce4ff88131422124448a47738b4216646d384c30a8d1dbe3b7891713fd1dbe510876f143e204c50881bd10fa1dcc8849111138e286c2dc86d30db21b6c35d86af0a0e10dc4fe89671f0a15b42a088f293fb189c4ec8ef3029240523b9c76f143e204c50884df1c3d1dbe4ec876f0ee60bbc7108a2093c713bc8154917902628442498491143e24562b189e48c6f113c31b4545873e1512252c4a508e91f1e7d487c720c110e62d38438912f109c0fb48138ede1dcc4098a21112e287c69c8843144a12f244bc9171026288444b89e5039624544f0851913fe12542c08dad0bc9245e244889713ca12c42538a1f13fe27c48338dc6922b13445044897895e111c409851909ae27c42b18a1f0ac23ba2419c5a9212120a619e9126902728842748a0887f30fe47784205809a0812205c30f08151fe603b8057017e3e4a290c52104791f2e134825f061621423c4d05306f11dfe17082e3051e078a393c28f043d19a633482c68c730ca431c8da6845718f411546fd8612378a352ce6b076e39a2351c1f50d6e14a233ac4930b71190e2a5878c8c771a9429f463986c635c42f0416382ba058c0d384c68c6b349c1ff8d248c67351c6ff4087810e090c6a54625851e406a30ec9150c3a0e1448b461d8716245230cc0cb012d185e06891048c132aa42f145fb87a63ff21b6c30f06d917b6073815e8bd7039c0cd815e8bd30de41d6457189a62d722b7c42d2251153e0f99164898316c42d5856488df13cc0d68662886b2814476853312bd10a666582fe883317441b144138b321684170440b854e0d8a1fcc0ed078634b21eac311061205721d2d185230d0dae157830d06d50e8e24790f886d741ac1b58a1486db15a450b436b99b6416a1b4c1ad09f10a4e2cf859705bd07de14990ba83a3177488f418d84460744019818d03ee18cc2fe41e383c6) (ReplayFast.packedGroup 6 0x13a476541fd89d21e5c60c84ca82eb0e848208096822340e426540fd847a214414585e081630bb478a405580aa2bf2030c0fb179e2e8202fc48f15cd01565378ae9016201842d28add00aa210c26f84e915de09ec663889b01fa18ea02ac05f154e0c5c02a8a6f15d201842d2827b113602c456e89f10c75015603085ab15d213a403780010fd201842d58ae909a2015207ec0fb1ead01860588afb157e03f457484e909be018457d40fd95f602c456e8ae914de16f4369869508be11841c58af50ace21f444d80fb0c2502d656f838b15ed02ce1869078816302c4574844f20ba4204256848914de2bec5718aef0cea1b6c357850309be23da058cae909a6113c07b80b1095a11cc1c08613057a196c35385270abe2bd2058cae90162134c27484a70f8e1462058c0f70c262bec5778ae3092643d2037c4e90bbd018e6e88ded21f1017e02f806309d22ba2032c6c90b19018e0008a6f065233fc03182ef1c41018e57d805f09be018657790691c3d017e5748a6f1de605640008a6f0652179467f8b8080ab12c444b401b80021b94835823517b5004631a8cb08003006c00882ef0036004407e811109be01bc05980010b8e210c19484b30f3900761b384868023006c0de801d01fa1cbc0088729092616e4369865700aa03dc15e871880ab007407e872f00221ca424985b90da61a5402f80550e49017e85e84ab00c2017c07e8147016601bc0fe401d8e7600460088e0b01fa0074008801b0e5e018c87e80010cea21bc36986951dba1182031c0110951007600884a901fa1cbc00886750da6195c00084930eb601bc05981050e8a007415e80f7028607f200ec01b002233f40f582a7183900460ba80fd0e5e006c03780110166007426984d5087e018c2dc86db0d5e0d5c38340638eea201c65d870a803b03f4059801100de05d400e80b50162019402f84ab03fa13d42388528803b006c0ba80fd037a1372008c17501fa006c0599139002220743c98775003a10fc269882e803b006c0de80630e1612ac65d8806802302cc037872f053616e436d86af0036004400e850309be178c1ac8bf70f990a6e397848909260a6c2e1876082eb03f4008801d02ea158410185f70f9905d60ba80fd00de02cc255813903fb006c05a80b103f914a673783ea83fb42041ab915282eb006c0ba835703f905d60ba801b0f9a0d640fec0fd03fa10fc397806f0166178c26f85290be6387c40e45f780360d642c1858906be163c2f080b28be7387c40387750afb03ec67245298e1640dc37d445b84422e1a21fd0fd1e310d0e21f860483fb06f400d4175802200740fe801b061e004400e90430e3905366d18cc10446365a031c01b00c6018402f913b1bea0d643d740fd8396006a070c4d320f500ee1118de0803f0c3475d401b81c2006c00f82ed0fce12bc0598dcb0f6a007c01d87e7095e02cc6e587ab0fce12ac257872f01fa40a43af40fd803e1f9c25780b31b963f9c38f40e1803e038407e80b31b961c7a07ec0e10036007c176873b00761ccc2dd86d30d6e1f9c032805f088e0fac1c0852681c303f400d801f05da207407e803b103203f43b080e1029903f607e872f003a004400d801f0076080c176806300be0d0c3ba867509261b74339845b02ea26b222dc34f0e4105d6031805f02e90d0e00f80fd0166372c01d814d0f5505d6113822119f5053600f801b0166372c17681f30a521a9c36c85bb0f6903f600d801f05da0384334885c81c31f9c032805f088e0fac1c0801b003e06fc09c803b0e4216ec36986dd0d6e19cc1a6831701c221345df877a81c316ec369806300c216cc2f182e70a16168423a86130cae1adc5df82bd0e0603ec3fe403b8ac21f9a00fc03b0002007c3f587810eb60004008801d0fb644f400d85c500021c8c032806300c2157c2ac87e30fca07cc1048e2923123762051c3e50b1900ee7f2801a803f276c00dc01b0e4200ec070801f0ebe1cbc3f886750dba19cc0a6806300be0d3c14b8cfd03d617ca00fc01f0162028c255829b0212073a070c03b01c203f43b040e1803e12bc01d81750686116c07087511b961d4a070c72101c21eba22dc06117cd0d0e3bd8175807603f600f84af0b860a6a070c317038500ee00d801f0686018440384ab05361dd440e803b0cd21e4c07083170f5e2f9a070c0f71b3a1c8201dc34310b9006e1a1801b0eea00ec397845b003e12bc3e9403b8076006c3b0403b893216e4369869508c2117c01d86db0d5e13f400d80b10146018481b85070afa3da42fb8611039e059c20180fd01be03846a281751ba5006e00f83430e42018402f801b01ee1f5c397806f028e122405987dd09be19642dc86dd0ce63d041a646598686007c00d87d701661964334cdcb0f6919663908343003e006c3eb805f00c203dc397814709121f7440e857d09be02cc03787930bc60c5c334915f0cb11f76031805f0a061aac35986570ce60d3c14b9037057607ac712873a8faf03dc257829a8afb0194030805f19ae120c688401b88b6007c1a1857d003622fc39787d380c2310200dc343003e15f422d8061103a006c0df90fd18dd15f6244906d103a12bc672872e803f007c1a18e0b0e4215f43ad85bd0dba19cc67e834f03d60a5c60e401f803e0e0400087d30536129c3eb844f0fb93116253908e8faf02c405187d69883)) (q (ReplayFast.packedGroup 6 0xc6c2dd86d30d6e03e202dc05b00360c642dd86d30cae184c36d86af0686155c589856102250d0e450884911490c663098fa303d616ec3698657057a03dc02d856b0632169c36d86af02262d2c5ed8a90863312ac1c781ed8a72167423b4113a0d242c402a40f98a4e2d4202dc01b093200e62dd86d30cae184c15e8fa300721b44330805b0dba19cc36d86af0d6e07b418c80f90aae200c5898b1902262c0a18cc8a1114507b62dd86d30cae184c15e80f70db61abc35b849b03da03848408381091212ac293805521622d8a0f6c5bb0da6195c07c82bd1f4600e4368866100b61b7433986db0d5e1adc5968b4b16a220ac089c49302260d34281852703da141c18c84e107060d0a24dc8c71172126c29344998a3616ec36d86af0db21aec5618499156a124c2b08553154e24445668f510a8a082426f856d138e3d9c56944998932146e00d88950c263e8407b80fb157a43fc556449995922ad456184930b721b4c32b86b720522ab430982bd0a4e2af407b849a831b0e1402a401b837e201400d856b0b761b4c34a818d166a123c22f83810c263e8c0f58b4b152214e426a81550f0906362b585a70a4a16ec3698695047e16dc24c86131f46117c0f58381070a14e402a859d0b2e146c3b682f1185e31bc1f283e918d606345c648498b761b4c34a845f070a0e8e2b08054803716ec3698695100a006c59a83a316c5006e2dd86db0d5e1b4c34a84992052212459e909301ee2a5c00d8b50900b245c5898b030c26124c40285bb0db61abc3698657057a03dc585801b14f52f7e2478f3c93f3020c03f826693db15a487849eba02214a46fb80bc894741442f241e78b3621440f385e086b716dc2b0883882d7154c2da41498a0605240b5431b89460bc41ad42c993f227ac24989ec82270c6c08982c889370e0407044538936168a1adc4d71806129c1ad814708a606dc0914bdb89a636aa5e2c44f221a0b925e0c90b020a26025dfcb1912462e060f982ba858f0aec7758221058d2d96282878d0b192cce282821d0f1a4572577c22515dd25666cd88e903e225624dcce93152d228e4dc88c682af00840ab47cd866a1f323afc3290ebd126e2cd849a82a700a40a942d980f230020f3c2f703cd03be16c80ee8d1702dc3454087852e021a08dd1750235032e0658bf88e33339c38c419b833612a2450c8a3093222824dccf3d114920de8368b0a8217042c1fa80b9211a20da24dc5a113721e5a02fc05f092a126c5834af7964a123c5a445f386760ce42f940b3836e02f200dc4d50166023c28184df00351e3e3c78a66947300a41fa486595ee219451c4af78932124c51b49f9893227e2578cb1916c633144634aef84de1e1a574c59d0b3e165c07a81ab0352178a522c4991f7121962478a448dcb05642664635861e15a4432879882af0c2c01480150dca18d4119815701792b965998e0489db13b42f24ae3964a12645b642b7856e2f121fcc41f07f1233e26888ce95af21941304a6f81f63d8a467c597119d27c6065826493b7042c84049b989d226e24e3d0d1058d26e65e085e28e53069c39449ad819e0992495c0fb174124761b181b5090d239619e85b30eb60e92467c59d09d2271c03748ab874e402c2ef47e5819a406216fc5b305d20b7a19ec33d0aee449a1a8c92b0fc90cae1a885d482430ba4195812105b9228e45588a2917f12fc4674897a0ca027a437d0a11ebd21967ea826490bb02a405c81ce8eb716cc19f875a868b140c1a2834c909b13442ea44138826078a2bdc0b90af520de172842b021520be432891c8217113c26980e78216039c266481d8d0a23b240cc33f067a1fc2403c5a90b451ff62d4844f0b451fc6221844901791fae26385cb0b451f9e7eb82de8fcb246c249891c8fc70a2c290433386660cd405e47dd89f2069c266404984c201241324205889e08123edd109086615523ebc1c903ed007e19b801e840b16a4102405f80be2b823e9cf1b1b4d1f3615781ab034e09dc17347c79b6a0b9a3dac4f11086069417247af89ea18223d5c329061216cc88485551c0e42523cec5a91e7d1e4e48b818a8f23198c2b2478188e611d23bdce1906811dd60538f128383129c0e741b1838206c478d800102aa32aa3b0c3590e3d0ffe3b0877507fe0ff46b947759d6a100c6bb4011802234c41fe840319691d866bc8ec708023ada3afc7b30cd11d6e27685e2872f3d842f140eb81d60e5a3a9c2b105c51d460e686588e8b13bc2f246ed85560a8c0dc86590dda02f2399c32919fe070439981b10de21cee32c85e08e670ca467f81c10362196487b85e5084a3dc221fc329087e369a397c5e10b362eda394c78302be0adc6f946d783e214cc14c88e48003000436b472580022b92391c00117bd1c860008bda8c73000431c471f80022d92081c00102051c760008e208c17000430543a580020e920fbc00103ed040600081008e330004825470b8002418a383c00117c11c0e00088368df700044dc46e980021e42372c00115e119a6000917e8cb300047b2463b800237f2192c00106490ac600082b0856b000415a463580024132308c0012209181600090b88bef000485445f3800242ba2dec0010dd114a60008fc68953000482341b3800206ca243c0011e8d02f600080bc805b0004016447380023bfa21fcad70bc10a6e3538dd0846b) (ReplayFast.packedGroup 6 0x7b608d8894830f0ba4084c1ed02120c842b585a71e4e061c3e043438e6645ba11cc7d504710c861a1832103da0d6e0c58a8c868707b426a914702110c860df81ed8036158419081ed0b6e072c41c432180360d0c3e082630aa607b41908e9104360a9c24e89228687184c0f683210b721b4c32b8999020a248a190c61303da2c642a98e910436006c19085b90da6195c2ab856110d216dc1a182a70f8200fc25a875a86870f342dc86d30cae155c438834310e50c861ad81ed8ac20c842b5801b0f8223dc244818f0d8e07b247bc01b06421e640ef87c1007e240c153849d9c4a050c3ad43219632240c47b832109122b4c49c4321963223dc00d85670b4e015424e832091ef01544d389b30b7e1b6c3578f5109be269c4c088f7135526ce58c89b2934f240c1e68612864327541908a02927341a47d080f72102269a481c5530c26159c7d080f71206420449c490381ee242402a85bb0db21a0c58c801b0b4e240a484c0e11271240e1c0846d2226240c4848aa512092c660e5801a8ea3393468b82271d3906e60dc8750953b01545cc8c8b077a326a539ca8914e60e7c54e4b158ba609a2588c1a701792b4e0f78fa2959b117c493419d828e06740914ac381a21fea55ec3e109691f1e3e39132933b2ac47d8899c954f025c7cf81749523433c7124a878b0203b238bc07f0eb61c5a533c70b0e451c5e6b3871688e7168c0f4847294c31b3c45e40a381461592213c427084a1792471c86b0112238a2bfc4870afe1d1252dc1d519ee088468344a39e62128a52bcc591732089461e4a4f870a0e7c6be4a3d952629f42458a8693d715a44f54a398ae6156c8194a31a19603f22bcc32f0af10a2e2b480a705420a2c56b49c79c062c6a3f8c32f06621fc47c249b99b762c4a4dacb4716d6122c59148c1a0da29ea1a8c351128624c4245892481b7036c22648a79182229c24588b08e4f0ebc1bf45d181ce0fd483280b9211a132205ac8a30169087e2e889fd0a72020438540f9843e1c9c07c49a394721a1a103cf09040e178204ec4f1013926365c18d94902f125424e8816929f408c4ed45ed860a253c2f64985816e08dc4a7c2ff034a0c1245cc0bb043d21064a788b91081253e7688d1d077e3b5245cc3c5076e347a457ce9b115e3b4c1dd8ed0915f0edc1e08ed683bb0de40ee90a686ff16642cb837e89c3168427048a5870e28ea451c387070a2c6a420cd2107723b623f9c7f3101621042458820912b41dc26448858ace14e243bc3851621026e29b8564808f011c04d8dc0909332f41108cbe873300a41cc48458ace147c29c47698a0e1da240dcf7b219a0d8a22ec81b08b920167408e7d076a3a123c7c01907591da676091691a2d1d6e3ad876919e20894721475b9cda309c71646f799e239841de8e5a8da30e4c07646a987261262034c26f00d119f672383bd1c9519d619781008cc30f141df8eb28c7b18f467c83bb19ed18f61df83c71cfd01a60618225000b0a7c00280688c6f2afc5a38b23091a2bea2a2c24d1629146e4cd8dcf13691426018802f1741126637b8499210a3452283c5071a2a0eec6884507877e3fea270c59f06fd126e80490b50979117622e8eb8893321141da8d0e88bb345c1dc8ec087930e247728cd8870718f4116431b870a0f220fec4d5087104361c8810d01c104463ad85b309a208d4274806f022210b41fa81fd0052057218cc5b300dd044e2278bc506de133200dc1130632006c084888514ae184c6628a3d063629221a1c49d21623ce4781431b892619d452786d30db6134c22786270d5e052485880f70d5228c218cc01b14b6184c52b9029147a29242498a4f09a6113c33e411380361e3a084c1bf0036292452b84930b721b4c34a8113146204246e38a3c8213006c52481131462295c08484930b721b6c35786d90d063d4426f8a4f14ce03848888381154a2982089c01b022628f431b8a4e8227006c52b90290ac2296a07cc2910bc100e64cc89a31b8e263200dc6131f46006c0f78fa1063200e443480fb124500e63098fa101ee03e4089401b8c26006c7d080f70632044c01c85b710ee03ec18d8998863306fc089c1130036184c2dd86d30cae2f02089c01b0072184c2dd8fa101ee1b4c32b818b0db61abc089810506320d0c00d80390c2616ec36986571f4203dc36d86af0226041443443438aae248a18cc5bb0da6195c309801b00723e8407b86db0d5e062c08981051272184c00d8fa101ee00e42dd86d30cae1b6c357818b0226041426980e10d520e0402a85bb0db21a0c01c8553129e2504552892e822726cc43b89ab198a266426986a9022500e62dd86d30cae006c3098fa101ee00e40df8319118e155c58c90ff16a10c667d080f70b761b4c32b8f2f10ee155c4cc90ff135500e600d861306320d0c0c58038868716ec36986571372260218ccac900362614163cf2f0c25016e5c08868803712642dd86d10cc21b6435d86d30cae006c2db86131f460af40f5805b06320d0c2d383830aae3a442a982f11246086c58f82c704120c5c2b0888f164a2b746d58b03157e151473a856d0a1217921c1c01b06320d0c2dd86d30d2a22942b0889b1b8e22ba1a1c5bb0da6195c30982bd0d6e0d0c2ab8bbe8687228c46388a508ba149a18cc05b0b761b4c32b8613057a03dc07cc5b7094e135c87f847b0702))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51a214d0b7219a16321fcc1c702b10f2e05b857a874b0cdc307436b85e206721a2ca45137104260848c88864300ac6854233837a08ca17ac1ff01450b7e6da8146855716dc2b2427f83e621a211ac62102a108ce0a881eb1e0d0546060803902a2184c7d080f7046616ec36d86af16c62bc45a88493216242042558af4846700e40608b3c843f050c5d84151843e030401c8b7316a216cc0608039046a08cc0a889d6818309fc06083810c263f9c7d080f7121109fe3098fe701820e2c49142338b52113c4678452843f028c00d4215870e2b6a0f3c2631bf60faa0f2c1e503cd07f62698bc4836310cc0d841e9836e0e920aec27f07f10566153863482a70cb416f414f8f562b4200fc01f06d504261dc8c82814706f4084814f0f82028c88487db067a1cca051c14f02121e643e080a302a6242a051c15d1fce053c08487990f82098c0a980a310a2005c0e38f82814716dc01c81590f32077c3e081531f0a033c2fd81fd21ba3e142db81590f32077c1538569014615943ad87f115ca07a42f241fd8cc61f8c6f541e986da3c720aec14f02121f043cc85b7007205640ae815313a627541b69029139d05760a989d682b343740dc90dd054e15a47c28429088a111c334879082a70ca41198e71095215d42138f84821304243098fe71e5e2382084c0390396053c08489070072275c569897e821323cc3098b5102a604244a441538b520ca467f830902b2134c50b857f083204e40a1908082132b942dc86d30cae0f340844151911a29dc6668a82829f053c5108fe712a5053e01c8b7282432e5c62b82271841044e66d84f882230c8c0ae410d871614b2084c99512c6155c43a4107870e21da065d0531b89017e188915080a70c4c0fe40398aa61584084811100be00e42b380530626245c0fe91731d22032c29c859d0b3e14748088313029e2784047818103123f7401640cb922e3a4418981fd029e032c4f040019e520002029c05300be00e40c58109022216cc89f8a8d02a6438c086870b043e1ff41c682b080a7017c01c818b151a0444084833d0ace16cc01c85a702a6278c8a88113043e27f4009810702a205fc05e807100a5044e0888109067a017c74885b313c60e0410c85b710720ebc25a8113207e162c54e411380be16dc41c85bf0db21a0c369803903163bec0904111a2de00e202fc1bf007300e4084805f0222044c3d9856703d2211429c851d027a2a320f4c0390212017c08881130f6604a401c825315190446084805f022223948698a8c82530e441c684670b66169c158852f0b45044e2d985a7055e434c19b8ecb224e1f3421984f5089e2fa43fe8d8914ce14741c8813c80bf017c2b0898a80bf00e42b085670226017c1c08539108a14745ae885b0279017e2dc86db0d5e017c36c868316ee2bf45528b6c82272a8401c81130ace14e42ce8c4482272d7401c838d112e0e442b3883309ae042487181130e1604a4016413d82060382089c15b022504a615784a709ae113c08984e70dca0bd40f482150392445202fcb3921622b9a01cc05f0b4e042401c81291d220cf410c813d14f5082e44788c080bf169c084803902523a4419e8219027a017c2478a8480bf169c084803902523a4419e8219027a017c2dc86d30d2a223c88c413d8b660abc185833707ee3b2c6d584bb0f8d04a657b8128824329d45358a7912020e7c0ea83ca80bf222c25f89d08073158409e805f0b6e12d441c8121021216cc2df90f30da61b6c61186730d2a1abc309803903de25041a28910827b017c08481110b6e18dc41b8a091a6e2c2a02fc56100be2b8c090813d0641017e02f81210b4e159c3bf853916ba2134268878505e60c5209ec18d164904a651088bf1649017e3bf81090ace3a4429c859f0b2e017c09487e7213a42dc10c87a1014e40ca094c1210efe017c2b385390b6e1dbc25a805510de03b202fc05f0ace1dfc29c85970b3e042409487e70f423a4485b858d219e04842ce851d1b162a9c5ae85b909a21b4c26386950a1a1272094c5b70c6e04243bf85670a722a9c3f480530252082c2b385390b3a147455385a716ba16e442684d10ba227f436982f50d2a1272094c129027a45e2105c5670a72165c2cf820b0556049c17347e98efe3a440908b5d0ace14e42cb859f0b3a169c42684d113fa45f46038a66864316fc36986dd0d2a19cc190477f87022afc2dc86d30d2a117c592449d9ace00e2190cacd08be267218ec0bb1ee50a4e0ea8a5b19d9061e2ce877e82431584090415d85d2102a090c1090242072c0c3815d0e0d094e4ed90811f520dbc08541ed889e134c0f641878242072c659832115e5057640b87e8824306f42a9812081d303a45e74121893a0a9c24e810902ba0424090856705d22a841848323212a2b4450b82531b6a0b72090c49d054e061c090849d0212159c74882a30a7208641ac8292855714e43d0829282bb160c2aa4121912a061c79a8aff093a45ac1a4810905860aac15187fb043204840ae835905ba04bc73a90591c363a5418e8eb08597439416584c8912b12740849095216621ce57f8844893b154c24e4733834212a224ec1870212127438381cb00461cca24ec109030e1274550487189f23bbc5cf48538646452a399c1b5067a0cb488487db0e0e08647f684f510a645f224ec30906460d8a190c4951671) (ReplayFast.packedGroup 6 0x15942c585371c49079e2d584bd203617820dccf771c3a116208ac1f903f6299a059c4d712ad01ae19d84ec808f217c19e81e50fb6442407e820705ce06ac0ec84a90f8100463688054801b02cc2c1800d022a01ac28c84d90022054404984d10b9e368402340b38372146426c801102a21d5c1ae8139024a072c0e48021016607dc14882dd003506e6006811500d6146426c801102a2024c216804702720ffa006c51909b200440a8800d0eae080208ac519001a136400881510eae0804006851909b200440a88a25022901ae006851909b21d5c035875d0fb203ec37c406b8eae1464006801103ce006c0dc806a83cf1d5c28c800d00d615d43eb8ebc80d727a457084d901f6227a008c00d0a3213643ab8011144a084c035861315ba03ec44d406b801a004403587570a32173c26c85d303cd084e08a82018a6e0e4a0f3c55f0b060e4c272832103fe1a141ae82010426011a08ac2f9150d037644380fb147d01ae28c84d114161d5c006851909a201ac586838515d501ae008851909a213643ab8b0d117603ec035869d08c501ae0f5910a80231464268801100d62d4c28c801100d6134450587570a320034008806b00aa02d41c984d1127607cc7228e551cae15941dd83c70a9204fc676403b80761d6a035c00d00aa146400682f90b061d5c1c984d109b2174c2e780ed01a2098c0398269036e04fc00b8013002a19642e3859b0fc62a2454c8a7f0c1e0f22008c55f0eae3a442a990b7001a146426884d90ba6173c2c18aeb0022063c5088fb50daa09a437b806b11ea21fc4b4875b14b602241dd83bf196d01ae035892510d6238c495406b8dee1d6c52d81ef0c7a0eec31b82211b65004628c85cf09b21344006858315d614e46d0851d04b603b4131813f07fd0036035800d0a321344008856f09b2063c43481510ba6173c3ab84fd0b0615841348feb0ac604741f18217101a33cc72f8e5d1cc6142420a8b3a80d7146426c8011031e072c43484d10ba6173c3ab858302a215841348feb0ac6085c4068a0b1aaa367c72188e301ba0a6431b400d8a321344008856f09b2063c43481510ba6173c3ab800d00d6054427e85611fd6158c08e83e3042e203420b8ced10b63962035c51909b200440c788690ba6173c08a400d876613f423e84a10d4219dc006873f00d604562c1826880d715842b1880d1bba3922008c1c9036e146426c886902a213442e985cf0eae13f42b080110ac60fac0f3813f0b0609a44068e471c9e3914726847d0c6100460e48151086200444fc8529017a0a3434240119e5a10c40e481cb07661864810856307b2043c3eb80bd051a0ffc09c804700220ffc6b7812d05e201ac31982c31fd217d406f81610c2a375408a410f8026008438787791016043c07d804690d3160c28c84d90ba6173c3ab8561064207fc2ad827d0d0a07641018043074e0faa42dc509167518c61db87670cf618c4250457f8afe2632411c63712d12036411885b101a40d44b4485b929620344dd483783d600e2114c209020a0a6411446ab8d56102a37bc6f719de0f1c1dd8cec906733a471f83bf1c851b560688f0e8d5b19b444b46ab838e0bc2321c1fb03f200b2035c50900d5175e45088a686fb2204044897286f724c4248894286df15842b382530a720f7c81f858c84a73e5c788858c823f02142b385a71d46190c015802906de0df41bd85610a72047c2af84df085641fc8b384b909e213a4029823f1b5614a42eb8a25224e1604331833d218e1aac16e812f04a620e468b8ec91d3a39d450a8eb88d5707ac09c814301c203b441c8a6d0a061aac35686570daa0aec2df89e68baf0ae42d185d700c9047e2b38539106607e42b0864306f600a475e85e5013e160421688510b063e94029883704c63f6445e80a5023d20de2b3855f106e0bc400d809f0ac23a8c24c8a70906f0c3c34246438c860fd2419cf7722ce190e832842d0bc9139e27388e913be07bc4c146258c861892375c9950dd627ba40ec2330035205e5ab8a51041224ea408cd8721451fc605380a506810be62a490b484bb0be4852400d8c2a19dc241841b001a097201dc03b0fe220441108a5b0902334a408cced090233423f8c1d5044e0894745477f833e068442146fb9d02088472d437986f222aa01dc77f0902376c01d8cd48c4b3d3431284bc8b0b161437d47e99e5243121ccc01507311f8e4c2815f20591eae053901e8f23360c72d82471d491dfe52d8e3e8edf1a7c3c68f4c8ea735d465783b91ae51cce80490b50bbd1c2e1d68ec085670acc7a146e595622b3c55c88991556261c52746bd90960ebc85a8e368d3712a413446998ad6433c10c87a1014e2b5a34ac30f06b21a1228fc56b0a3e07e429c468593e22b5a27dcf8722c213ea2f3c5670b4e0d7a1bbd0090f4e0eb41bb84c6809b113c2d4804d0bcd1a0e02181330ea519a64648a1901f62c72214c1d70851052624481488c9703ec4924637933603ec43c460f8c2607cc3074635903a1a140f8895e8c1f184c0fa88e0882716bc2d2841305b915fe5d08b83048e36ba2bdc7db09ea4422242c389090914fe1c3864b220d13e62548264890b0e7c22f84850d32137c35d84f90bbd1276293849d0d7914b6509881113e50e962d983a4842b0e2c10a41578666055a27cc56d0a7d139e2928958893b1a6c74444539586)) (q (ReplayFast.packedGroup 6 0xbac4938209185e2acc34f8bb5112111d60de848b06ee171c07b8599185a3c5417588a910da11d410485d3185e127e34f850506c5122e30980fb093e072c245449f9e2a06f4459448b8c2603ec78a849f091606f4461449f8c2603ec1bb8f15083206f44364419985a0bac1048c2f0d3e10f410e821b0a0a029c00b84191fda0d8c3a88f0f1e2e385c24f8bd2894b08240f98c2f087a39320d9c55f0b8e16642b184770f760bac0d9812b03390dde2e380f70b3230b478a82eb149a298c4e585630abe28d452f84a506ee2902252c8ff03e6129429f86b48e2f16f438f4345868a072c247c01b091e0d140df8151001a170e86a88e4891f123c2448b5d14423f047d0448f868a1c5c24785c28e2f0d145a4806f0e2d170e592806f16150d162e183448e6f3e8c30945c38e6e170c309473789124204711472983de2682000c5b306160fdc19b814b1d96069c00085e08e2f2cb42478b0a8e1f196405e85e1050a16320a6c14d1092089c1128d928e07375c68a46f989320152372c5ab0f5d1b8e2c18f4d050a079a36ec49b09311ad635a8a2f070e340a368c56903fd1ad635a856314b11ad62b0881d14a91a8e1ce809f09aa41fa350d06f07e918f65c081f321dd144e289863c8cfb0c841d64485891a1212339d0ef1d2518de3bf81ce892f03ec24b90b1070a3d52284c3130a11061e2cb81868c4310ac04f46198ac601521f1c0d907c509760d2825c89a31ca455441c581061c5a0d8c1c50361061e2c881868597134416545ed862627aa2a0c5810fd2177a28ac2a70f821e6401f8a908a172da452c45078a6e37ec3e044fb81f63e82275c6130c4200e226cc20909b1138621e8ab30f311366205869f185d12ae33e8cea8897169c39b444589b211142b18a92888b16ec36986b708962c4c25581eb00721112255c5bb0da6195c15d89d48897275426c8563152612ac2708a8f089616ea270c56109b112ae26c80f70956420454544d989b213ac549883713aa13ac54984e119f913ae2af84d889d3171468244e189b213842af8a9289c329b424a8a8088971b4c225914c870707cc14c86a3070513665368a8f13aa2414253c38703e643b45c0444b83e62412222cdd1151d0c6632b8b8083673db425682ef08a6166423b406f80de111418c406f836601bc222c1b321d615d43eb406f833e072c27484d100de16642638797013e0d0405d809f037e268a0d9d0eb09d213442f185e50b3215d42bb84c70f2e06cc04f89a2881313bc21685ea86ef33646f69106867315d432c84f10e050c1e21d84092202441a182c5410d6a149a16fc3250666006a12acafb073e2d1a0e4c03f07fd043e29b84e10c8501ae15787c680c303744e4400d821e1584512855f0ace01842e984d909a21454289850b001a16342a281cb00d6177c2f2859b0b66067c17890ad060a17b416f406b839201860e58061060e16042888517089611140878561144a14dc2a9855f03d6159c2d3825506ee32047bb902f00d60e8c22e813908f62de437289530b761b743398fb1175233f44b5406b80d6179419b8339003618da1bbc5a70ace018412a9004860f043c0df86ce84ab169c6d5810f00c2160428885170ac2289429b85530abe212c12a85df0b660bc400d845d14e109562d38dab15410186087856700c216342b08a250a6e0be402a81c1950e050c24c4061821e158451285370a62154c2af856701ae160c3d0900f1d9e09547c3902722c20c1c28c85e522de07040a1812f05ba0ebc00d849900c10c1e08785831d9e09548138377094e0c1c2f044a786ee043c767825509f50dde287810f0a6e1584512855306ee0e560768054860f166c2a282551f0e409c70e81bf060e0c52087c55f021d07262688b5c836f340474682271c61043e01c8b790d42072c0db81c90aa6159c087850f072a158480484a70bc2449c2cb801b16ca0bc41b78b750ed230bc27686191231129e3508567039206dc08783950b1a13ac28581cb0b4e42ac2de8dab00721ee21cac6590072215a087c6a1037e00e428385e30bbe40ac3eb800d0026009403f8085095e129c1ca810e8a0f072c01c86a1036e07240df85530ace165c2d985390ac22d947bc82f107021b5428385830cb2389439e450785e230bc2a98b750ace169c2c685e509da1efc85590ad044636ac43584d70a0d1a860e585530ace144401c86a11cde165c2d985390b16160417886d50bca1a7c71289508d4300e45bc463790ae02f2030c98f113a022456f85670c6e01844f3452d90d614b4149463d8a2a142c006858c8c6f00540148e1d0be118c65ba8931073e246230cc2230f7d141e48c88f5124a141c537460f9002239c46881f511f10d2e1a5894d137a07bc50c45f3901a30422b7c56902aa13546d583f70de2165400589e310fa136c2f986e31f2915267d785bf062e2a8c36d452d91620e7c44e4509811e099227cc345136913de68d82251d3d13b63ef8d1a88730c3c21c81c7036a19642f28f850ac210948aa4047854e15a4187832d0fb644242d9833d0342011c27c44c58ab21dba250c3cf1ef1118e1e283c71c7a13dc720441791d607c44ae4415843a16c489141d18866074217dc2fb22950f8e28890c487931f7427942c9898a41fa161c2c90a590a4621980bc84c70f1402a422187760152109c4250c8908062af839283ef) (ReplayFast.packedGroup 6 0x7e3278c4500ea03cc0328349003620ec8148079100616fc3698627209220ac384844f003e1ec203cc34501e501d642c884701e601941a4801b0b6600341a28549107501960b687d10da601940ad864900ee01ec03a836d00f21dac3a4816f049101e6324807700f61d2c30f8601049101d6313807900e9025603e807720f901e611980f280eb03cc03a807900fa01dc03d876b0f5a1ffc82a870509aa055430d9113174a21f42ca8c0517fa10ac26d809505be0944152415b81e608cc4134065834a169c079807d00ee06c42b3911300ca0a9c1468179007205ac0ad86fd0126050c1a28d8482b70a3407980390ace056c7ea86cf04cb154c887415b8b4e159c889816b02b60b620b5c4b9013d056e2b382a70612099407980390b4e16dc03a82fd02b605ac08a428d801a0d0a0bcc6d302f21d9212ec00d09b9019612e80f3226e159c00686ad052e00e42a2904f01760a342b08064852f159c03e807700f635942a98aa684bb44dc2d3856722260c2419488f301e600e46e4811f1c3a2f8c17e81d9094612ec3f141b181e600e419190950612151477c41a58da61d540bcc65701e620dc15d416d81e605961a285be81e7059403c807702da06c40d287590c5619340d880f3034a1d0c42a807700f605e20d2c0f3034a1d0407981a50e2a03cc0d28165209218a47a488551702157c3a441a582ca01e403b816d0c523d240d288550e363a4c2af8734834b059403c807702da18b43388fb082ff19343378fb082df07bc39a40f381e605bc37f817f10aa06940b781b10f9241243168671069a0c5c42185011e35069642a816f0b4a186c0d284d720be1ea20d2c1a50c523d240b780f30dfe1d942ab87f6834b05bc079807900ee1bfc3b290550fed05fe41a816f8c2606c403c807702ca05bc3cd830b02fe1f0c82a80fb15b105be0b2816f0c3621540d285a503624124314862f0c5a3d243598671057a0aec2ab834f069a03dc0f58297062e210c26f8503091242043d1830b20be1e2c134416f90aa0694037816500f201dc12e865d0c5a415458986b102dd097603782bd0aae1ac458941a582ca215482486291e920af42ab80f70c46203a0d1c3f709763b2a0bfc61b142d059638480f390aa06c40df80f3031605920bcc61f0abe1f3a0b2c7bd01e616942d5816520de05e40bf884312ee081c0d180cb07e9068e19f84a9034505fe0bc816501e616ac2d2807900f605fc0d282ed1c250696065906482ff16ac10341798b5603cc103816502f20c7c4218977034a11941a0416581e616ac03c807d00f605941038e1482cb03cc0b281798b4a05fc0c0861b0ba905962d5807d00ee01ec1038d6481e701f403b807b06e61ca40bc80f302ca359416c8405108625dc8ac8027047905960b2842d08c1059607981790e520dcc2d284f3034605942d5884304ba0fb20b2c07b00ee068c0b28d431ad23cb45578483104913ce0bc87291bbe118607984bd080b1ca441a40f382f21ca41b9807900ee01ec07981a7035a0b646a68ddf1e9a13ca079c72902f20dcc2028f1f0b4a0b647ba90a501e6009c2d184f500ee01f403d8d65017610cc217852108c2213a0bcc39d0d460dcc0bc82d888cb01dc03d82ed1ac111866c082191ab90dce2d2856906e506c60d88855062312c40b341b1836220c403a82ef106a1c743d441b1836221543d885a50622186c02f871286230c2430d8a170efa203c0b3848900f201dc07d90550c521a5c23284b3031906c634683110f6e0c241948773103e118438686f120d606c42f044618eee01e403b861b142e202407d8e6520a90c462d583110e021d52188c3110de61cc42d58f6d00f201dc3d180fb20aa3d3c23047318b561c02379c5ab0de61c06177863886231694188861b22a111862d5816705de12cc31c879f0f4611843d2468d80f201dc41f861302ce1d5c380868d0e8e0c3c30d8a17162612cc07d9055102a1f84314869708c11a3630987570e021cc47b7807900ee2c4c07d868d20a91d5e394873f83161112398c1ef0e611ca626a839c8da30cc415385690ce91ad67de8268881b103422046618e7a3bf43ca458785e20ffa289c2d10ed113665e685d488f711ec02287808523068414844a5934a08cc4d043798b4a16ac1bc448b9cb6395c1da8e6083c32acc0f0869f1769106629a86d0882f0bac20b89fa85d707cc394416785de059a15fc25b205e3e120f6c2690086204a0b3c6130abe122c6168f1505d6129452f894d09b2157c0ff8563094a01540e5848b05d6059c477860f03de106424889a082cf157c2b184a500aa07b424581671e2a0bac52f820908320afc1e28e44894b072c2b1848b1e2a015425289330a7e2512252c2eb185a059c2458563039607b402a81f3094a1ad429f8a48894b07cc10484a5185e0afc289866083db30b478a82eb0ac6157c36a8f7900aa06f43dd819d042e11c43ab81ff03da161c1a586f683db0bac78a86d50ac6157c3dd819d037a085c23881cb0e7e169488981b503da2d523abc30f1fed1cfe1c08167057a436c32d471f861e0d8c1268bb488c312342304513875a0ebc01588b8891730b478a8b7688eb16943328569054e144a0d9cb4516422be42468cb882cf184c0d98167185a3c540de8377919603ec59041b381ee06ca0b3c0f7036611d40b3848b06ee171c2cd8c2d1e2a))) (q (q (ReplayFast.packedGroup 6 0x36f203ed0c306b201f2078c56700f2039c2af838f0aa6026c01c800d0daa05742d385b3082a3de449d80f10bce38942c6832b0fd21792078c5530abe2dd42c18255052501e6073852f071e159c3ce838d0b4e134c50b911301e201e42b38f5906a6047a03cc5eb0bb601e2078c38d03fa134c3fe89e301e236440b1410b8ace1e74073855f071e154c04d80390b4e11c4889838d08e211ac2e88b5a81cf159c3ce85a70576134c22780e12226039c336810a85b311447f942c18922142a15dc567001a057466f82bb0aea2a345db859b0fa50aee2b3800d02ba337c54683290e5d057605b80bb065e15dc87b40e98b4e03a200fc01f02b90a9600f8606841b007c10642a3803e183214ec01f0c050a5e00f8650813b0274636428d886617741b440ad815a086213cc00d06163b3c0d18000845b02545ba41cd8a761a7c04a416f8a3e452a0b6c4ad02cd02c6292816d03fe156431a80b102de05b48b685851f0e45840a585ab039a08b42c4870f01a612aa116c5850b5616242e2870f01a61bda0e6c14b0766126a058c16f02da052c2928559016227744af81ff0c6a10d447686bf053219040e6822c816305b431a86730161092614c839f1c7d02c6124816d029616ac13c80b10b8a1c444c98485133d09e60b688d90c6a14940ff8249029615643b7897106323bf40b582090d8617142a183bf1c5909262ac8a0702de05b40a58525157626a40fa81ff126e0e0c14c81cd80ce38e42e28c0908c620ca0b7c77f02ce09240e6850f02dd09262d5855902da18d429281ff02ce15ec3b782ef0c7205043d987611c4a236433988ec8457171424c416d849205b43bf85ab230a15a40a583b30a4a169411584b11b560c2c2ac84d713da126c008852904a108ae115816d049215a40a585ab1ce61564371858d0ada15dc13c863d1386281c1c3830484f31cb40f4422b88ea05b60a5822b02da09e4144c63d0c2509e649489350a7e24da115c22b105a09e2115c2ed045509e60a583b30ab2126c4e082490b56149413c80a90da208ac2e28287122e18da143c13f002109e60a583b30ab2126c12485250a5209e42e2822a84f315a427a8977076616940b386e51b560c2c12880ed10221a6a128c03f03d909260a58243876616041f184bc847711348628d3884573c5411585811e9a12f40d68278845741cc388814b076614941c98559093607860e484988363155c07d8db0834b17146174179871212720a5cb5d029601542b18b5a82df34e43af884282db11bc888414b82960152023c111008d052e0a5856104662d420a5ca8d029601542b08b511f5a0b1c4af414b80aa05b400d830b0b660cdc0a5855b219e06fc035416d8002006a0a6c39f127a05345878bcb19b105ae104831903e608aa0adc4e91a1105360a68b5f092a2cc20a6c93d029a294c0ad8b55166215645ac89150d860c64506415b966212440068b4e829b39cc5a784911661035e12182471c69028e0518245048e310a051cc0d0486303a043cd4b010e091471c409d92c22f3203dc6b517a901760af83d5007701bc2d985ab00fa16c482b83490b3604b409c813f06c2050c0de81c7036a420432c85e509be13bc05e826b01ae0c0404e85cf0972163421b85fb07c60f742b0807b047e138401d823315ca3cec222403b8b5616cc2d88b75144e233401d8fd50146025c104805d02d2383a02ec01f00ba35646af8d57195235040ca80c3053a10746ad40a39742028c1048da5080236a201dc03b029a028e4a583510d02249201dc0970eb600ec16180fb1609025e32588f480f707fc04b80a316ea2034513807b0412056c0ef816b0afe3634252416b83fe208c27c8d6682b7056c3a6409d8b360c042f284ef0b6616c42c785990cca13341fa802b0139035e2d985ab00fa071c0da85b120ae19642f284ef017a04e40a19081037a0d8409f806f0b1e166418f84bb1d9e19940ff809701462dd440680d703c201ec0a680610412056e4118e2d1aa202242eb40d782c6009c04ec21b04760a5203ed0570b320d8c06b807d013a0a8c08f816b0bca133c2ba8724813b01f42d885b3093e30bc1b180d70b56056c04e840b012e07fc0518b75101a08244718d5282d713bc302409d81ae415c2cc809d0cb21d14243415b80fa16cc2d5859b02b6136c51382331445056e03e806f0b6216cc24f8c2f06c616ac0b5850b14ba23f44e48a4b03e6056c2c48a1682d701bc06b85b30b6208cc0b58a47138a220c6f48493097e137c51d85e505ca1024143872480fb0d8c82b86ed00f905ae5b0893f0412295203ec07d09be179482b8575123901f62d885b3093e30bc2d5807d102d056e4e48a3f01e606f403040f38dde0b0203ec5b10b6601f46f483630b6216cc24f840b00fa03cc0ad8c2f041208cc06b8a5502d600e48078f770ac244fc1d68fd9145e0df429b875282d716cc30985b11626219425f82890ee211120adc5b10b6601f46f4893481e716ac2d88b750466184c49b85b10b562dd407989b10fde2bb42b08b6081e7124c1e689a880fb127c03e409594963bf4498407d9656290c77e892880f70d444718d5480f306d40e384d321c616a403780770982159c32c835f0b1a43142f240778672178203acda7087e0c2466d4065884a2c4200fc07502da1b4c344801f012a200a00fc07d00ee1a2400f8381080d) (ReplayFast.packedGroup 6 0x15ac07780f50b16161c082805322ad04162b5800d0ac2147c07780f50b16221428e855f008e161c42e83f4820745bc0a8855f16f103d612f8269061616343d5823c81df160c3e540e9808e45bc2a9800d0796073a06bcad710a2005c7c186b4808f011c8b7800d01ae0c3c2b585a70baa15c426e40e7944a00fc3e040d78ac2014c2b585a7061e175402382a701ae22f40ac80ef04c9035e029856b01d2154c06b810301ea1f042ce818f0a71035e187805306da039c145811101ad040e07490dd03f607e4390855301eb011c07383470ad60a9c0e884cf19c6447a074c00d1f0a157c2a980e70ad6014c1b6804706ae03641f1850722ee147c17d8853099e16d425a859d08ae0dbc074819c81cf158420582e90abe014c1fc81df08160db402382a721ba003441c84b50d56141c09681b5027e04e42a9851f0b6a039c7c287ab109645dc11e82b701ea05443ad807e81eb169c087811481cf154c02983f90dd242d41ca4047861e437402380f501ce00ec2f083390abe1aaa073c0f50652039a07ad0dd08720ca42b590dd054e10e419880f50b1a071c32c40f5a1ba03d400685a70cca15ac3ce843902ba03bc7c587c113ca05ba07ac1bd0b4e097433240ef854e29843cc40e780a60db419785610ad61a5406bd14b1f1621ca06ac5b30a9102b648b804c808f011c021409b820a425c7d8409986ee06ca04ac5330d7e197c082404585e208b2021c55f01360cf400685b3009a159c2d385611072154c0778095008a035407880a901ce14c48638e1d1eee168c0a98459015a02642c185df0306010a056c0a91d4e010a04cc04d0b66169c04a80e70a62168c7bb8e1d08b215842a9833d218e054c29b81eb0ace011406b82070e66163404c80ac81cf16cc0778095001a0cf402685611072154c02280d50ace040a06ac02321c208640a9916d038901162b0804500261952022c0450ac200fc07785b301ae081c006804d1072159c07880d501a6039c2988d670072146c53840e78ace03bc07880a9008a02542d9804d0b4e168c29c8707021606e2022c561012a16cc02685a7008a40c204ac5610b66169c2d0859f01ea0dbc3fa80e70aea028404a410ba2ce010a07ac5610b66154c39980f50a6e01542d98a8708ba0b342f040f58ace03bc2cf85b301ea040e07880a9012903d60268013004a43842f840f1867a16cc05e81010fb64582077c33f03423af2073cfd90ff6221206bc00d0b66169c0c5814f0d5a434c76583370f9a449c32c857500863ca204dc00d009a158425a40438aa601342b3800d0ac2157c39984b51072010c226870f09e2178c19f81a900360bc46fa8b7522f60732021c04d0ac200342af85530ace029c04a81eb0a6214dc70e90c7209e010c04c807f01362a7a056ca8714e1026e0268561001a157c41c84b50ace062c074809b066e0daa04dc5e10b06295a04cc04d0ac200342af88390b4e006c04c82af1d960cdc2d184c31a31026667e89d880873ddc370825300863e5c2c3856d05621f9c19b809902ca1b6435d8a9b150a338402a4099907212d45388d7f14f9025605280a7009a1584006855f107212d42a98e910072086411b807f012a1b840d78d67137d025641c84b50e2e1d6a03fc055124a24c486f8631063501362b080e70abe026403a8567001a154c35e8cc900fe0b6404a804d0a821634214805501362894076409ba1c2070437081450d06161a04ac5670aa601d435e8cc900fe0b64073855f0132003401c8539108a0254056854101360152056d0e30279026e2c690b703821b840998145107a161a04ac59d08ee215c081407f80ea33242b385530d7a157c0738099001a0e441c6809b00722dd403f809501ae3b1437086cd1dee05ec056858d1e521e3402a85130bc5035e2a985670d7a0e4404d8039001a035c78b805516ea26fc07780f10c262b1459b81ef049103c60788a010cd62ada078c39f09221e42077c931128618c486f84911de1035e01c8b75015a433c02a89bf1ace0dec6b3863f0d820efc14c8d6d1d1e091471f40ad807201540568a01134a24c455b81ef053220ca056c39f0526254203fcb750136008c041802100fe02843f6873d0e9e20840568f0f073e075431f409588da3b3c04c85a70a5e119c2d1855f0aa6026c01c8b75071a0e4403a8cc90ace1af40738129056a0bc43b68315040e30bc04a80ef127601541048e25073e25e43708e9901ae35d2077c1770999039e04c80750ace00342c18cc922da45847c385e10bbe13d414284d3089e285c26682f3062a05f41a0866702520b3a04cc5670b6201d42b086bd0b66006c2d5800d16660bc45ba8095185e3194318839f041228ca03ec817185d01e65ba8b2f15f625441cf8e471a22088c1138c2f0a0a3a6203ac0e7071e0e4400685a70aa6157c297809b007201e42cc85a1089e01d40ae823910ae11cc10e81b50af501e608580e70a5e0e3c2b3800d0b4e01e403e85a30132174c395839681331754236839701de0d5c229407d801a01e40ae85670f3a166c03e88f3176e08dc01381b502bd01f6073810b0daa003403c815d0b4e16cc20a859b071e154c2af809b00723de42b3879d072202641c6823910ae3d2c01680f10ba611b403e85750b06176486c81c70e4a03d203ec5b302ba2dd403e852d0b1a42840b08ccf165e04b46178a710582)) (q (ReplayFast.packedGroup 6 0x16942d4800b03fe02441c980b901c902a62d3823f03fe02a2066c0350066305a054c0a9018a01542c580cd207e00fc5d98bb9078205045dd40cd847e02a42c580cd018a169c2d285830aca16442c78b7b170a2034082855105060bd47db4105972a03147908f01172603d61fe8b8e819b031402a85a70b5202445dc83c32315024606285a70b4a160c2b285a90122307c066854d1e0230e463f82230c39033606280550b4e16a408c4091819a031402a85a50b520ef41e183c7020a36fc64480f50121041606285a50b5217247808c8302ea03d60df84b48153169c11f80f50b52041407480a91821041614090c281eb03142d385a9072603d406285a70b4a16a405a800d058e2dca07acc17048a311a06ecae5138d031606280f5050a0a0c06e81038b1e16547e140c586c2037c0628b8a81bf04ac1ec83e9026e2f946318c6d09020272062c1bd06b20d841d985cb0b4e16542e685a90b9203146088fd103fe139438f835d175e08fc34384d90d8a05a45ff40c583960d641b083b30b96163c2ca85cd0b4a16a42e4810118da2af41eb83e5027604bc62f8c6318d213645f282e106ce103c06280df041a3a0c617853b0a0904062d385a50b520b0c1a88a0f03e62b9459f40f580161a4a079c5a70b4a2d7c40e8b5481df19fc15140e98b4e16940ff85f281bb002c2d282f10b4e16a40ff8c1101732034054c00d0695024e4208f17115d01fe03f806f161101fe589809307662184580807f1476247c0068b1b007613142ac8b170e6608241cf8099834a3a02049c00d0c322c6a03fc00d16361564176856300761ccc58b861916020e7c632405b801a016c5898b230c321564581853f163d016e02d829b0cb5016e309807f01f6016a03fc2bd0c250036006807f09f6184a03fc00100fe1cdc13f861280ff01fc043c06100d6010a03fc001118e184c27d800d8072003401d8b13155a0d142a4400180c20004035807e800301fc00680390002021c19f8ebd09e22a32043c07f00720034000833d0076021c2f689e31519021e01c807f062627b40068001091e0cf40b286db0d5e00ec7c58445010e14a4515902a810f15a4189832702010006189856f000101fe006818b008626041638a96801b0594369807f001a01bc01c848f1e0a0e2c5a8407f801a01bc35b8b09220e052a03bc4af07d500ee2d585b300c200ec03ac06f16b500ee01d85b300c300e400d403b8c2600ec2d58b22807716ac54f80750b6616ac035818b007625e447e8a59149607bc030403b80ea01ac0c585610b5616c403f85ab007601dc5a6403b810e0ca401d40878b5616c45ba85b30b1e16641788efd0eea105203bc5ab165e15f445d407580ea16ac5b840758c7a16ac492807500c5018651f806101e501d62d584f880bf16848a490532219009e1948e7119fe071c39d8329004e00ee184803a804f0ca467f81c7037a072c738805f0b362edc2a387d502be02f4013842700ea08da02fc32919fe0c246d385e10d160a4202ec55f0ac6015402e83e302ce156480482ef1ede0504354405d8ab201742b1884306ae059c0a084bd0b021b7402a405d9086059c1aa84bd0b4a157c1f0839308da3d12023cd4b010e194c6b5403980be011c01c8a8d00be44dc02f805d065217846d385a7061200e426888f280bb017c006803902ba166c03b8093065223cc5db8237004e39c402e409380722a3203bc03906b5017e0de805e80eb19647c2405f8072017c1d9814a80bf0aac33183290f6615cc2bc85b102a20bd47c5830f0ad20a9c7c289ad0da100e601c807704662a5a01cc5a70072017c03a807786120ca4181803b038e01da03ac34500ea082a01cc535007101d6269844b00e9014e006856706920bc4049916f015a439c49d80530d7a12d43188ec081270154006894310d6255447a8093092e2492049c06b009901f604c8a1c80f30514341406b8abe01ac03e827900f2154c21e804705e2006c5ba89511dfa299203ec07d00f207ac7d189d880fb157c54f406b954201e429b853103f207ec2b08553001a15ac2d3830b00d601f465382af0e4602a404982d50e322fec1bf824d109602ae17c858c8127003403c830b00fa0abc054856b0aa615848b780470a6e024a054c6210226027a049c86f21923f541ff407d80f215845128079008e14dc8b780930abe0bc42b08553001a21bc2c3908709320e8a035c06b0152158400686c900d60aa403e406b8aa601e429b81f922de0c2c34c85610abe011c0068fd501ba02ac05c90a11f4a161c19a815700d61c9c32140dda2de011c00681ce80fb15ac2c685531f3e03a203cc0790abe00e40818279153d01e62af804705e215ac00685530ac22ccc03c86d500f200e42b0855f0aa60034617850b00fa0374189913f00fd03762b0800d0072157c2a98079185e142c03e90df008e3de443786311d7d01f66178b75041207dc519843b0e0501e62b085530a3e086c442851d0abe011c17880ef007e003401c807910de03d46178b750ad601f42c682590fca285c08282091466272406e8d8e820b015443580971b1d03d612d86f880fb157c2a98039008e147c10d82f100f901e62b080ef007e154c2af803916ea147c10d8047110a147417886610b2e0c4c029916f011a3b3c0478181031200b457486590bbe446c03c40ef808e157c28f8561001a) (ReplayFast.packedGroup 6 0x70c406400397de30dc00187d718e900de6418c9907fa324a014c007085e002c2e481ab006e163408a800f004a00a4091804f051a040a027c7d7020500de1e9801f80b2007c02a804f078a00da02cc097003e015402780070a22002c2e48058812f3b0c00f40598b1a04747b5404f803e01542d385a50b52460c5c783451145007e0278b97000e16a42d28097172201548c18b8f076a007c5ca404f800e013c02c8097200e320a04bc0070016172407f850d015501660278007001616942d4809700b2007c62b4059809e016404bc00b0b9202aa02cc5a90b4e169402a88a3001a001c02780a9085e172c2c98f210a1a0f22027c055000e137c2d385a50b520e4c02c803707860ee44518c870a1a3cec083403780aa169c2d4839300b2001c2d28111003f143425a40078b4e16a4027801f00aa00dc003839300b304241e283bf18f5001e04e8037003e015402c804f000e169c2d285a9013e0e4c05483c51f7e04e40df8c33068a2f444668225012d02a62d385a90726320c7df8a1b1875027e0038423013a00dc00f8055009e172c2d3858f0b52164c04f85811e4a177c1ba84c71d86320c7df8b5518760e241128926813f0ea4003409d806e007c02a800b0b4e16a462b8393015100de0a18058803f001c1f28007088e013c00585a70b1e16942d4809d016a178c00f80dd0ab60f741a88101013e00dc6278c51071611f4583403780ae030c1128037186a30cc6188271018900de00590cf012200dc60b8c15018a306a04fc00b18b630941128c3f219e024200fc0070b02328404e8c89083602d463b81990016315c138804f01860ecc02b80071946156c00f809f0a7a00d461d82a5219e024406340b58b1e02740038443088e11241d98059009e015c00580b50b02177c05f8ca118ae3224651841f018609cc0718bf30906065c077900c81c7172c2c982d32136132407940bf8b52169c2d280dd0fe604041c58b13017e124c51e8333064a0bc205fc5a50b523c1c58240b5800e0164027809f088e002c2d285a907ba0d440808c4f044a305c7c88c32813f0f74641409d87a6001a02cc007009e027c2d385a9025e31b402c812f18da31c4092809d08fa0f4c63140058186001204fcc7117ca013c00385910b1e16542d285a90b2602d408284891072051c1d986c7175e02fc2fa861501c62ffc0b9903b013e1faa082c007009e02d42d285a918da0f9425a40b58396169c2d48447072601542c785950b4a317c1dc80b518c63efc171801a80b30e4c02a83c518bd013e5cd810f16fe013c5cb847f12c204145be404f9736043c5bf8197000e013c1d983d107b62e445c784830836403433d8f23229e46445be404f8b4a16a428b84b4800f0164003800b0b9216342e58593009e0ecc08980571fe2045c5f88bf517e610441eb83e117da2fac7b485f50bfe19dc348825708820ff42718bef0806052c14e842d17461324135819a822f04bc003812d18d9044e02c80070225013e02c8007001617242c682f9009e044e5bf812f172d013e02a804f025e2fc41de8bec822331ec63f83bd171d042e0058c5500c70ff46294059800e016480085a70b5200345a085a9001a3cf45834059801617242c685a702160c8408a81ff047e3f3c00385a50b5201645cd8c5b187e08940888063022504462d385a9001a16e436986b7124e37444a6405980b2065c2418110822b10c47ff41118016321c6288b91186a0444208826f044a0a5a085c007001617242c685a70b9a16942d4810b022a03942a590cf001e098405c8c250906306a08ac5a50b52044c08a806380c6249208ac5a9001a249c5ef81138b4e16942d4894b001a2532085c00b0b921634085854b01ca24ba085c5a5000e169c2d4810b125a24c479e891a8217002c2d285a70aca016400385c90b1a173407290cf001e098406383e102162e1460f8c25181e303460d8c171fe2065c208826d0cf2095a085c5a7082d031e0058120800f002c2e4858d0b9616942d484890a32042c41c83b30ab60d4408081131822309460780e5032e11fc5b290cf05a2003c01b8c1f0822031c0038c1a8227122408585a90b9614642d2800b10720d442ad82c30b4e03742e4858d06420e9c1f58c8d070225842a741118016044a085c00b0222042c089cff1018e2e22088c5cb0912146400585c90b1a169c2d285a917e232740888bd712c211f441c8c870ab610c41d886b90642307a088c12718d1042e08883c70226042c34785f91ed2045c7338115027204b45e141158b4e16a462f8fa71821044e5fa812d18e104465bf810f825a2e2a085c4ff0822169c2d4844107660f1c1e08eae820b04e45c540e581ca04145c2822518150416113845a81cb002c5c48c0f044630aa048c00b0b4e17342e481d70121028e00580a3175a2e9c1208baa819b036430840c58332106c07787668153002c5c483c5189d00765c78b91170a00745c3403d819a2e3c01e8b84812301240ff405180a2169c2d48f888017160c06285a70b4a159404880a9018a169c2c8858f0b4a16a42c5800b03fe04142a880e5170a20344c48b9702862e2a072c5a703fe03142d280d3226200fc03980191e4a03948b082f51019041606285a70016162c141854d020a034c0c282ad05ea0ba407441058b4e024406280550b522e545c883b51d5d02462c580c50b4e)))) (q (q (q (ReplayFast.packedGroup 6 0xd60028a9f000201bc01a4009801201e2030c03f1e2201ea01cc8ad01f62c02006c6eb01f60842002c4eb000a03045b94005801a02dc00289170e7e06fc002c08700c200142e18150800b021c01c8005088a02de0438345018200e403080d5159102d60cf85bd0d3502661d985ab073e124439980988163124410f8bbc815b007c10140ab88760152054d0810001028e1c288a4813f394c1238d7c813b122c04e8e55076e396204ec3bb0782394a04bc0ed07d60152048c805012239ec1db8e7e81230eec1e08e78811702f42fb86de810b173c58a4081870e186203bc06f0001000e00180ca80db000c075406580061e22031c0031e89016600182b280af000c0f14051800628c2027c00303b9012e00185e8807b000c42640378006454201ac00304f500ce00189fe805f000c1b8402980063c9a00fc00303b5007600185a2801f005c00c85228003003c00e8000801f007c000c00f16b62d7400080ad16a2052c5ad85bb0da61adc88340258712015200dc0031b55003e007801b003f157c5a8401b803a003e5ad800f0036007c035804316b9007e546800f000a2d72007c613046a2d6c0b384b10ac601540b6800f13ee157c2ac8a05140e02c40a6400f8abe003c00e801f165215f445b401f82da157c584401d81622d72007c16d0ac6015430988b5162606c4593400b83e2458a002c00d00360cdc75e91270b661f342ba8151000a13d400184d31b560812002d0d311c9000e00180050016007402a801f0006003c634802518c60edc1ef8c5e804b000c007836518d1003e02a801f07760f04631800f18bd002e00585c9049d007e001813f0116000a002c005003b04fc001400f8006169c2d486ca800b1604001814118d231b4007800518c5003e001811d07b2317c003c3c100a900160018c690776037c02a40038b1e000c00280070b021782003c01f009e000a002c007003e000c223896708921094002800b0b96169c2c785cd0b4a16a42e48593035a0da440c86750bee13d400684cd1d4e00ac178804901d1000e2e58593000a003c2668007001617242c68433003e000c2c78f1b1fde143c2bb83eb1d9a07a2007c007001617242c68433010a003c00e85770bba13c405e84a90016001401480030b4a040c0e3919305e231a46268c5d17fe30bc6318baf04e20644112840f0ff1007600e8007001617242c684330c890076007801f000600142c982cb00ed003e003800b0b9216342198fef000e002c2e4858d086600a42d385a50b5200341fd832101ca2542002c007059200a4001801f0016172400e8025005e00f4002858d07d6003c11f8007086616a47bf800d028603a2002c01f000a001c0d3858f006500be00f8005004a001c0d3858f005e00ce2128449088e160430585e11ddd00be003801f00060fac097800b0b9216342198fbb03b2163c014855b0b2a16940e88fdb10a20b9c0138586804b169c2d48fa700520394002801f0ab6001c00585a90b920f742c68433004a00347ed401d800a00a400f855b000e002c2d385a90b9200741ee858d08663f6c00680251f4e0392012c5a512a1007600f800300522e4c1d98b8f004a039400e8b9d0b020ff45ca40259f7600da002c057000a2e4c012858100a203d45ca4025801617342e48b8504c20092002c0050b9a007c2ad80070b92015c0e8800b00a209840178025181d00be00381a70b9a165417f802f009600d2017c031005e00cc5d3911d178d012e00585cd0b92098400f83b315de028c0259120806b00a4072801f076630c46148271181600cc1208786800b17342ca801f000600a42ad800700ae074417f81a7001600d402c8ff107d6018c032800518650196014801f0766163c2ca85a5044a09bc13a85fd0bde0a7c1a48951026a006a031c00b18aa018c6274059800e069c00f80570102112422386591ddd00d60188035005e2f4488e8bb280af001c0d38081003e000c014855b0766002c2d285a90b9216341ee844900ca0a5402b800d10520cbc7a9919305e200d40748c4d185e08fc5774057803e002c2e4858d088e3bbc003403788022dea014c5a9003e00a42238449000e1094005858f0b9a16942e4803700ae003451c80f91566005c0eb82610d9a028c4df40578052007c027c4470426001a01bc01f0052111c22480070016163c2e685c9006e156c867809104c2259c02b80b7035a1784027405781e23bba027c01f0052111c00384250b96164c10c802b1d4e0f2201bc5810053000c00f83b30016169c2e685a90b9216342ad8fcf216e2d948678261002e00ac0128b85183e303c60d90c1181a304402b840f05ae0b445ee8c15032a09b42fc839b22b500962d385a50b5202e2001c01f0016169c2e685a50b521724001855b07a616340128fcf219e2e1413080b8804b002c2e4801f07a616342ad800703a2040c00381a10006007c1e9842f0016163c2e491932006072c0e3870f10e1000e00f83d30005003e00f83b30016003c6278aef1865003e00f83b302162bbc002cc3707fa30e2001c01f00160f3c1eb855b0b9216340148007085e169c2d285a9022a003c3d380250642039401b835100163fc400f83b3007a039403685ff0d2217242c684fd000600142068c7e800b007c1d9800b1fe2039403685f51f1a169c2d2810b07fa30e460f8bf104de2bbc1078005047e) (ReplayFast.packedGroup 6 0x18ea007c00500ee009c0018793006a157c2b18055002200841a4830d0ade090c2d589ed0ad20e4c39c80b9005206ec31d8501085e017c00a8019001e116400e82f704ce0184045402980060014008803500ee157c2b18793072602e4047808d0936017a013c02d006a157c01480271792273c53b897d012a2402016c035000a00b42b483130dea0002016c02700ee00d42b180550abe11140bc802d005e25fc0f78906805f00d42b1805500ee157c013844502f2275a016c0350ac6015403b855f004e11140bc81ff0172015454a82ed09362b54541402180f20084014c569000a0c4c01b80008043157c013802114d227342738eac804f001403b818a8023001403b818b0005001605c8077002200a4013802d005e015402180050abe1dbc02281ff158e139c56088931452260c21d8089041238ac1d08d50800b00bc02a80290006009c00880b900ee02dc2b282f1009a00ec39c821d000a1ccc25a883911f50116021802f00aa00b40088029017201dc2af876f0c26011c022809b136d011e307888312ea022414c817f049501161048229135e02644d04043805e015401684a70c2500be0148011004e15842b1802e805b010c01686128087009c00880770086157c2b1890f11a6218c037890c8087009c03d402d805202e401680430ac2014a021c011005200b4013802f810e0bc40ff8c12805b00b400880b900ee157c2b1849b00aa00bc46e8867127e022421d8043125a0e7c058849107423bc2021c5c5095a0e4c30e8c60805f3b6c060402d802202e405b855f0ac6237c4a388f100aa0e1c75540278052009c0014029802202e40218033005a0cb42b28167025e00a2016c02f008a018c0198011008602e418a85651d960abc19b80330022010c19e85b3017200b42e283a504ee1e0c02b40458022010c03b9127066e016a017c0330ba6173c0088043067a16cc05c807700aa1ccc01781ff0aca17143738207008a449c2aa85df067e012402889e3096e05d41c9805700b2028402e858b017e011a02ec58d01a608aa02cc077055a40ca028c07709ea3ca405780f08093173c03b84d3195a3ca407840458b0200442d9802f0172010c2b2873300aa2f241c98141045500be05c8011008600b62d98f5b0ac900a619e80b90b8a104a008c0110b5601e2008c0590006006c03b802d09ba278c05c873900520c2c03585690e2e1a140178079016a033430b8563064209f424d805504560042017c56900b2000c185801b00ee00b426e89e300521c5c013873900d602e42f085e30b020a443c5804504d20c8413e80790762031430c402d80b2000c185856900ee285c02e802d0efe10fa016c07700b2000c01685830552178419d81ce805b01dc2b4805900060c2c50b805d0ac6150402a80b90936006c03582510b1a00b405289c1018a014401782f7009100be234802f0a46201a016c0770ad2000c1858a170ac615042c685750e7200a401681a101790176035807480b30164035807700b701e454b8bc900b501462b18d86805b177c2f1833b0cb100a6035830b13d9008e03283aa8007008400180790b5601dc1cb877f0ef61822010c05d00f1000e03c856300f21dfc03c85ab0046059c31285c70172000c24d80290abe020c7a68581005a01b4010801100a21962036c3f1129d01460ff8055007e01c4098806d01260274048860f058a18ca016c0790046020c7a685810052157c0ff81670c4a02e424d805108ae115422791350042004401680710cb1020e03c85ab0046059c2af85c70172000c24d89e300ee1ecc3f8823b0e1e173c041844f050d020e266811b050d008e03c80231e9a013c041805d0fe1020e03b80b900f2000c2af83930b8a126c02a823b03c1013e2568078804701e425680790abe02e40018393093601542c085c5039208aa001c5ab00061a82010c0790abe0e4c2d580b900ee008c009802101420ae4027823b00bf0154039808a805300a4019c56300f100a601980770ad2014403c85ab13c608ec06d87ab019e22f4014858103cd00ce01980790b5602e404b85630186020a019c0790b56157c05c8917089e134c3da80330f0a132402f87fc81870194895408380f2157c1c98055012e020c51280c4812f15a403c8f850b1a0a840f3408380f2157c1c9805500a2020c01f808b8456025a041c79900f2097c150858303cd014603c85ab13c6157c05c808300a2079407e8455089e0de400b80c31e9a210c278808b073616042b1805501a203161158a86818701e42d5805100ee081c07e823100ba079c14690990fe215a422a86a10996174c26a858301ad011e71280470183235c46d88df0a7e237204fc09f1d4102fe3d587628173154c2ac8074807b0c2c2b4803d0001011606481ec800b00140224053800a014a05bc00516e9021e002880c80f700144894079800a00d45bc4075800a2dc4144895080df022402a8387060d01662d983371d7a1f3433182af061644cc035801b0f06068c02c815e806b001403c8005006a2334309806f1646155c32e862d00ea05c44df4075800a00d403784fd00b601ac5b8406f800a01bc03a8b6b00f6006c269800080f700143098035119a26fc026807b09a62d6a03dc00516e207d47498b5b0cb6197422786a70c5a1abc295838101c23ea407b814880eb001403a407980ee2daa037c005153d)) (q (ReplayFast.packedGroup 5 0xd602783928063000c4a94025896201e2009c1f30aba0432005c00b0006249a005c0790abe000c4fa863d0015003603c82ef001a004c00680410006249c03c8031001a158c0de80350abe009201ac00d000606f4309869d0cbe155c436403180f2003402083110c26059c24480470061009603c861302ce1224012403199722c4a006c0790abe01e40188563017206f430981670912010401a8049001a01341c08f790732391c10b8d9900720054462887b162d013603c80350172158c0b381410089003603c86130622010447782eb0dd600346724045808a3912006c6130082003201ac079017201042b18003037a07fc27290830642039c1ae82bf0cd200d2018c0790ac602e40de80410692013402881ff09ca420c18780e7054e0d746db8d0f10363a5c0188069185d014603c861303e6158c026804107263912026c08100f101161c08ceb008a00841178e4a809302e428a40398c26010401c4047839606f43098041105d009622f8cdd004a219a002c00500f101167238e45005a33aa021c3ab0df101060b68078807f080403c403b80f215641d740378abe01e201ac0351b6d004600d8d10800300440078000806b330c0168db8805f0ed402a402d87720152014c3bd00a9009e1df805480430f0c02a401d876e015200dc3c700a900561cf80548003132c000401182aa0002007c4d50001002e03f8b1c800b0f7c1f38f17008205040b38005016611e4437400587be0014007855903a6162c1f38f971e2e005c0a08167043600fc02a855f00ce002c00a801b002204fc50f401180aa157c24680111559006e0b3839f003a1bec2468aad0532006a00ec39f1dea200471f401b92da26540b5895a802b015400a839f0036123446a861d013d006e30e8ee0802b251c46f8921071212343e2400b8016004e00189328017157c002800f0ab2162c1ef83e71f2e05040b3800b155a0054008c997162e07c414c82151c79002e001855f000a003c2ac858b07be0f9c7cb8f17002e050410d803f00aa002c00d801d04122dbc0098010803b028c4008e5680370e1473e400b8006157c002800f0ab2162c0e983e71f2e3c5c00b814102ce086c0058b6f134201541ef8a4704121a9414c84e7070a389a005c005001e15641f38f17002e05040b3821b00aa0e245a180670036149c35f8641156a002c4b7401b841204fc61740159602264436b8a3680270e243e2401192ca129c4db400f8abe000c2ac858b07ce3c5c7cb803f002e004c02080850036050423d83df03a601545448a7314fe064c54c40058b5e0bb40a085c68007009c0018005061a004401a855f13da16ac39c800f1a72) (ReplayFast.packedGroup 4 0x162c00280530df2000402c800f801e0172000d009210e00040114017843a086c05d87ab0056361c021401582820012008c005009e00440058005091232e43094011802202e400a8031185e000c00b800b0c2603ec4444017841201f200ac00700be0872008c0390009001e01280058066001c0028049009a0062003c005000e162c63540078172001400382210022034c89880730f1e3aca002c005009a0122002c05b16ee016c4a98005002a02ec053805b12a600dc019803b0092014410d843d1b0e005c039801d0ea1005600a821d00a2012200ac05b12a6001661782090036019c02d8953006e00cc002804900a229344e58a5f008e00540f9838312f615a42c682f9144a391a00dc01b006616040088c6a8037016c4a98e25003600dc019867c803730bc27b84ed0a7a451200cc0330b1631ac00880d3226201cc75c8019005e1c2a008c01b004e12840088ec080370084003801b1a1d008675c80211a2d00a60c680ab1625009e11080291a2d007600e8d1104c63aca00ec01d004e343a006c00d17b101960ad807880c7003418e4061882601e202fc00d0ee901761ce807880b73c5403c4059801a458202bcf9900f10156176807880a7170403c40518b5e01e2026c5ad00f101262e38078808f00345164041801a2b2a01cc4b300f1))) (q (q (ReplayFast.packedGroup 3 0x191c84f400d805a089c74c40099a1e089c74b40018002001401c8015000e013c0288c6b00120034250804b008a0b6c6178953044600a4687400d800a00e400a86f9009e00fa004c005007200540278009001a0ebc01f86f8801b000405d806300c100260008005007200540278051055e012c17182e10df22bfc8924007806e0014027803900020144841832121aa0eb400486f9025e0004028858b083207fc0c380d9000e015c00f80ad00220b7403180cd0a120032008c219219e142402f400780020a3c86383f2800302e400280390006254c00880370002003c0ff4001806e001401a80070022005401b80171c4a) (ReplayFast.packedGroup 2 0x2d9a004c0010016000c01b80fb19ca2d02002c0050062001c3098037000626f4020822914bd001e309863d0061000602780a902720002002c0550003000c00280250172000406c800500720004226800500720054000858b045e001c0278489084200fc02289531c4a433c0db8009001a3444689806507de)) (q (ReplayFast.packedGroup 1 0x1c0018000800f000c309800516de004c018400180022c82002c0370012001c00280031191001600780048013184c0028007006e000c54c8009007a) (ReplayFast.packedGroup 0 0x1b80b9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27127 : (runProg 6 (evenMask 217) (s27127,get4 s27127 0) p27127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h54 h61 h64 h76 h80 h84 h90 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s27127 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z5388 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1931 38),Z6262,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4959,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5552 u29 29) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,(R u61 Z6611 61),Z2198,Z2198⟩,⟨Z3653,Z7614,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5105 u29 29) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1496 u125 125),(R Z5755 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6819 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4095⟩,⟨⟨Z687,(R (R (R Z5231 u29 29) u53 53) u117 117),Z687,Z687⟩,⟨Z1712,(R u61 Z5963 61),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7016,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4616 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R (R (R Z5414 u53 53) u63 63) u90 90) u117 117),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6386,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3441,Z7379,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z318 71),(R Z5012 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2267 u12 12),Z6690,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3725,Z7705,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z525 76),(R Z5152 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5782 u63 63),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u121 Z2548 121),Z6852,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5279 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1779,(R u61 Z6031 61),Z1779,Z1779⟩,⟨(R u121 Z2963 121),Z7094,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4382 u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5472 u63 63),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z6446,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3515,Z7517,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z338 7),Z5040,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5632,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6737,Z2332,Z2332⟩,⟨Z3784,(R Z7750 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1600,(R (R Z5806 u63 63) u107 107),Z1600,Z1600⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6904,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1829,Z6098,Z1829,Z1829⟩,⟨(R u116 Z3105 116),Z7146,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5499 u53 53) u117 117),Z1124,Z1124⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R u61 (R Z6539 u28 28) 61),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3572,Z7557,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5069 u53 53) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z5671 u63 63),Z1390,Z1390⟩,⟨Z2406,Z6761,Z2406,Z2406⟩,⟨Z3868,Z7799,Z3868,Z3868⟩⟩,⟨⟨Z649,(R Z5201 u90 90),Z649,Z649⟩,⟨(R u80 Z1649 80),Z5838,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6972 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1858 116),(R u61 Z6183 61),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7216,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4583,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R (R (R (R Z5393 u45 45) u53 53) u90 90) u117 117),Z926,Z926⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6278,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z3386,Z7278,Z3386,Z3386⟩⟩,⟨⟨(R u38 Z267 38),(R Z4965 u63 63),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1167 71),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨Z3672,Z7627,Z3672,Z3672⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5110 u29 29) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1530 126),(R Z5762 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2481,Z6835,Z2481,Z2481⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z696,Z5248,Z696,Z696⟩,⟨Z1726,Z5986,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7027,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4630 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5437,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z6402,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3454,Z7494,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z322 71),(R Z5020 u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z5596,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2282,Z6718,Z2282,Z2282⟩,⟨Z3758,Z7723,Z3758,Z3758⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1583,(R (R Z5790 u45 45) u107 107),Z1583,Z1583⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6859,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5287 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),Z6050,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7101,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4391 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4680 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5477 u53 53) u107 107) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2075 120),Z6478,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3528,(R Z7525 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z361 71),(R Z5046 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5639 u53 53) u117 117),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2344 u125 125),Z6743,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3823,(R Z7759 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z599,(R (R (R Z5179 u53 53) u84 84) u117 117),Z599,Z599⟩,⟨Z1606,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),Z1606,Z1606⟩,⟨(R u116 Z2645 116),Z6911,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4231⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5325 u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1839 u52 52),Z6118,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z3204 126),Z7154,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4439 u45 45)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4917 u53 53) u84 84) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1128,(R Z5515 u29 29),Z1128,Z1128⟩,⟨Z2167,(R Z6550 u28 28),Z2167,Z2167⟩,⟨Z3614,Z7580,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5075 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),(R (R (R Z5683 u45 45) u53 53) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2430,Z6795,Z2430,Z2430⟩,⟨Z3915,Z7812,Z3915,Z3915⟩⟩,⟨⟨Z657,(R Z5206 u90 90),Z657,Z657⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6979,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4290 u90 90)⟩,⟨⟨Z859,(R (R Z5362 u63 63) u90 90),Z859,Z859⟩,⟨(R u116 Z1864 116),(R u61 Z6199 61),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3317,Z7223,Z3317,Z3317⟩,(R (R Z4500 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4590 u45 45) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R (R Z5399 u53 53) u90 90) u117 117),Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z6362 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3413,Z7326,Z3413,Z3413⟩⟩,⟨⟨Z294,(R (R Z4978 u29 29) u63 63),Z294,Z294⟩,⟨(R u71 Z1174 71),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z6654,Z2247,Z2247⟩,⟨Z3696,Z7639,Z3696,Z3696⟩⟩,⟨⟨Z509,(R (R (R Z5123 u53 53) u84 84) u117 117),Z509,Z509⟩,⟨(R u126 Z1542 126),Z5768,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2489 80),(R Z6841 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,(R Z4118 u63 63)⟩,⟨⟨(R u7 Z719 7),(R Z5268 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨(R u121 Z2951 121),Z7049,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4643 u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1050,(R (R Z5450 u53 53) u117 117),Z1050,Z1050⟩,⟨(R u71 Z2022 71),Z6414,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3489,(R Z7502 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z327 71),(R Z5027 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5616 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),Z6723,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3763,(R Z7737 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5163 u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1589,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1589,Z1589⟩,⟨(R u116 Z2590 116),Z6869,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u80 Z787 80),Z5293,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1817 u107 107),(R u61 (R Z6063 u28 28) 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z3055 121),Z7121,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4407 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5486 u45 45),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3545,(R Z7530 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5058 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1372,(R (R Z5648 u53 53) u117 117),Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6750,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3858,Z7769,Z3858,Z3858⟩⟩,⟨⟨Z629,(R (R (R Z5188 u53 53) u84 84) u117 117),Z629,Z629⟩,⟨Z1633,(R (R (R Z5824 u45 45) u53 53) u117 117),Z1633,Z1633⟩,⟨Z2665,Z6946,Z2665,Z2665⟩,(R Z4254 u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5331 u29 29) u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,Z6138,Z1849,Z1849⟩,⟨(R u126 Z3208 126),Z7167,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4925,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1137 7),(R Z5530 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R Z6558 u28 28),Z2180,Z2180⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5083 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5691,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2443,Z6802,Z2443,Z2443⟩,⟨Z4062,Z7823,Z4062,Z4062⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5214 u45 45),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5858 u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6988,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨Z877,(R (R (R Z5378 u53 53) u90 90) u117 117),Z877,Z877⟩,⟨Z1908,Z6214,Z1908,Z1908⟩,⟨Z3333,(R Z7250 u28 28),Z3333,Z3333⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4598 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5407 u63 63) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R u61 Z6371 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3425,(R Z7357 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z298 u102 102),(R Z4990 u63 63),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R (R Z5576 u29 29) u63 63),Z1193,Z1193⟩,⟨Z2254,Z6674,Z2254,Z2254⟩,⟨Z3712,(R Z7690 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z517 u12 12),(R Z5136 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1558,(R (R Z5775 u53 53) u117 117),Z1558,Z1558⟩,⟨(R Z2501 u128 128),(R Z6845 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5273 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R u61 Z6015 61),Z1762,Z1762⟩,⟨(R u121 Z2956 121),(R Z7085 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4370 u29 29)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),Z5466,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2035,Z6430,Z2035,Z2035⟩,⟨Z3503,(R Z7512 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u90 90),(R (R Z5624 u63 63) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2323,Z6727,Z2323,Z2323⟩,⟨Z3778,(R Z7744 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R (R (R Z5168 u45 45) u53 53) u84 84) u117 117),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1594,(R (R Z5801 u63 63) u107 107),Z1594,Z1594⟩,⟨Z2611,Z6880,Z2611,Z2611⟩,(R (R (R Z4174 u53 53) u84 84) u117 117)⟩,⟨⟨(R u80 Z794 80),(R (R Z5299 u53 53) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7130 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,(R Z4416 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4719 u53 53) u63 63) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z5492,Z1116,Z1116⟩,⟨(R Z2131 u107 107),(R u61 Z6519 61),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3566,Z7547,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5065 u45 45) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,Z5666,Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z6756,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3862,Z7778,Z3862,Z3862⟩⟩,⟨⟨Z641,(R Z5195 u90 90),Z641,Z641⟩,⟨(R u80 Z1640 80),(R (R Z5831 u45 45) u63 63),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6962,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5336 u29 29) u53 53) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1854 116),Z6154,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3255,Z7202,Z3255,Z3255⟩,Z4476⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5546 u29 29),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6598,Z2187,Z2187⟩,⟨Z3645,Z7605,Z3645,Z3645⟩⟩,⟨⟨Z446,(R Z5096 u84 84),Z446,Z446⟩,⟨Z1485,(R Z5701 u63 63),Z1485,Z1485⟩,⟨(R Z2452 u107 107),Z6813,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z4076,Z7837,Z4076,Z4076⟩⟩,⟨⟨(R u80 Z682 80),Z5220,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5871 u53 53) u63 63) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2869,(R Z6996 u28 28),Z2869,Z2869⟩,(R Z4308 u90 90)⟩,⟨⟨Z897,(R (R Z5383 u90 90) u107 107),Z897,Z897⟩,⟨(R (R Z1922 u102 102) u117 117),(R u61 Z6231 61),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4575 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5390 u45 45) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z6266,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3382,Z7268,Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4960,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5553 u29 29) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6614,Z2207,Z2207⟩,⟨Z3656,Z7615,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5106 u29 29) u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1497 u125 125),(R (R (R Z5757 u53 53) u107 107) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6822,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z4098⟩,⟨⟨(R u80 Z689 80),Z5241,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u38 Z1718 38),Z5966,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7018,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4618 u63 63) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5425 u29 29),Z973,Z973⟩,⟨(R u71 Z2010 71),(R u61 Z6387 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3445,Z7388,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z319 71),Z5014,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R Z5589 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2279,Z6698,Z2279,Z2279⟩,⟨Z3729,Z7708,Z3729,Z3729⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5153 u53 53) u84 84) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1580,(R (R Z5784 u53 53) u117 117),Z1580,Z1580⟩,⟨(R Z2556 u117 117),Z6856,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z6034,Z1782,Z1782⟩,⟨(R (R u121 Z2964 121) u125 125),Z7096,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4670 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5473 u45 45) u107 107),Z1079,Z1079⟩,⟨(R u120 Z2062 120),Z6450,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z340 7),(R Z5041 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5634 u53 53) u117 117),Z1341,Z1341⟩,⟨Z2334,(R Z6738 u28 28),Z2334,Z2334⟩,⟨Z3786,(R Z7751 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5176 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1603,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1603,Z1603⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6905,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,Z4203⟩,⟨⟨(R u80 Z799 80),(R (R Z5319 u45 45) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1831,Z6102,Z1831,Z1831⟩,⟨(R u116 Z3106 116),Z7147,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4431⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z5502 u63 63),Z1125,Z1125⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z6542 u28 28),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3579,Z7558,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z398 1),(R Z5071 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R (R (R Z5676 u53 53) u107 107) u117 117),Z1391,Z1391⟩,⟨Z2408,Z6772,Z2408,Z2408⟩,⟨Z3875,Z7800,Z3875,Z3875⟩⟩,⟨⟨Z650,(R Z5202 u90 90),Z650,Z650⟩,⟨(R Z1654 u128 128),(R (R Z5839 u53 53) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6975,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R Z4282 u45 45) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z6190,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7217 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4584,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z5395 u45 45) u90 90),Z932,Z932⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨Z3388,Z7283,Z3388,Z3388⟩⟩,⟨⟨Z268,(R (R Z4970 u29 29) u107 107),Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R Z5559 u29 29) u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R u61 Z6639 61),Z2243,Z2243⟩,⟨Z3674,Z7629,Z3674,Z3674⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R (R Z5111 u29 29) u53 53) u84 84) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5764 u45 45) u53 53) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u80 Z2484 80),Z6836,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z4114⟩,⟨⟨Z703,(R Z5249 u107 107),Z703,Z703⟩,⟨(R u38 Z1729 38),(R Z5990 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7031,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4635 u45 45) u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5439 u53 53) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6406,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z324 71),(R Z5022 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R Z5597 u63 63),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2283 76),Z6719,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3759,Z7724,Z3759,Z3759⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5158 u84 84) u107 107),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1585,(R (R Z5791 u45 45) u107 107),Z1585,Z1585⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6864,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R (R Z4158 u45 45) u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z6054,Z1814,Z1814⟩,⟨(R u121 Z3045 121),Z7102,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4398 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5479 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 Z2076 120),Z6490,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3530,(R Z7526 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5050 u63 63),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5642 u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R Z2345 u125 125),Z6744,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3824,(R Z7760 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z621 u45 45),(R Z5181 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5819 u45 45) u53 53) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z6912,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4239 u53 53) u117 117)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5326 u63 63) u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1842 u52 52),Z6122,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z3205 126),Z7155,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4442⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4919 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R Z5522 u29 29),Z1129,Z1129⟩,⟨Z2171,(R u61 (R Z6551 u28 28) 61),Z2171,Z2171⟩,⟨Z3615,Z7581,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5685 u45 45),Z1427,Z1427⟩,⟨Z2435,(R Z6796 u28 28),Z2435,Z2435⟩,⟨(R Z3939 u107 107),Z7814,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5207 u63 63) u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5848 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),(R Z6982 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4291 u90 90)⟩,⟨⟨Z864,(R (R Z5373 u90 90) u107 107),Z864,Z864⟩,⟨Z1866,Z6202,Z1866,Z1866⟩,⟨Z3319,Z7224,Z3319,Z3319⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4594 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5401 u90 90),Z941,Z941⟩,⟨(R u7 Z1987 7),(R u61 (R Z6363 u28 28) 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3415,(R Z7333 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z295 u102 102),Z4985,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5570 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z6658,Z2248,Z2248⟩,⟨Z3707,(R Z7644 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z512,(R Z5125 u84 84),Z512,Z512⟩,⟨(R u126 Z1546 126),(R (R Z5770 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2493 80),(R Z6842 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,(R Z4119 u63 63)⟩,⟨⟨(R u7 Z720 7),(R Z5269 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u102 102),Z6006,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2952 121),Z7082,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4646 u45 45) u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z5452,Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z6418,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3495,Z7503,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5028 u63 63) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5618 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2288 76),Z6724,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3764,(R Z7741 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5164 u63 63) u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1590,(R Z5796 u107 107),Z1590,Z1590⟩,⟨(R u116 Z2598 116),Z6874,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u80 Z788 80),(R (R Z5294 u53 53) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R u121 Z3057 121),Z7123,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4408 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4706 u63 63),Z87,Z87⟩,⟨Z1110,(R (R Z5487 u45 45) u63 63),Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z6510,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3547,Z7539,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z366 71),(R Z5060 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R (R (R Z5649 u53 53) u63 63) u117 117),Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6751,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3859,Z7771,Z3859,Z3859⟩⟩,⟨⟨Z632,(R (R (R (R Z5189 u53 53) u63 63) u84 84) u117 117),Z632,Z632⟩,⟨Z1634,(R Z5826 u45 45),Z1634,Z1634⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6949 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4258 u29 29) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5332 u29 29) u45 45) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1850 116),Z6142,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z3209 126),(R Z7178 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4462⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4930,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5531 u29 29) u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R Z6566 u28 28),Z2183,Z2183⟩,⟨Z3619,(R Z7592 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,(R Z5692 u63 63),Z1476,Z1476⟩,⟨(R Z2448 u107 107),Z6803,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R Z4067 u29 29),Z7824,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩,⟨⟨(R u80 Z679 80),Z5215,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5859 u53 53) u63 63) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2856 120),(R Z6993 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨Z879,(R Z5380 u90 90),Z879,Z879⟩,⟨(R Z1919 u102 102),Z6218,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3339,(R Z7252 u28 28),Z3339,Z3339⟩,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4602 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5408 u53 53) u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3427,(R Z7358 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4998 u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5577 u29 29) u53 53) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2256,(R u61 Z6675 61),Z2256,Z2256⟩,⟨Z3713,(R Z7692 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5148 u84 84) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1559,Z5777,Z1559,Z1559⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5275,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1763 u102 102),Z6018,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2957 121),Z7088,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4371 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4659 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),Z5467,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z2041 38),Z6434,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3505,Z7513,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z332 71),(R Z5034 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5627 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6731,Z2325,Z2325⟩,⟨Z3780,(R Z7745 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5170 u45 45) u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1595,(R Z5802 u107 107),Z1595,Z1595⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,(R Z4182 u84 84)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5301,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1823,Z6086,Z1823,Z1823⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z7132 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,(R (R Z4418 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4720 u53 53) u63 63) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5495 u53 53) u117 117),Z1119,Z1119⟩,⟨Z2136,Z6522,Z2136,Z2136⟩,⟨Z3568,Z7548,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z370 71),(R Z5066 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3863,Z7787,Z3863,Z3863⟩⟩,⟨⟨Z644,(R Z5198 u90 90),Z644,Z644⟩,⟨Z1643,(R (R (R Z5833 u45 45) u53 53) u117 117),Z1643,Z1643⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6964,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5339 u29 29) u63 63) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1855,Z6170,Z1855,Z1855⟩,⟨Z3256,Z7204,Z3256,Z3256⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5547 u29 29) u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z6602,Z2188,Z2188⟩,⟨Z3647,Z7607,Z3647,Z3647⟩⟩,⟨⟨Z459,(R (R (R Z5098 u53 53) u84 84) u117 117),Z459,Z459⟩,⟨Z1487,(R (R Z5703 u53 53) u117 117),Z1487,Z1487⟩,⟨(R Z2453 u107 107),Z6814,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z4082,Z7843,Z4082,Z4082⟩⟩,⟨⟨Z683,(R Z5221 u63 63),Z683,Z683⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2877 u117 117),(R Z6997 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4310 u63 63) u90 90)⟩,⟨⟨Z909,(R (R Z5384 u90 90) u107 107),Z909,Z909⟩,⟨(R Z1923 u117 117),Z6238,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3355,Z7262,Z3355,Z3355⟩,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4576 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R Z5391 u45 45) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z6270,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨Z3384,Z7274,Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4962 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6626,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3658,Z7623,Z3658,Z3658⟩⟩,⟨⟨Z473,(R (R Z5108 u29 29) u84 84),Z473,Z473⟩,⟨(R Z1498 u125 125),(R Z5759 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6829 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z4099⟩,⟨⟨(R u80 Z692 80),(R (R Z5243 u53 53) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u38 Z1723 38),Z5974,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2914 120),Z7023,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4619 u63 63) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R (R (R Z5427 u29 29) u53 53) u117 117),Z976,Z976⟩,⟨(R u71 Z2012 71),Z6390,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5017 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5591,Z1222,Z1222⟩,⟨Z2280,Z6706,Z2280,Z2280⟩,⟨Z3756,Z7714,Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1581,(R (R (R Z5785 u53 53) u63 63) u117 117),Z1581,Z1581⟩,⟨Z2560,Z6857,Z2560,Z2560⟩,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5283 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z6038,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7099,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4387 u29 29) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5474 u107 107),Z1082,Z1082⟩,⟨(R u120 Z2064 120),(R Z6454 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3522,(R Z7523 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z341 7),Z5042,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨Z2336,Z6740,Z2336,Z2336⟩,⟨Z3789,(R Z7753 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5177 u63 63) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1604,(R (R Z5810 u63 63) u107 107),Z1604,Z1604⟩,⟨(R (R Z2638 u52 52) u59 59),(R Z6907 u28 28),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,Z4206⟩,⟨⟨(R u80 Z800 80),(R Z5321 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1833,Z6106,Z1833,Z1833⟩,⟨(R u116 Z3117 116),Z7149,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R Z5504 u53 53) u117 117),Z1126,Z1126⟩,⟨(R (R Z2162 u46 46) u58 58),(R u61 (R Z6543 u28 28) 61),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3609,Z7561,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5072 u63 63) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z5678 u107 107),Z1392,Z1392⟩,⟨(R Z2423 u45 45),Z6775,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3881,Z7804,Z3881,Z3881⟩⟩,⟨⟨Z651,(R Z5203 u90 90),Z651,Z651⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6976,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1861 116),(R Z6194 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7220,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4586 u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R (R (R Z5396 u45 45) u63 63) u90 90),Z935,Z935⟩,⟨(R u7 Z1981 7),Z6354,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3390,Z7287,Z3390,Z3390⟩⟩,⟨⟨Z287,(R Z4973 u29 29),Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z6642,Z2244,Z2244⟩,⟨Z3677,(R Z7633 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z484,(R Z5120 u84 84),Z484,Z484⟩,⟨(R u126 Z1536 126),(R Z5766 u45 45),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2485,(R Z6839 u28 28),Z2485,Z2485⟩,Z4115⟩,⟨⟨Z705,(R (R Z5254 u53 53) u117 117),Z705,Z705⟩,⟨Z1746,(R u61 (R Z5991 u28 28) 61),Z1746,Z1746⟩,⟨(R (R u120 Z2928 120) u128 128),Z7039,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4636 u45 45) u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5442 u63 63),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z6410 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3456,Z7497,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z325 71),(R Z5023 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R (R Z5613 u53 53) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2284 76),Z6720,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3760,Z7727,Z3760,Z3760⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5159 u84 84) u107 107),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1586,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),Z1586,Z1586⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6865,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4160 u45 45) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5290 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),Z6058,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z3046 121),Z7103,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4690 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5480 u63 63) u107 107),Z1103,Z1103⟩,⟨(R Z2078 u102 102),(R Z6494 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3531,(R Z7527 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5052 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,(R (R Z5643 u53 53) u117 117),Z1368,Z1368⟩,⟨(R Z2346 u125 125),Z6745,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3830,(R Z7763 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5182 u63 63) u84 84),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5821 u45 45),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6920,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4246⟩,⟨⟨(R u80 Z804 80),(R (R Z5327 u29 29) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1845,(R Z6130 u28 28),Z1845,Z1845⟩,⟨(R u126 Z3206 126),Z7158,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4446⟩⟩,⟨⟨⟨Z164,(R (R Z4920 u63 63) u84 84),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5525 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z6554 u28 28),Z2173,Z2173⟩,⟨Z3616,Z7584,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),Z5688,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2437,Z6799,Z2437,Z2437⟩,⟨(R Z4050 u84 84),Z7818,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5212,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z5849 u53 53) u63 63) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,Z6985,Z2825,Z2825⟩,(R Z4294 u90 90)⟩,⟨⟨Z873,(R Z5375 u90 90),Z873,Z873⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨Z3324,Z7244,Z3324,Z3324⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4595 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R (R (R Z5404 u53 53) u90 90) u117 117),Z954,Z954⟩,⟨(R u7 Z1990 7),Z6366,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4987 u53 53) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1177,(R Z5572 u29 29),Z1177,Z1177⟩,⟨Z2250,Z6662,Z2250,Z2250⟩,⟨Z3708,(R Z7648 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z514 u12 12),(R Z5128 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1547 u90 90),Z5772,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u80 Z2495 80),(R Z6843 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),Z6010,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2953 121),Z7083,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4647 u45 45) u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R Z5453 u63 63),Z1054,Z1054⟩,⟨Z2024,Z6422,Z2024,Z2024⟩,⟨Z3498,Z7505,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z329 71),(R Z5029 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u107 107),Z6725,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3775,(R Z7742 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5165 u45 45) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1591,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1591,Z1591⟩,⟨(R u116 Z2599 116),Z6875,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5296,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨(R Z3069 u107 107),Z7124,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4414 u29 29)⟩⟩,⟨⟨⟨Z88,(R (R Z4715 u53 53) u117 117),Z88,Z88⟩,⟨Z1113,Z5488,Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3550,Z7541,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z367 71),(R Z5063 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,(R Z5663 u107 107),Z1374,Z1374⟩,⟨(R u126 Z2384 126),Z6753,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3860,Z7772,Z3860,Z3860⟩⟩,⟨⟨Z635,(R (R Z5192 u63 63) u84 84),Z635,Z635⟩,⟨(R u80 Z1635 80),(R (R Z5827 u45 45) u63 63),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2694 116),Z6955,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4259 u29 29) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5333 u29 29) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z6146,Z1851,Z1851⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7179,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4466 u63 63)⟩⟩,⟨⟨⟨Z194,Z4931,Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R Z5542 u29 29) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z6578,Z2185,Z2185⟩,⟨Z3620,(R Z7593 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z436,(R (R Z5086 u84 84) u90 90),Z436,Z436⟩,⟨Z1481,(R (R Z5694 u53 53) u117 117),Z1481,Z1481⟩,⟨(R Z2449 u107 107),(R Z6808 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4070,Z7827,Z4070,Z4070⟩⟩,⟨⟨(R u80 Z680 80),Z5216,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),(R (R Z5864 u53 53) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2859 120),(R Z6994 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4306 u90 90)⟩,⟨⟨Z882,(R (R Z5381 u63 63) u90 90),Z882,Z882⟩,⟨(R (R Z1920 u102 102) u117 117),Z6222,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3351,(R Z7253 u28 28),Z3351,Z3351⟩,(R Z4558 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4614 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5411 u63 63) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6378,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3428,Z7367,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z314 7),Z5000,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R (R Z5580 u29 29) u63 63),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,Z6678,Z2259,Z2259⟩,⟨Z3715,(R Z7693 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z520 76),(R Z5150 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1574 u29 29),(R Z5778 u63 63),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),Z6848,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5276 u63 63),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1764 u102 102),Z6026,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4374 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R (R Z5469 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z2043 38),(R u61 Z6435 61),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3509,Z7514,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z333 71),Z5037,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z5628 u45 45) u53 53) u117 117),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2326,Z6734,Z2326,Z2326⟩,⟨Z3782,(R Z7747 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5171 u45 45) u63 63) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1597,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1597,Z1597⟩,⟨Z2632,Z6895,Z2632,Z2632⟩,(R Z4184 u84 84)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5302 u63 63),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1825,(R u61 Z6087 61),Z1825,Z1825⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7133 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R (R Z4419 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4730 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z5497,Z1121,Z1121⟩,⟨Z2151,(R Z6534 u28 28),Z2151,Z2151⟩,⟨Z3569,Z7549,Z3569,Z3569⟩⟩,⟨⟨Z387,(R Z5067 u84 84),Z387,Z387⟩,⟨Z1388,(R (R Z5668 u53 53) u117 117),Z1388,Z1388⟩,⟨(R Z2396 u102 102),Z6759,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3864,Z7791,Z3864,Z3864⟩⟩,⟨⟨Z646,(R (R Z5199 u90 90) u107 107),Z646,Z646⟩,⟨(R u80 Z1644 80),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2700 116),Z6965,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4268 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5344 u45 45) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1856 116),Z6178,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z3257,Z7209,Z3257,Z3257⟩,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5549 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6606,Z2194,Z2194⟩,⟨Z3649,Z7608,Z3649,Z3649⟩⟩,⟨⟨(R Z461 u12 12),(R Z5100 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1490,(R (R (R Z5704 u53 53) u63 63) u117 117),Z1490,Z1490⟩,⟨Z2454,Z6815,Z2454,Z2454⟩,⟨(R Z4086 u107 107),Z7845,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z684,(R Z5225 u29 29),Z684,Z684⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7009,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4311 u63 63) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5385 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),Z6246,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3357,Z7265,Z3357,Z3357⟩,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5392 u45 45) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6274,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z3385,Z7275,Z3385,Z3385⟩⟩,⟨⟨Z247,Z4964,Z247,Z247⟩,⟨(R u71 Z1165 71),(R (R Z5557 u29 29) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2213 u41 41) u59 59),Z6634,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3668,Z7624,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5109 u29 29) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1499 u125 125),(R (R Z5760 u63 63) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6832,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z4102⟩,⟨⟨(R u80 Z693 80),(R Z5246 u63 63),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u38 Z1724 38),Z5978,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7026,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4338 u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4627 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5429 u29 29),Z982,Z982⟩,⟨(R u71 Z2013 71),Z6398,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3452,Z7493,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z321 71),Z5019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R (R Z5594 u53 53) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2281 76),Z6717,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3757,Z7715,Z3757,Z3757⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5156 u63 63) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1582,(R (R Z5789 u45 45) u107 107),Z1582,Z1582⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6858,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4151 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5285 u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z6046,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7100,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4390 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4679 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5475 u107 107),Z1088,Z1088⟩,⟨(R u120 Z2073 120),Z6462,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3524,(R Z7524 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5043 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5638,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R Z2342 u125 125),Z6741,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3818,(R Z7754 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u76 Z596 76),(R Z5178 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1605,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1605,Z1605⟩,⟨(R u116 Z2643 116),Z6909,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4227⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1836,Z6114,Z1836,Z1836⟩,⟨(R Z3120 u128 128),Z7153,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4438 u45 45)⟩⟩,⟨⟨⟨Z141,(R Z4915 u84 84),Z141,Z141⟩,⟨Z1127,(R (R (R Z5505 u53 53) u63 63) u117 117),Z1127,Z1127⟩,⟨Z2164,(R Z6546 u28 28),Z2164,Z2164⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5073 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R (R Z5679 u63 63) u107 107),Z1393,Z1393⟩,⟨Z2429,Z6794,Z2429,Z2429⟩,⟨(R Z3903 u84 84),Z7808,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z652,(R (R (R Z5204 u53 53) u90 90) u117 117),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5842 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6978,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5361 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1863 116),(R u61 (R Z6195 u28 28) 61),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z3263 u125 125),Z7222,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R Z4498 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4587 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5397 u90 90),Z938,Z938⟩,⟨(R u7 Z1984 7),Z6358,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3412,Z7324,Z3412,Z3412⟩⟩,⟨⟨Z290,(R (R (R Z4975 u29 29) u53 53) u117 117),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5566 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z6650,Z2245,Z2245⟩,⟨Z3691,Z7636,Z3691,Z3691⟩⟩,⟨⟨(R Z491 u90 90),(R Z5121 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5767 u45 45) u63 63),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2487 80),(R Z6840 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z4116⟩,⟨⟨(R u7 Z716 7),Z5256,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5998,Z1752,Z1752⟩,⟨(R u121 Z2949 121),Z7046,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4354 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4642 u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),Z5447,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2021 71),(R u61 (R Z6411 u28 28) 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3458,Z7501,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),Z5615,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2286 76),(R Z6721 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3762,(R Z7734 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1588,(R (R Z5794 u45 45) u107 107),Z1588,Z1588⟩,⟨(R u116 Z2589 116),Z6866,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5292,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1816 u107 107),(R Z6062 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3048 121),Z7107,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4402 u29 29)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4695 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3533,(R Z7528 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5053 u53 53) u63 63) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z5646 u63 63),Z1369,Z1369⟩,⟨(R Z2347 u125 125),Z6747,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3854,(R Z7767 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z628,(R (R (R Z5183 u53 53) u84 84) u117 117),Z628,Z628⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5822 u45 45) u63 63),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6926,Z2658,Z2658⟩,Z4248⟩,⟨⟨(R u80 Z808 80),(R (R Z5330 u29 29) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u116 Z1847 116),Z6134,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z3207 126),Z7163,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4447⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4921 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5528 u29 29) u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R u61 (R Z6555 u28 28) 61),Z2177,Z2177⟩,⟨Z3617,(R Z7589 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5081 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),(R (R Z5689 u53 53) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2441,Z6801,Z2441,Z2441⟩,⟨(R Z4058 u90 90),Z7820,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5213 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5856 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2849 u53 53) u56 56) u63 63),Z6987,(R (R (R Z2849 u53 53) u56 56) u63 63),(R (R (R Z2849 u53 53) u56 56) u63 63)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨Z875,(R Z5376 u90 90),Z875,Z875⟩,⟨(R (R Z1897 u45 45) u53 53),Z6210,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩,(R Z4510 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4596 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5406 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6370,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3424,(R Z7355 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z297 u102 102),Z4989,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,(R (R (R Z5573 u29 29) u53 53) u117 117),Z1182,Z1182⟩,⟨Z2253,Z6670,Z2253,Z2253⟩,⟨Z3710,(R Z7689 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z515 u12 12),(R Z5132 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨(R u80 Z2498 80),(R Z6844 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5272,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),Z6014,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4366 u63 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4650,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z5464 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨Z3501,Z7508,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z330 71),(R Z5030 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5623 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2322,Z6726,Z2322,Z2322⟩,⟨Z3776,(R Z7743 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5167 u45 45) u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1592,(R Z5800 u107 107),Z1592,Z1592⟩,⟨(R u116 Z2602 116),Z6878,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5298,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1820,Z6078,Z1820,Z1820⟩,⟨Z3071,(R Z7129 u28 28),Z3071,Z3071⟩,(R Z4415 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4716 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5490 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6518,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3564,Z7542,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5064 u84 84) u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1375,Z5665,Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R Z6754 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3861,Z7777,Z3861,Z3861⟩⟩,⟨⟨Z637,(R Z5193 u90 90),Z637,Z637⟩,⟨(R u80 Z1638 80),(R Z5830 u45 45),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2695 116),Z6960,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5334 u29 29) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1852 116),Z6150,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3254,Z7185,Z3254,Z3254⟩,Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4933 u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5545 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z6586,Z2186,Z2186⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z440,(R (R (R Z5087 u63 63) u84 84) u90 90),Z440,Z440⟩,⟨Z1484,Z5696,Z1484,Z1484⟩,⟨(R Z2450 u107 107),Z6811,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z4074,Z7834,Z4074,Z4074⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5218 u53 53) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5865 u53 53) u63 63) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2860 120),(R Z6995 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4307 u90 90)⟩,⟨⟨Z887,(R (R (R Z5382 u45 45) u90 90) u107 107),Z887,Z887⟩,⟨(R (R Z1921 u102 102) u117 117),Z6230,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩,(R Z4559 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4615 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5413 u53 53) u90 90) u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),Z6382,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3430,Z7370,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z317 7),(R Z5001 u63 63),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5582 u29 29) u53 53) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2265 u12 12),Z6686,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3716,(R Z7696 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z522 76),(R Z5151 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1576 u29 29) u63 63),(R (R Z5779 u53 53) u117 117),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨(R u121 Z2542 121),Z6849,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4134 u29 29) u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5277 u45 45) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1773,Z6030,Z1773,Z1773⟩,⟨(R u121 Z2962 121),Z7091,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4375 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4667,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5471,Z1076,Z1076⟩,⟨(R u38 Z2045 38),Z6438,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3512,Z7515,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5038 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5630 u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3783,(R Z7749 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5172 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1598,(R Z5805 u107 107),Z1598,Z1598⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6896,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,(R (R Z4186 u63 63) u84 84)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5308 u53 53) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1827,Z6090,Z1827,Z1827⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7145,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5498 u63 63),Z1123,Z1123⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6538 u28 28),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3570,Z7554,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z389 1),(R Z5068 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,⟨Z3866,Z7798,Z3866,Z3866⟩⟩,⟨⟨Z647,(R (R Z5200 u45 45) u90 90),Z647,Z647⟩,⟨(R u80 Z1646 80),(R (R Z5837 u45 45) u63 63),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6970,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4274 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5346 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z6182,Z1857,Z1857⟩,⟨(R (R Z3258 u125 125) u128 128),Z7211,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5550 u29 29) u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6610,Z2196,Z2196⟩,⟨Z3651,Z7613,Z3651,Z3651⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5101 u63 63) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1495 u125 125),(R Z5754 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2459,Z6818,Z2459,Z2459⟩,(R Z4091 u45 45)⟩,⟨⟨Z686,(R Z5229 u29 29),Z686,Z686⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R u120 Z2908 120),Z7012,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4314 u29 29)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1928 38),(R Z6254 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3359,Z7266,Z3359,Z3359⟩,Z4567⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27127 ok27127)
