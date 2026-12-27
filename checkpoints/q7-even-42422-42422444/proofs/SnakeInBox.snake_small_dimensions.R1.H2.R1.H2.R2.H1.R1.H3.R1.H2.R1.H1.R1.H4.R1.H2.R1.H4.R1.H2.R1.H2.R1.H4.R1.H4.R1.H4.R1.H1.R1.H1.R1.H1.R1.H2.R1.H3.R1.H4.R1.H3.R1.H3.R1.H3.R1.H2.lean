import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s30485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6442778648) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 981890277923422272) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107586579) (lf 7231871349203642138632) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 7305793463174249873470) (lf 3326223) (lf 3326223))) (node (node (lf 79174032212100) (lf 125352379449368) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307581975) (lf 125351439925344) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 828759097855049740) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 5570207763) (lf 819749698234925100) (lf 5570207763) (lf 5570207763)) (node (lf 869299194305118384) (lf 138001863180310) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1957999) (lf 891797393312530454) (lf 1957999) (lf 1957999)) (lf 9060483083)) (node (node (lf 2885984291) (lf 1144014369366540342) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 138004682702958) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007675) (lf 6272640672762163413028) (lf 1007675) (lf 1007675)) (lf 100064887242806))) (node (node (node (lf 1204359) (lf 918834384642424856) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 9371972915721065496640) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909905995) (lf 7231979435594699227144) (lf 52232909905995) (lf 52232909905995)) (lf 3162407)) (node (node (lf 5167751181) (lf 1144008871808172072) (lf 5167751181) (lf 5167751181)) (node (lf 1107989974287311014) (lf 1130494775062216712) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1892455) (lf 101165002047508) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 10256632915856606773254) (lf 94566053642284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 1130517866014703642) (lf 13624713411) (lf 13624713411)) (node (lf 1958097) (lf 909823886718533654) (lf 1958097) (lf 1958097)) (lf 126450682494987)) (node (node (lf 3020234789) (lf 1144014369366736950) (lf 3020234789) (lf 3020234789)) (node (lf 114912724082885) (lf 1130517869235929162) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153058959399813308) (lf 8191264186018032074788) (lf 1153058959399813308) (lf 1153058959399813308)) (lf 139646432919563))) (node (node (node (lf 2483134469) (lf 105557948629016) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 139646433230920) (lf 16040452263) (lf 16040452263)) (node (lf 6241869901) (lf 828743704692031500) (lf 6241869901) (lf 6241869901)) (lf 3244337)) (node (node (lf 1695889) (lf 981890277923356712) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 1130494775330652172) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 6494001592850987663380) (lf 15503777959) (lf 15503777959)) (lf 3457387)) (node (node (lf 221205) (lf 94566053838892) (lf 221205) (lf 221205)) (node (lf 1026932878448541828) (lf 138001058676774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811091) (lf 999913472794427414) (lf 811091) (lf 811091)) (lf 119856096297000)) (node (node (lf 56628540153895) (lf 1144019866924613690) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 2105599) (lf 7674755353052736733222) (lf 2105599) (lf 2105599)) (lf 1026932874555457612))) (node (node (node (lf 73735) (lf 112156629106712) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 9371972922318135263308) (lf 1466419) (lf 1466419)) (node (lf 14967070927) (lf 6272586616372495335436) (lf 14967070927) (lf 14967070927)) (lf 3211583)) (node (node (lf 139273) (lf 119853881704488) (lf 139273) (lf 139273)) (node (lf 864796144030826654) (lf 1130500273425743892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 109412288176133265261609002) (lf 882806691967041556) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321)) (node (node (lf 6375596055) (lf 1026920777309962294) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142137864) (lf 1130525563669954602) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523800631) (lf 7453250302382673575962) (lf 8523800631) (lf 8523800631)) (lf 94567060553772)) (node (node (lf 1333091880732508168) (lf 1035947767908483130) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 936823494652641288) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 7453367408067613327408) (lf 3383707) (lf 3383707)) (lf 9329115232)))) (node (node (node (node (lf 155659) (lf 8053391384) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 918839883542921280) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613973) (lf 828755799051681800) (lf 1613973) (lf 1613973)) (node (lf 3277079) (lf 8191246189211708604484) (lf 3277079) (lf 3277079))) (node (node (lf 106507) (lf 139646433312792) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 8053932128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 882806691430170636) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 10403094675) (lf 94564442914860) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119024) (lf 138003608223766) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69826438291535) (lf 101166075904022) (lf 69826438291535) (lf 69826438291535)) (lf 9328607256)) (node (node (lf 11208532131) (lf 918834386655871030) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 1130517868430622782) (lf 44535388921925) (lf 44535388921925)) (node (lf 893021) (lf 828755800930730020) (lf 893021) (lf 893021)) (lf 119852807700491))) (node (node (node (lf 1335435) (lf 100062672109592) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 112156629106760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357961242) (lf 8781532959386884407304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863)) (node (node (lf 774698310208405636) (lf 100062001020968) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12886417590) (lf 138001058430984) (lf 12886417590) (lf 12886417590)) (node (lf 61029808136231) (lf 999880487445118996) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1677893641) (lf 8412634126500250615852) (lf 1677893641) (lf 1677893641)) (node (lf 1017924579749298371) (lf 1130496975964553252) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1941681) (lf 111063023042582) (lf 1941681) (lf 1941681)) (lf 9329000472)) (node (node (lf 6778363941) (lf 9371981917422762115126) (lf 6778363941) (lf 6778363941)) (node (lf 121510062301381) (lf 1130534362313244752) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826975096895) (lf 828759099599880230) (lf 69826975096895) (lf 69826975096895)) (lf 105562176946240))) (node (node (node (lf 9463472261) (lf 1026926274868150296) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 8053932104) (lf 35737416605737) (lf 35737416605737)) (node (lf 761933) (lf 7453151215494289850380) (lf 761933) (lf 761933)) (lf 3424565)) (node (node (lf 1302663) (lf 6443040808) (lf 1302663) (lf 1302663)) (node (lf 34638576148511) (lf 1130507969470382092) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 7453232284685629177876) (lf 135805189808295) (lf 135805189808295)) (lf 3309935)) (node (node (lf 172045) (lf 9371972904725949218860) (lf 172045) (lf 172045)) (node (lf 12027628456416746422278) (lf 1130514568285077542) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056439) (lf 828752501724708890) (lf 2056439) (lf 2056439)) (lf 9329000488)) (node (node (lf 10847144912192706764806) (lf 7114129466) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 909828291207708714) (lf 3187075) (lf 3187075)) (lf 119856096346202))) (node (node (node (lf 1122439) (lf 1144026463994478616) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 1026940568519573594) (lf 3959873587) (lf 3959873587)) (node (lf 17114587343) (lf 7305604284502109274124) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 663569) (lf 7114326056) (lf 663569) (lf 663569)) (node (lf 9371810785588483047582) (lf 1130512368053829652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315742821) (lf 7305793440084505690132) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 14966841503) (lf 1144014369366425654) (lf 14966841503) (lf 14966841503)) (node (lf 50032947060803) (lf 1130507971886301232) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114783927) (lf 855785094605422618) (lf 17114783927) (lf 17114783927)) (lf 1144008872412823596)) (node (node (lf 10994520700901422022666) (lf 125351037239354) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1712209) (lf 6272586614173472079880) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681)) (lf 1144039658134208523)))) (node (node (node (node (lf 548883) (lf 918828887084204056) (lf 548883) (lf 548883)) (node (lf 103915728511147) (lf 981890278326222912) (lf 103915728511147) (lf 103915728511147)) (node (lf 2023623) (lf 7453277314084833198088) (lf 2023623) (lf 2023623)) (lf 3244315)) (node (node (lf 1155211) (lf 864785690750451752) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 1144039658134257764) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134568224772871192612) (lf 7305766414088694906892) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211601)) (node (node (lf 1220629) (lf 864785693569187884) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 1130496975293464602) (lf 5033730115) (lf 5033730115)) (node (lf 17114718439) (lf 792724797103849494) (lf 17114718439) (lf 17114718439)) (lf 9060286488)) (node (node (lf 11476983971) (lf 8412697182392592056374) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1130514570298343492) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056413) (lf 7010555471708161441828) (lf 2056413) (lf 2056413)) (lf 125353654517818))) (node (node (node (lf 1597603) (lf 112155286781976) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 119853210615880) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 8781559980984648679432) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 918828891447050372) (lf 4832313384) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400238163494748198) (lf 6272586620770541846548) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539301)) (node (node (lf 6107389979) (lf 9371864818334892130348) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512800755716) (lf 1130512369127571492) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1712305) (lf 936853181466918934) (lf 1712305) (lf 1712305)) (lf 139647037456408)) (node (node (lf 94569074278532) (lf 105557948629050) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 6051162634893771505672) (lf 130305886822541) (lf 130305886822541)) (node (lf 14093884496544902398014) (lf 891813892429758502) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 112159514787912))) (node (node (node (lf 10000375941) (lf 112155286896664) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381381648) (lf 981896876067078220) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1826911) (lf 747674506507763724) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 1695903) (lf 139646433034280) (lf 1695903) (lf 1695903)) (node (lf 11732696719620923932702) (lf 1130517865075179532) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 61030211084363) (lf 7231889370199221420052) (lf 61030211084363) (lf 61030211084363)) (lf 3391859)) (node (node (lf 253979) (lf 94566053920812) (lf 253979) (lf 253979)) (node (lf 15503777987) (lf 1130500274902138922) (lf 15503777987) (lf 15503777987)) (node (lf 2056371) (lf 6494001596149522546714) (lf 2056371) (lf 2056371)) (lf 819749699509993516)) (node (node (lf 1035923583015338118) (lf 112156629106746) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 8191020976244990836744) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 7674755355251759988778) (lf 3252619) (lf 3252619)) (lf 119856096542810))) (node (node (node (lf 40134926016521) (lf 119854821228568) (lf 40134926016521) (lf 40134926016521)) (node (lf 20669939748) (lf 1026940569861783642) (lf 20669939748) (lf 20669939748)) (node (lf 6510321745) (lf 7453223273088327909388) (lf 6510321745) (lf 6510321745)) (lf 3178821)) (node (node (lf 14026940557) (lf 8053932072) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028272) (lf 1130534358286712852) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693613) (lf 7453376399873705295892) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 204817) (lf 8412580088802280210486) (lf 204817) (lf 204817)) (node (lf 99739700883462732043010058) (lf 1130517867491098672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 25233924214) (lf 7453340374375221149722) (lf 25233924214) (lf 25233924214)) (lf 864791188308672523)) (node (node (lf 783720904639398026) (lf 139646433230906) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 7453178234893030866952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 909834889216999492) (lf 3244301) (lf 3244301)) (lf 9329115242)))) (node (node (node (node (lf 1138821) (lf 94566053412888) (lf 1138821) (lf 1138821)) (node (lf 103915460059277) (lf 105560230592576) (lf 103915460059277) (lf 103915460059277)) (node (lf 52233044189211) (lf 909828288926007304) (lf 52233044189211) (lf 52233044189211)) (lf 3244321)) (node (node (lf 1155085) (lf 1026915279751708712) (lf 1155085) (lf 1155085)) (node (lf 855785096552530086) (lf 1130484879457419272) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 125909316706469) (lf 8781559983183671934988) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 10000416900) (lf 94564443029548) (lf 10000416900) (lf 10000416900)) (node (lf 6644359235) (lf 1130511268944838682) (lf 6644359235) (lf 6644359235)) (node (lf 140203773452495) (lf 936839987327189014) (lf 140203773452495) (lf 140203773452495)) (lf 6442647563)) (node (node (lf 15235113123) (lf 9371927874227233570870) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1130514570432561222) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105533) (lf 936849888569327652) (lf 2105533) (lf 2105533)) (lf 9060565050))) (node (node (node (lf 1409359877) (lf 126450682773528) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 1144034160575987784) (lf 11745452199) (lf 11745452199)) (node (lf 1126020867820175514) (lf 6051198665889813790732) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457325)) (node (node (lf 1187979) (lf 125351036928040) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957843482) (lf 1130484879725854732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007335) (lf 7453178241490100633620) (lf 15504007335) (lf 15504007335)) (lf 3457383)) (node (node (lf 86871821664394) (lf 981879283881033772) (lf 86871821664394) (lf 86871821664394)) (node (lf 15369609413) (lf 1130534359360454692) (lf 15369609413) (lf 15369609413)) (node (lf 974947) (lf 909835981346619414) (lf 974947) (lf 974947)) (lf 3892641803)) (node (node (lf 1026915284114751620) (lf 1026926274868150330) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 7453115184498247565320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445881521099734106334) (lf 1071957877524906022) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 9329115208))) (node (node (node (lf 13221666949) (lf 126450682888216) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 112158239883340) (lf 12953460909) (lf 12953460909)) (node (lf 69825364451359) (lf 936825693675896844) (lf 69825364451359) (lf 69825364451359)) (lf 3359035)) (node (node (lf 1140957193) (lf 112157300195368) (lf 1140957193) (lf 1140957193)) (node (lf 140200686117039) (lf 1130488178797658132) (lf 140200686117039) (lf 140200686117039)) (node (lf 61030076801067) (lf 7305703368091958116372) (lf 61030076801067) (lf 61030076801067)) (lf 3424633)) (node (node (lf 2080595991) (lf 100060390441014) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1130511270018580522) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523817079) (lf 6494019610548032061466) (lf 8523817079) (lf 8523817079)) (lf 918828891312324652)) (node (node (lf 22542605918217) (lf 112158239719482) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 101164196741128) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 909828291610361904) (lf 3350935) (lf 3350935)) (lf 126450683084811))) (node (node (node (lf 79791760605864921497911300) (lf 7114326040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 9371981937213971415130) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 7453232280287582666764) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 936845489248239752) (lf 8043600165833586163756) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 141300197744825) (lf 138000118136854) (lf 141300197744825) (lf 141300197744825)) (node (lf 1941677) (lf 738675003700232214) (lf 1941677) (lf 1941677)) (lf 3441023)) (node (node (lf 6510092313) (lf 981884780365283382) (lf 6510092313) (lf 6510092313)) (node (lf 120410416455883) (lf 138001998348358) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056315) (lf 7674737332057157451802) (lf 2056315) (lf 2056315)) (lf 100064887046198)) (node (node (lf 95668988559498) (lf 1144040757645852730) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448525) (lf 828752500516749320) (lf 14027448525) (lf 14027448525)) (node (lf 3211535) (lf 936857586492899398) (lf 3211535) (lf 3211535)) (lf 100059182333976))))) (node (node (node (node (node (lf 155653) (lf 125351036780568) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1026926274868215872) (lf 24741897609229) (lf 24741897609229)) (node (lf 1522266157645053970) (lf 7453232278088559411208) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 3162391) (lf 7453376422963449479230) (lf 3162391) (lf 3162391))) (node (node (lf 9195012228) (lf 1144039658134208536) (lf 9195012228) (lf 9195012228)) (node (lf 65425170161703) (lf 125352379449440) (lf 65425170161703) (lf 65425170161703)) (node (lf 15504007363) (lf 7305703363693911605260) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 1812127763) (lf 864785690750566444) (lf 1812127763) (lf 1812127763)) (node (lf 9445602264933595545776) (lf 138001997414422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438324327) (lf 909811792090447894) (lf 69826438324327) (lf 69826438324327)) (lf 9060024344)) (node (node (lf 2886000675) (lf 918834385984782390) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 1130511271360757822) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2089211) (lf 828753601907441700) (lf 2089211) (lf 2089211)) (lf 105557411708939))) (node (node (node (lf 1335431) (lf 100062001020952) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 105561170198592) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905947) (lf 7453340364479616499720) (lf 52232909905947) (lf 52232909905947)) (lf 3211559)) (node (node (lf 81000834017446539126980612) (lf 100059450884136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161190) (lf 1130496974085505032) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 61029808365607) (lf 891794094777614356) (lf 61029808365607) (lf 61029808365607)) (lf 3490145)) (node (node (lf 1677910037) (lf 1144008871808401452) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1130525562596212762) (lf 13624729795) (lf 13624729795)) (node (lf 1958065) (lf 936845484885409814) (lf 1958065) (lf 1958065)) (lf 7113736199)) (node (node (lf 55528357437477) (lf 1026920777712959542) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 1130525565817438282) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089087) (lf 8781559996377811468324) (lf 2089087) (lf 2089087)) (lf 105562176553024))) (node (node (node (lf 4630618117) (lf 918839882200645656) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 125351439925320) (lf 16040583343) (lf 16040583343)) (node (lf 761947) (lf 7010429357724455305228) (lf 761947) (lf 761947)) (lf 3309873)) (node (node (lf 1302667) (lf 105559559241768) (lf 1302667) (lf 1302667)) (node (lf 35738356244535) (lf 1130496974353940492) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 828753600833699860) (lf 131407143526599) (lf 131407143526599)) (lf 3211631)) (node (node (lf 221197) (lf 8486529189186280128556) (lf 221197) (lf 221197)) (node (lf 1630279) (lf 1130507971215212582) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 6125057707475405668378) (lf 811059) (lf 811059)) (lf 9060483112)) (node (node (lf 56628540137507) (lf 119852807815226) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 6272559592575707807752) (lf 6376005711) (lf 6376005711)) (node (lf 17249067201) (lf 8781559997477323096102) (lf 17249067201) (lf 17249067201)) (lf 1035940073810214988))) (node (node (node (lf 188423) (lf 1035940071326973976) (lf 188423) (lf 188423)) (node (lf 450611) (lf 9371981929517390020684) (lf 450611) (lf 450611)) (node (lf 17114587355) (lf 6493947545257412608012) (lf 17114587355) (lf 17114587355)) (lf 3244351)) (node (node (lf 3288473609) (lf 119854821228584) (lf 3288473609) (lf 3288473609)) (node (lf 1144019871287656622) (lf 138001058529300) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 109412288167125515646877738) (lf 891813891221798932) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075)) (node (node (lf 6375858207) (lf 1035927976698921014) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1130534359763107882) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 7674611231267590848538) (lf 7986798647) (lf 7986798647)) (lf 94567328989228)) (node (node (lf 1400875) (lf 119853881704506) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 999873890375352328) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 7453376415266868084784) (lf 3178761) (lf 3178761)) (lf 139646433230859)))) (node (node (node (node (lf 286731) (lf 139646432772120) (lf 286731) (lf 286731)) (node (lf 59926672416805) (lf 8412634137495366893632) (lf 59926672416805) (lf 59926672416805)) (node (lf 14765555860) (lf 7453250292487068925960) (lf 14765555860) (lf 14765555860)) (node (lf 3293463) (lf 7674755369545411149892) (lf 3293463) (lf 3293463))) (node (node (lf 221195) (lf 139646433427480) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 139646433312864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1603340847750594628) (lf 891813890684928012) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3391821)) (node (node (lf 12013707411) (lf 1026915279751823404) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620096901296) (lf 138004682096662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1648378493627318350) (lf 882795691481792534) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 105562176487448)) (node (node (lf 11476967587) (lf 918834387595395126) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140427) (lf 1130525565012131902) (lf 51132727140427) (lf 51132727140427)) (node (lf 208915397443676) (lf 7010528450110397169700) (lf 208915397443676) (lf 208915397443676)) (lf 119856096297018))) (node (node (node (lf 1597579) (lf 1144014369366392856) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 1026932871938015304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584825608357357895706) (lf 7453376393276635529224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457321)) (node (node (lf 918813498284261508) (lf 1026920777309929512) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515702) (lf 1130507969201946632) (lf 1515702) (lf 1515702)) (node (lf 65427854647335) (lf 1071938082556788756) (lf 65427854647335) (lf 65427854647335)) (lf 3424613)) (node (node (lf 1269787) (lf 8486421102795223040044) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1130500274499485732) (lf 1613893) (lf 1613893)) (node (lf 15906513073) (lf 122058139484182) (lf 15906513073) (lf 15906513073)) (lf 9060679704)) (node (node (lf 88255274378863047984037892) (lf 100063612059702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724033677) (lf 1130534363252768862) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438225983) (lf 7453277330577507614758) (lf 69826438225983) (lf 69826438225983)) (lf 105562445381696))) (node (node (node (lf 10000343173) (lf 105560230330392) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132547092496) (lf 139646433312840) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1810651) (lf 8781316788803793485836) (lf 1810651) (lf 1810651)) (lf 3473717)) (node (node (lf 1433735) (lf 126450682888232) (lf 1433735) (lf 1433735)) (node (lf 69823216705591) (lf 1130511268005314572) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 7674593213570546450452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 761877) (lf 1035922479409578028) (lf 761877) (lf 761877)) (node (lf 98531217785703672605851654) (lf 1130517866820010022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 7305649328194964455450) (lf 2023651) (lf 2023651)) (lf 9060679720)) (node (node (lf 10847144912192639614982) (lf 8053653562) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 7453340383171314171946) (lf 3195139) (lf 3195139)) (lf 1035947770123173978))) (node (node (node (lf 1368199) (lf 119853210615832) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 119854821277786) (lf 12282388643) (lf 12282388643)) (node (lf 17114587295) (lf 7453178237092054122508) (lf 17114587295) (lf 17114587295)) (lf 3440961)) (node (node (lf 5436219409) (lf 8053850152) (lf 5436219409) (lf 5436219409)) (node (lf 1144019320927797406) (lf 1130514567077117972) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315742797) (lf 7453367392674450538516) (lf 7315742797) (lf 7315742797)) (lf 3416479)) (node (node (lf 122058542669978) (lf 864791188845625398) (lf 122058542669978) (lf 122058542669978)) (node (lf 58829979623499) (lf 1130511270421233712) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 891813891624452122) (lf 2023655) (lf 2023655)) (lf 100059450884103)) (node (node (lf 10994736873683535806474) (lf 126450683084858) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412361) (lf 828747002958528520) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293449) (lf 909831590682116158) (lf 3293449) (lf 3293449)) (lf 126453166194790)))) (node (node (node (node (lf 548899) (lf 981879282806915096) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 8486484164185122619456) (lf 97318390292621) (lf 97318390292621)) (node (lf 16510599366) (lf 855785093397463048) (lf 16510599366) (lf 16510599366)) (lf 3490077)) (node (node (lf 1269899) (lf 918828887084204072) (lf 1269899) (lf 1269899)) (node (lf 135802505339063) (lf 139646433427562) (lf 135802505339063) (lf 135802505339063)) (node (lf 1603340847750348836) (lf 7453340366678639755276) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3244369)) (node (node (lf 172051) (lf 9371810775139363586092) (lf 172051) (lf 172051)) (node (lf 5570601027) (lf 1130500273828397082) (lf 5570601027) (lf 5570601027)) (node (lf 16040911055) (lf 101166210138134) (lf 16040911055) (lf 16040911055)) (lf 112159246352408)) (node (node (lf 12013854883) (lf 8486484158687564480566) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710733) (lf 1130517868833275972) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056381) (lf 7453277329477995986980) (lf 2056381) (lf 2056381)) (lf 126452897726522))) (node (node (node (lf 7158066364012550996100) (lf 119852807700504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 1026940568519524424) (lf 11879702695) (lf 11879702695)) (node (lf 1126021967399051466) (lf 8781587002582412951560) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3244331)) (node (node (lf 647185) (lf 112155286781992) (lf 647185) (lf 647185)) (node (lf 32439015923739) (lf 1130517864806744072) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400242012120989734) (lf 6493947549655459119124) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359079)) (node (node (lf 50031738740763) (lf 981879283209945132) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 1130514568150859812) (lf 13758931139) (lf 13758931139)) (node (lf 17248690353) (lf 891820483057057814) (lf 17248690353) (lf 17248690353)) (lf 94560953106439)) (node (node (lf 125355869642914) (lf 918839882200645690) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132676) (lf 6272523563778688778248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 14093884496544365527102) (lf 909828290939273254) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 9060483144))) (node (node (node (lf 11074117765) (lf 119852807815192) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 9371927886321861476428) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701915) (lf 882782497342144524) (lf 69825498701915) (lf 69825498701915)) (lf 3408183)) (node (node (lf 1695919) (lf 981896874993221672) (lf 1695919) (lf 1695919)) (node (lf 11732696719620923899934) (lf 1130525561656688652) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 61030211084331) (lf 7453250299084138692628) (lf 61030211084331) (lf 61030211084331)) (lf 3252619)) (node (node (lf 253975) (lf 1144008871808679980) (lf 253975) (lf 253975)) (node (lf 15503843527) (lf 101166479269930) (lf 15503843527) (lf 15503843527)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763)) (lf 94561892663307)) (node (node (lf 1035927981061849222) (lf 1026932871938015290) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 8781316786604770230280) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 8191264189316566958122) (lf 3260675) (lf 3260675)) (lf 1144034161180262490))) (node (node (node (lf 40134926082057) (lf 1144034160575987736) (lf 40134926082057) (lf 40134926082057)) (node (lf 20669939732) (lf 9371972930014716657754) (lf 20669939732) (lf 20669939732)) (node (lf 1585320401457348688) (lf 6272640659568023879692) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205)) (node (node (lf 11879456905) (lf 139646433312808) (lf 11879456905) (lf 11879456905)) (node (lf 106115691421881) (lf 137999044263958) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315497005) (lf 7674737328758622568468) (lf 7315497005) (lf 7315497005)) (lf 3359103)) (node (node (lf 532505) (lf 864791191127326774) (lf 532505) (lf 532505)) (node (lf 99740291179273090748661770) (lf 1130525564072607792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924214) (lf 7305793443383040573466) (lf 25233924214) (lf 25233924214)) (lf 100064618414134)) (node (node (lf 783720904639398026) (lf 125351439925306) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396576851988690042896) (lf 8191047997842755108872) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293453) (lf 936856486981271620) (lf 3293453) (lf 3293453)) (lf 139646433312779)))) (node (node (node (node (lf 1204357) (lf 100059450884120) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 105561170116672) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398278219) (lf 936849886690279432) (lf 51133398278219) (lf 51133398278219)) (lf 3277089)) (node (node (lf 24740152582149) (lf 1035922479140667432) (lf 24740152582149) (lf 24740152582149)) (node (lf 9076653869361651925158) (lf 137997836271624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676933) (lf 693635708220522516) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 84022336846697872777953286) (lf 1026915279751938092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570650179) (lf 1130512368456482842) (lf 5570650179) (lf 5570650179)) (node (lf 140203773452463) (lf 882798990016725014) (lf 140203773452463) (lf 140203773452463)) (lf 9328918552)) (node (node (lf 1351717) (lf 1026920777310273590) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 1130517868967493702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941725) (lf 1071957877390688292) (lf 1941725) (lf 1941725)) (lf 7114014731))) (node (node (node (lf 2483101701) (lf 7114014744) (lf 2483101701) (lf 2483101701)) (node (lf 12819226795) (lf 125351037239368) (lf 12819226795) (lf 12819226795)) (node (lf 1126021967331803290) (lf 6124985642184786214924) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522861)) (node (node (lf 1187975) (lf 7114014760) (lf 1187975) (lf 1187975)) (node (lf 11585104749883086422042) (lf 137998104707084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16040911047) (lf 7453223277486374420500) (lf 16040911047) (lf 16040911047)) (lf 3359083)) (node (node (lf 119857371897994) (lf 981879284820557868) (lf 119857371897994) (lf 119857371897994)) (node (lf 13758931077) (lf 1130496976098770982) (lf 13758931077) (lf 13758931077)) (node (lf 974899) (lf 936859778536783894) (lf 974899) (lf 974899)) (lf 9328607272)) (node (node (lf 125355869642884) (lf 1035933474257109050) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898083468) (lf 666607513118081032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445881521099734106302) (lf 7453340380972290916390) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 139647037456456))) (node (node (node (lf 13221798021) (lf 7114129432) (lf 13221798021) (lf 13221798021)) (node (lf 11879686289) (lf 1144026463994642508) (lf 11879686289) (lf 11879686289)) (node (lf 12913153249393756454942) (lf 1071933684510277644) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 139277) (lf 112158239719464) (lf 139277) (lf 139277)) (node (lf 140200686117023) (lf 1130493676355878932) (lf 140200686117023) (lf 140200686117023)) (node (lf 61030076604459) (lf 7453277320681902964756) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 4228112411) (lf 918834384642457654) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1130512369530224682) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147495) (lf 828755800259641370) (lf 8121147495) (lf 8121147495)) (lf 981879286095626284)) (node (node (lf 26940786663433) (lf 1144026463994478650) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 882780298318888968) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 936849889374634032) (lf 3449251) (lf 3449251)) (lf 7114326027))) (node (node (node (lf 79791760605869320014209030) (lf 8053850136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34638307680295) (lf 119854821359706) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181492323) (lf 7674593209172499939340) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 1204243) (lf 819749696624312364) (lf 1204243) (lf 1204243)) (node (lf 141300197744817) (lf 138000520839190) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676941) (lf 765696601867108374) (lf 15906676941) (lf 15906676941)) (lf 3539327)) (node (node (lf 10625756967207314849808) (lf 100062001168438) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 120410282221763) (lf 138002266783818) (lf 120410282221763) (lf 120410282221763)) (node (lf 1040507) (lf 7674755346455666966554) (lf 1040507) (lf 1040507)) (lf 1026920777309929483)) (node (node (lf 1417261) (lf 8053932090) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 7010501413119470108680) (lf 14027432081) (lf 14027432081)) (node (lf 3244303) (lf 1071965575314260038) (lf 3244303) (lf 3244303)) (lf 3892641816))))) (node (node (node (node (node (lf 286725) (lf 126450682626072) (lf 286725) (lf 286725)) (node (lf 59926403964965) (lf 105561169920064) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810629) (lf 8191102041038283653128) (lf 1810629) (lf 1810629)) (node (lf 3211543) (lf 7674755366246876266558) (lf 3211543) (lf 3211543))) (node (node (lf 9664798854) (lf 126451891093528) (lf 9664798854) (lf 9664798854)) (node (lf 65425170161687) (lf 1144039658134208608) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 3422773267) (lf 94562832302124) (lf 3422773267) (lf 3422773267)) (node (lf 1153027620231151800) (lf 138002265882646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61030076833871) (lf 936833390257324054) (lf 61030076833871) (lf 61030076833871)) (lf 2684551179)) (node (node (lf 3422904355) (lf 8412634131997808754742) (lf 3422904355) (lf 3422904355)) (node (lf 981897982089117834) (lf 1130512370872401982) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056411) (lf 7010510435711887654948) (lf 2056411) (lf 2056411)) (lf 112155286781963))) (node (node (node (lf 1597575) (lf 1026920777309929496) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1144019866924957760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232909840411) (lf 8191210127429340741640) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 112711552868493) (lf 100060390408232) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886417590) (lf 1130500272620437512) (lf 12886417590) (lf 12886417590)) (node (lf 65428391780423) (lf 909808493555531796) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)) (node (node (lf 13745439023113) (lf 8043699245025388494892) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 1130534358689366042) (lf 15235342531) (lf 15235342531)) (node (lf 16040730801) (lf 104465953177622) (lf 16040730801) (lf 16040730801)) (lf 9060565016)) (node (node (lf 2751766533) (lf 9371972910223507357750) (lf 2751766533) (lf 2751766533)) (node (lf 112713566560397) (lf 1130534361910591562) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975227999) (lf 828755801064947750) (lf 69826975227999) (lf 69826975227999)) (lf 918839886160166976))) (node (node (node (lf 2483200005) (lf 981890277923356696) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 125352379449416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321741) (lf 7231790286609372577804) (lf 6510321741) (lf 6510321741)) (lf 3375413)) (node (node (lf 1433739) (lf 112155286896680) (lf 1433739) (lf 1433739)) (node (lf 69823350956091) (lf 1130500272888872972) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 7231871355800711905300) (lf 127008828350631) (lf 127008828350631)) (lf 3260783)) (node (node (lf 761883) (lf 1026915280154820652) (lf 761883) (lf 761883)) (node (lf 56629748359235) (lf 1130511269750145062) (lf 56629748359235) (lf 56629748359235)) (node (lf 679987) (lf 6272631660065350516762) (lf 679987) (lf 679987)) (lf 125353654517800)) (node (node (lf 10846928731713944436742) (lf 6443040826) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449747535) (lf 6493920521460625080328) (lf 7449747535) (lf 7449747535)) (node (lf 2105537) (lf 828759099868315690) (lf 2105537) (lf 2105537)) (lf 112159515033676))) (node (node (node (lf 319495) (lf 112157300195352) (lf 319495) (lf 319495)) (node (lf 483379) (lf 112158239965260) (lf 483379) (lf 483379)) (node (lf 14967070879) (lf 828747003226963980) (lf 14967070879) (lf 14967070879)) (lf 3277119)) (node (node (lf 5435957257) (lf 1144034160575987752) (lf 5435957257) (lf 5435957257)) (node (lf 1144019871287656606) (lf 1130507970007253012) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 109412288176132714901618730) (lf 909828289731313684) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847)) (node (node (lf 12819095707) (lf 100062672142390) (lf 12819095707) (lf 12819095707)) (node (lf 50033081294923) (lf 101166881923120) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114783975) (lf 7305703371390492999706) (lf 17114783975) (lf 17114783975)) (lf 94567060668460)) (node (node (lf 58827831877675) (lf 119854821228602) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1071931485487022088) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 7674755358550294872112) (lf 3211529) (lf 3211529)) (lf 125353654567012)))) (node (node (node (node (lf 548875) (lf 94561892663320) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 918839885153534016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827015) (lf 7674611221371986198536) (lf 1827015) (lf 1827015)) (lf 3326231)) (node (node (lf 352267) (lf 819749693805658152) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 139646433427552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1603340847750594596) (lf 909828289194442764) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3490125)) (node (node (lf 12013756563) (lf 94565114003500) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 1130493676758532122) (lf 1597507) (lf 1597507)) (node (lf 1648386740300103758) (lf 909817289648668694) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 105557411430411)) (node (node (lf 12013838499) (lf 9371864823832450269238) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162635) (lf 1130534361105285182) (lf 59928820162635) (lf 59928820162635)) (node (lf 2105595) (lf 7453250307880231714852) (lf 2105595) (lf 2105595)) (lf 9328918586))) (node (node (node (lf 1335443) (lf 105557411708952) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 112157300195400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584816600607743361050) (lf 7674755336560062316552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522857)) (node (node (lf 7527046280383705464964) (lf 1035927976698888232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1573049) (lf 1130511267736879112) (lf 1573049) (lf 1573049)) (node (lf 13208400242012121219142) (lf 6051225691885624573972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457381)) (node (node (lf 3959644179) (lf 918828889097732140) (lf 3959644179) (lf 3959644179)) (node (lf 55530505183301) (lf 138001058660388) (lf 55530505183301) (lf 55530505183301)) (node (lf 2105553) (lf 130854232637462) (lf 2105553) (lf 2105553)) (lf 8053260299)) (node (node (lf 125905692565667) (lf 1144014369366818870) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 5460866824533992112136) (lf 121510062301325) (lf 121510062301325)) (node (lf 14093884496544902529118) (lf 855785095410728998) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1144019867529101376))) (node (node (node (lf 11074084997) (lf 105561169854488) (lf 11074084997) (lf 11074084997)) (node (lf 1369121227708629008) (lf 139646433427528) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832853197) (lf 693631310174011404) (lf 14832853197) (lf 14832853197)) (lf 3506485)) (node (node (lf 1695879) (lf 7114129448) (lf 1695879) (lf 1695879)) (node (lf 69823216705567) (lf 1130512367516958732) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 8781397857995132813332) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 1279072873453092876) (lf 1035922480349102124) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12027736546106405347334) (lf 1130525563401519142) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603)) (lf 9329115176)) (node (node (lf 127005875364007) (lf 139646433034298) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847)) (lf 1035947770391609434))) (node (node (node (lf 1630343) (lf 1026940568519524376) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 1144034160576036954) (lf 12282388627) (lf 12282388627)) (node (lf 1144036915530023070) (lf 6272631652368769122316) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522881)) (node (node (lf 9731940489) (lf 125352379449384) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 1130517865612050452) (lf 1581121) (lf 1581121)) (node (lf 7315742765) (lf 7674728321559367811092) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 532511) (lf 8043645207327418089526) (lf 532511) (lf 532511)) (node (lf 58829979639883) (lf 1130512369932877872) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 909828290133966874) (lf 16577781943) (lf 16577781943)) (lf 100059450884107)) (node (node (lf 10994736881380184383498) (lf 7114326074) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 53331750395977) (lf 7231817306008113594376) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 936853188446388286) (lf 3178765) (lf 3178765)) (lf 1144040757645852683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 9371927879724791709760) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794139) (lf 882806691161735176) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 1400971) (lf 981879282806915112) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 1130480481410842632) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789637) (lf 7453367388276404027404) (lf 15369789637) (lf 15369789637)) (lf 3342673)) (node (node (lf 204821) (lf 918828887084433452) (lf 204821) (lf 204821)) (node (lf 5033746499) (lf 138001058578458) (lf 5033746499) (lf 5033746499)) (node (lf 17114718415) (lf 882796790993436694) (lf 17114718415) (lf 17114718415)) (lf 6442647559)) (node (node (lf 15235080355) (lf 981884781439172662) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140421) (lf 1130525565414785092) (lf 51132727140421) (lf 51132727140421)) (node (lf 2105581) (lf 855785095276511268) (lf 2105581) (lf 2105581)) (lf 126453166161978))) (node (node (node (lf 1089541) (lf 6442926104) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 119853881704520) (lf 12819243183) (lf 12819243183)) (node (lf 1126021967399051418) (lf 8781650052977196253192) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3260715)) (node (node (lf 647199) (lf 119852807700520) (lf 647199) (lf 647199)) (node (lf 11585104751532957909034) (lf 1130525561388253192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040911075) (lf 828747003763834900) (lf 16040911075) (lf 16040911075)) (lf 3408231)) (node (node (lf 50031738707987) (lf 8412697176895033917484) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311491) (lf 1130517866685792292) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153052362329948336) (lf 936856480001851414) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 94560953106443)) (node (node (lf 1026915284114751620) (lf 981890277923356730) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 6493884492663606050824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141304358756543) (lf 936849888703545382) (lf 141304358756543) (lf 141304358756543)) (lf 126452897726536))) (node (node (node (lf 13221601413) (lf 6443040792) (lf 13221601413) (lf 13221601413)) (node (lf 12953460911) (lf 1026932871938179148) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701855) (lf 891789696731103244) (lf 69825498701855) (lf 69825498701855)) (lf 3424567)) (node (node (lf 7600842271574581133446) (lf 112156629106728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11732696719070832541726) (lf 1130534357749841932) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 59930564976683) (lf 828759098391920660) (lf 59930564976683) (lf 59930564976683)) (lf 3375481)) (node (node (lf 516127) (lf 1144008871808794668) (lf 516127) (lf 516127)) (node (lf 1035941177349128326) (lf 138001058709546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 137455464104114) (lf 7305658335394219212826) (lf 137455464104114) (lf 137455464104114)) (lf 94567328596012)) (node (node (lf 1035927981531652230) (lf 1035940071326974010) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 693629111150755848) (lf 14027448519) (lf 14027448519)) (node (lf 3293443) (lf 855785096081817648) (lf 3293443) (lf 3293443)) (lf 1144034161448697946))) (node (node (node (lf 79790579942186610048679940) (lf 125351037239320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 169328146415636) (lf 1035947768177016922) (lf 169328146415636) (lf 169328146415636)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 14026940553) (lf 819749695013699628) (lf 14026940553) (lf 14026940553)) (node (lf 106115691421873) (lf 137999715434518) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941733) (lf 8781541973183208931348) (lf 1941733) (lf 1941733)) (lf 3383707)) (node (node (lf 794649) (lf 864791192066850870) (lf 794649) (lf 794649)) (node (lf 99740291233317385855918090) (lf 1130534360165761072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 25233924214) (lf 7453367395972985421850) (lf 25233924214) (lf 25233924214)) (lf 918834388870463542)) (node (node (lf 95669055742090) (lf 1144039658134208570) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502292496) (lf 6272631650169745866760) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326221) (lf 1071964475802632260) (lf 3326221) (lf 3326221)) (lf 139647305891960)))) (node (node (node (node (lf 1335429) (lf 864791188308672536) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 1144019866924875840) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133398278171) (lf 999900281473581064) (lf 51133398278171) (lf 51133398278171)) (lf 3178789)) (node (node (lf 5167521805) (lf 94565113888808) (lf 5167521805) (lf 5167521805)) (node (lf 1107989974287311026) (lf 1130488177992351752) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15369543845) (lf 747678904554274836) (lf 15369543845) (lf 15369543845)) (lf 3277151)) (node (node (lf 10256524826167014998022) (lf 1035922479140896812) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6644392003) (lf 909811795379175450) (lf 6644392003) (lf 6644392003)) (node (lf 1144045712428351662) (lf 909820588183601174) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 125353386082328)) (node (node (lf 2751766563) (lf 1035927976699232310) (lf 2751766563) (lf 2751766563)) (node (lf 100344827939107644646129676) (lf 1130525565549002822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941693) (lf 7453340379872779288612) (lf 1941693) (lf 1941693)) (lf 9329000506))) (node (node (node (lf 4630585349) (lf 8053538840) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 126450683084872) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 6272559594774731063308) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 1302673) (lf 8053538856) (lf 1302673) (lf 1302673)) (node (lf 12953559213) (lf 1130488178260787212) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 7674584206371291693076) (lf 16040911015) (lf 16040911015)) (lf 3391851)) (node (node (lf 119857170497674) (lf 1026915279752134700) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311429) (lf 1130500274633703462) (lf 125907840311429) (lf 125907840311429)) (node (lf 1007715) (lf 999910174259494934) (lf 1007715) (lf 1007715)) (lf 112159246352424)) (node (node (lf 1368103) (lf 105560230330426) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 5682263782215928414216) (lf 1695823) (lf 1695823)) (node (lf 9445881521099733975230) (lf 7305793449980110340134) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 981896878281670732))) (node (node (node (lf 7231862348606289805445) (lf 8053653528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460881) (lf 1026932872340865100) (lf 12953460881) (lf 12953460881)) (node (lf 105785658228184424664121374) (lf 6051225687487578062860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440955)) (node (node (lf 3288473613) (lf 1144026463994478632) (lf 3288473613) (lf 3288473613)) (node (lf 140200551833775) (lf 1130494775867523092) (lf 140200551833775) (lf 140200551833775)) (node (lf 58830516477995) (lf 8781442893991406600212) (lf 58830516477995) (lf 58830516477995)) (lf 3473785)) (node (node (lf 6375596059) (lf 981884780365168694) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1130514568553513002) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 7010528444612839030810) (lf 8121147447) (lf 8121147447)) (lf 94567328907308)) (node (node (lf 26940786647049) (lf 119853210615866) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 891787497707847688) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 1071957878195994672) (lf 3482023) (lf 3482023)) (lf 9060679776))) (node (node (node (lf 79174032212100) (lf 139646433230872) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307680279) (lf 1144034160576118874) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 828755799320117260) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 1543675923) (lf 8412535047308448284716) (lf 1543675923) (lf 1543675923)) (node (lf 106115557171377) (lf 16845832214) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676909) (lf 101165404733462) (lf 15906676909) (lf 15906676909)) (lf 9059893259)) (node (node (lf 1335331) (lf 1026920777310076982) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 138002669437008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007723) (lf 8191264180520473935898) (lf 1007723) (lf 1007723)) (lf 1035927978913873974)) (node (node (lf 26941055131685) (lf 139646433312826) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 7453223270889304653832) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 936859785516154954) (lf 3260687) (lf 3260687)) (lf 105557411561496))))) (node (node (node (node (node (lf 548869) (lf 7113867288) (lf 548869) (lf 548869)) (node (lf 59926403964941) (lf 1144019866924679232) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810581) (lf 6494019600652427411464) (lf 1810581) (lf 1810581)) (node (lf 3227927) (lf 8191264200311683235902) (lf 3227927) (lf 3227927))) (node (node (lf 1138699) (lf 8053932056) (lf 1138699) (lf 1138699)) (node (lf 65424633159703) (lf 126451891093600) (lf 65424633159703) (lf 65424633159703)) (node (lf 1035953273856082082) (lf 855785093665898508) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293515)) (node (node (lf 5570256915) (lf 918828887084318764) (lf 5570256915) (lf 5570256915)) (node (lf 1153027620231151792) (lf 138002668584982) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69826438324303) (lf 765702099425329174) (lf 69826438324303) (lf 69826438324303)) (lf 100064886702104)) (node (node (lf 6644129827) (lf 8486421108292781178934) (lf 6644129827) (lf 6644129827)) (node (lf 1679437) (lf 1130514569895690302) (lf 1679437) (lf 1679437)) (node (lf 1007725) (lf 7453232293481722200100) (lf 1007725) (lf 1007725)) (lf 112159514787898))) (node (node (node (lf 1204363) (lf 1035927976698888216) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 1144019866925072448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 50033349713947) (lf 8191237149027105013768) (lf 50033349713947) (lf 50033349713947)) (lf 3260711)) (node (node (lf 112711552835717) (lf 918834384642424872) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886417590) (lf 101164197568520) (lf 12886417590) (lf 12886417590)) (node (lf 65428391780391) (lf 936830091722407956) (lf 65428391780391) (lf 65428391780391)) (lf 3375461)) (node (node (lf 1677910025) (lf 918828888426643500) (lf 1677910025) (lf 1677910025)) (node (lf 15235375299) (lf 1130494776941264932) (lf 15235375299) (lf 15235375299)) (node (lf 1941713) (lf 108863999754262) (lf 1941713) (lf 1941713)) (lf 7113736203)) (node (node (lf 6778331173) (lf 1035927976967716918) (lf 6778331173) (lf 6778331173)) (node (lf 121509793849485) (lf 1130525566220091472) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826975227967) (lf 7453250308979743342630) (lf 69826975227967) (lf 69826975227967)) (lf 105559559241739))) (node (node (node (lf 4630814725) (lf 105559559241752) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1144039658134208584) (lf 1450033) (lf 1450033)) (node (lf 794717) (lf 7305577262904345001996) (lf 794717) (lf 794717)) (lf 3391797)) (node (node (lf 1695883) (lf 119852807815208) (lf 1695883) (lf 1695883)) (node (lf 69823350956087) (lf 138001058463756) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 1812111373) (lf 1026915281094344748) (lf 1812111373) (lf 1812111373)) (node (lf 56630151028807) (lf 1130512369261789222) (lf 56630151028807) (lf 56630151028807)) (node (lf 13651140118577370775602) (lf 6493992588950267789338) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 126450682626059)) (node (node (lf 10847144904496058220550) (lf 125351037042746) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214727) (lf 828743704423596040) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7453277332776530870314) (lf 3162371) (lf 3162371)) (lf 112159515148364))) (node (node (node (lf 581639) (lf 112158239719448) (lf 581639) (lf 581639)) (node (lf 417811) (lf 1144026463994724428) (lf 417811) (lf 417811)) (node (lf 140202699612367) (lf 7010456379322219577356) (lf 140202699612367) (lf 140202699612367)) (lf 3350935)) (node (node (lf 401425) (lf 125351037239336) (lf 401425) (lf 401425)) (node (lf 1144019871287591070) (lf 1130511268542185492) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1941613) (lf 936849887495585812) (lf 1941613) (lf 1941613)) (lf 3375485)) (node (node (lf 14966579355) (lf 100063611666486) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 138001058758704) (lf 58829174317131) (lf 58829174317131)) (node (lf 2089207) (lf 7453277323980437848090) (lf 2089207) (lf 2089207)) (lf 94567329103916)) (node (node (lf 58827831861283) (lf 1144034160575987770) (lf 58827831861283) (lf 58827831861283)) (node (lf 8781650092566125297862) (lf 6125012661583527231496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227913) (lf 882809992917844030) (lf 3227913) (lf 3227913)) (lf 125353654681700)))) (node (node (node (node (lf 286739) (lf 94562832187416) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 9371864829330008408128) (lf 97318390292645) (lf 97318390292645)) (node (lf 2023647) (lf 828759097586614280) (lf 2023647) (lf 2023647)) (lf 3195163)) (node (node (lf 614411) (lf 94561892663336) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 125352379498596) (lf 105015777091763) (lf 105015777091763)) (node (lf 1603336999258325028) (lf 936849886958714892) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 97866870849683) (lf 94566053527596) (lf 97866870849683) (lf 97866870849683)) (node (lf 4765294659) (lf 1130494776270176282) (lf 4765294659) (lf 4765294659)) (node (lf 1648386740300070990) (lf 936838887815544854) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 105562444922904)) (node (node (lf 15235063971) (lf 981884780768084022) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1130512371275055172) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056429) (lf 828759099465662500) (lf 2056429) (lf 2056429)) (lf 125351036928011))) (node (node (node (lf 1597587) (lf 4832313368) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 112158239719496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610379350171) (lf 8191264170624869285896) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)) (node (node (lf 918828891648401546) (lf 100062672109608) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638576115739) (lf 1130512367248523272) (lf 34638576115739) (lf 34638576115739)) (node (lf 13208400242012121219110) (lf 6125012668180596998164) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506533)) (node (node (lf 6107127827) (lf 918828890037256236) (lf 6107127827) (lf 6107127827)) (node (lf 11953832472922519257092) (lf 1130507971080994852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2105521) (lf 909831583300042774) (lf 2105521) (lf 2105521)) (lf 9329115160)) (node (node (lf 125905692565637) (lf 1144014369366933558) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 5682227753418909384712) (lf 121509793800333) (lf 121509793800333)) (node (lf 14093884496544902529086) (lf 882806693175001126) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1144019866924613643))) (node (node (node (lf 13221568645) (lf 1144019866924613656) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381414416) (lf 981896875395989580) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1810637) (lf 738667307118805004) (lf 1810637) (lf 1810637)) (lf 3522869)) (node (node (lf 1433759) (lf 8053653544) (lf 1433759) (lf 1433759)) (node (lf 11732417495893935570974) (lf 1130514566540247052) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1884388) (lf 6494019607249497178132) (lf 1884388) (lf 1884388)) (lf 3359091)) (node (node (lf 1302559) (lf 9371981911925203976236) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 1130534359494672422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056419) (lf 6272640667264605274138) (lf 2056419) (lf 2056419)) (lf 139646432772107)) (node (node (lf 819750800901554310) (lf 981896874993221690) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 7674512142180183867400) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 7453376411968333201450) (lf 3227907) (lf 3227907)) (lf 119856096428122))) (node (node (node (lf 1122313) (lf 119853881704472) (lf 1122313) (lf 1122313)) (node (lf 100067571941522) (lf 1026940568922259546) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510338129) (lf 828752500785184780) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 11879456909) (lf 1144039658134208552) (lf 11879456909) (lf 11879456909)) (node (lf 4362592305) (lf 1130525562193559572) (lf 4362592305) (lf 4362592305)) (node (lf 7315693645) (lf 8781532965983954173972) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 794655) (lf 864791190456238134) (lf 794655) (lf 794655)) (node (lf 58829979607107) (lf 1130514568956166192) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023607) (lf 1071957876719599642) (lf 2023607) (lf 2023607)) (lf 100064886734902)) (node (node (lf 10994736881380117200906) (lf 8053850170) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750363153) (lf 7305604282303086018568) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195149) (lf 891820490707484740) (lf 3195149) (lf 3195149)) (lf 9060679786)))) (node (node (node (node (lf 1106053) (lf 94565113888792) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 1026926274868412480) (lf 95119232770189) (lf 95119232770189)) (node (lf 52233044189259) (lf 891813890416492552) (lf 52233044189259) (lf 52233044189259)) (lf 3178785)) (node (node (lf 1663115) (lf 94564442800168) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 666607519896076296) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789605) (lf 7674755338759085572108) (lf 15369789605) (lf 15369789605)) (lf 3277139)) (node (node (lf 172037) (lf 981879282807144492) (lf 172037) (lf 172037)) (node (lf 5570617411) (lf 1130507970409906202) (lf 5570617411) (lf 5570617411)) (node (lf 17114718383) (lf 909818389160312854) (lf 17114718383) (lf 17114718383)) (lf 9060483096)) (node (node (lf 12013887651) (lf 981884782378696758) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162629) (lf 1130534361507938372) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105565) (lf 909828290805055524) (lf 2105565) (lf 2105565)) (lf 7114014727))) (node (node (node (lf 872488965) (lf 125351036928024) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 119854821228616) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029609626) (lf 666609712141336588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309867)) (node (node (lf 9961593097067841011718) (lf 6442926120) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11585104751532957909018) (lf 1130534357481406472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007367) (lf 7010456383720266088468) (lf 15504007367) (lf 15504007367)) (lf 3424615)) (node (node (lf 85232590957989897410068490) (lf 8486484153190006341676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369543875) (lf 1130525563267301412) (lf 15369543875) (lf 15369543875)) (node (lf 1007735) (lf 1071964470836232214) (lf 1007735) (lf 1007735)) (lf 94567328481320)) (node (node (lf 125355399856260) (lf 105559559241786) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 828739306377019400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773386943) (lf 999900283486847014) (lf 140203773386943) (lf 140203773386943)) (lf 9060679752))) (node (node (node (lf 11074183301) (lf 125351037042712) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 112157300359244) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451407) (lf 909804095509020684) (lf 69825364451407) (lf 69825364451407)) (lf 3522871)) (node (node (lf 1187857) (lf 1026932871938015272) (lf 1187857) (lf 1187857)) (node (lf 140200686117047) (lf 137998641578004) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076801099) (lf 7231916391796985692180) (lf 61030076801099) (lf 61030076801099)) (lf 3408249)) (node (node (lf 778271) (lf 864791188308705334) (lf 778271) (lf 778271)) (node (lf 44535120453701) (lf 1130507971483648042) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023543) (lf 7453232287984164061210) (lf 2023543) (lf 2023543)) (lf 918828887084204043)) (node (node (lf 26940786663461) (lf 112157300195386) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 747672307484508168) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 882806693846089776) (lf 3318163) (lf 3318163)) (lf 126452897726560))) (node (node (node (lf 79791760533807327459983364) (lf 126450683084824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 20669825044) (lf 1035947769116541018) (lf 20669825044) (lf 20669825044)) (node (lf 6913040483) (lf 7305658327697637818380) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 14027202705) (lf 7527091331768779194412) (lf 14027202705) (lf 14027202705)) (node (lf 106115691389105) (lf 137999849668630) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941709) (lf 8781559987581718446100) (lf 1941709) (lf 1941709)) (lf 3408255)) (node (node (lf 794689) (lf 9371810780636921724982) (lf 794689) (lf 794689)) (node (lf 99740291233317385788735498) (lf 138001461477438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3080313) (lf 7453376403172240179226) (lf 3080313) (lf 3080313)) (lf 981884783653765174)) (node (node (lf 94569476931722) (lf 126450951569466) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502259728) (lf 6493992579054663139336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162383) (lf 909835988728627270) (lf 3162383) (lf 3162383)) (lf 94560953106456)))) (node (node (node (node (lf 1597573) (lf 100060390408216) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1026926276210622528) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133398212635) (lf 1071957875511640072) (lf 51133398212635) (lf 51133398212635)) (lf 3195173)) (node (node (lf 5167489029) (lf 94566053412904) (lf 5167489029) (lf 5167489029)) (node (lf 1107986675685277862) (lf 1130493675550572552) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1062975421309026468) (lf 765693303332192276) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 94565114118188) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13356277955) (lf 1130514567479771162) (lf 13356277955) (lf 13356277955)) (node (lf 2105583) (lf 882802288551657494) (lf 2105583) (lf 2105583)) (lf 126452897726488)) (node (node (lf 6778298403) (lf 100063611977782) (lf 6778298403) (lf 6778298403)) (node (lf 100344827939109294114897932) (lf 1130534361642156102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1810621) (lf 7674755351953225105444) (lf 1810621) (lf 1810621)) (lf 9329115194))) (node (node (node (lf 1409392645) (lf 139646432919576) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 8053850184) (lf 12819226791) (lf 12819226791)) (node (lf 6510321755) (lf 6493920523659648335884) (lf 6510321755) (lf 6510321755)) (lf 3211569)) (node (node (lf 1433745) (lf 139646432919592) (lf 1433745) (lf 1433745)) (node (lf 12886450348) (lf 1130493675819008012) (lf 12886450348) (lf 12886450348)) (node (lf 16577781959) (lf 6272640663966070390804) (lf 16577781959) (lf 16577781959)) (lf 3441003)) (node (node (lf 981871590588432522) (lf 94565114314796) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369543813) (lf 101166210834470) (lf 15369543813) (lf 15369543813)) (node (lf 1007667) (lf 1071967769371164694) (lf 1007667) (lf 1007667)) (lf 112159514787880)) (node (node (lf 30239321546787) (lf 105561169854522) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 6051198663690790535176) (lf 5436465227) (lf 5436465227)) (node (lf 9408965512754617893054) (lf 7453367402570055188518) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 112159514951756))) (node (node (node (lf 1105927) (lf 139646433034264) (lf 1105927) (lf 1105927)) (node (lf 864788446912544912) (lf 1026932873280389196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913288357382577569822) (lf 6125012663782550487052) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522875)) (node (node (lf 5435957261) (lf 1035947767908483112) (lf 5435957261) (lf 5435957261)) (node (lf 140200551833759) (lf 1130496974890811412) (lf 140200551833759) (lf 140200551833759)) (node (lf 109412288176133265261609034) (lf 855785094202769428) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506553)) (node (node (lf 4228112407) (lf 100062001053750) (lf 4228112407) (lf 4228112407)) (node (lf 1477224663142154308) (lf 1130517867088445482) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8523800679) (lf 7305676349792728727578) (lf 8523800679) (lf 8523800679)) (lf 1035922481624170540)) (node (node (lf 1333088032240467976) (lf 1026940568519524410) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040714443) (lf 909801896485765128) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 7453340386469849055280) (lf 3547567) (lf 3547567)) (lf 8053850123))) (node (node (node (lf 79174032212100) (lf 125351439925272) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 1144034160576233562) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 1812111379) (lf 819749697295401004) (lf 1812111379) (lf 1812111379)) (node (lf 141300197695665) (lf 138001460477974) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906480301) (lf 882790193923571734) (lf 15906480301) (lf 15906480301)) (lf 9328607239)) (node (node (lf 2617548835) (lf 100063611781174) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 138003608961118) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007707) (lf 8781559990880253329434) (lf 1007707) (lf 1007707)) (lf 100064887128118)) (node (node (lf 26941055131661) (lf 139646433427514) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 828753600028393480) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 999910180299456586) (lf 3293455) (lf 3293455)) (lf 4832165912))))))
set_option maxRecDepth 524288 in
private def p30485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c0738ea49d9708ec775809103f2008c12b83bd1d3a03540b48baa9d4b01942c180b71d5617ec17685d105c6189413c81c49d133bac12b82e503f6160c10b821b00a62d8c5ba808d1d4a03240a7816917562c2c74e806301ce02dc2fd85d10c4a3a245a78ecb1d563ab477bc2ed04f20b8a765c1db00fa2ada752ceeb05ca086c2c9858d0b063a9411f82eb05ce0a441854ea59dd60b9410d8b751df22adc071821716c62d3c0c180651dee3acc592805304ae0244055808d03f6160c7578ecb05c60bb41258ea50c7a2ea42e483ab0746171c3178b97174a07a401e8311025a005277cceeb00a6095c7194ef79dd60b9410d8b7500a6095c7448b4f03b638cc55b4e8980d608fc0c48e89039d3bd60ac811a9de708fc14f4ef18b92180c08e4ecb9dd60b9410d8b7503b6085c5b1818304f23b2c5854eef849639540e24eed8dc61882775cad51dda05947754eed85ca3ba411a85831d920b9a775c14316493ba62c9858f1dc708ac117809504763b9212bc2e50b26163c2c180b9017a02fc17382571dc608ac773c22f1dcb062c0fc4ee385ca02f42c180bf05ce095c5ba82ed0df2030405c81fb0b2616342c280a501e203b41c08ba906162adc5d28eaf052201840478b4f03b63a92770c6e30ce93b7e1e0806702ba02dc2fd85d10cf20d2276ec6e50bf10b961728b808d67164c2c685830d653b6e75386169d433a840a1809115a93b3e2a8854900d60a7c4a642e58b063b3c1728b7505ee0b9c769c0bd04bd0b9675a8b6305ca07f459c81ff15aa014c04885851d5e3b4c55b80a9017a1be409d827905222c945858b4f02063af60c18ebc9db3040c76bc0b70bf63b562e8860702393b4e029809101da02a2768c1651d293b3e1728eb516c602fc062823516ea07f40ff8b3915aa3b3602980a89d9701940e286210b92178c0718eaf1d7a049c00180749d7b019409381db02360714751c6090d8e189a1b0c11b00ea180c37185e285cb3af45c082f716ea3a8c17283610b0606cc59c81d7169e3b2c14882ea9d7b3a8c2c18ecb05cd3a8e75e8ea29d970b941b0823f046a2d3c5ba81d703662ce2751c5850eb602f40b28ea29d930bdc5c04eb5812a3ad2763c0e917513b161d183809c7b025c71e4ec38bae18a275ec5850a923af2172c5850a9222541728ebd82d205945d58b25084a2e9475cce5b08250b9644e888f0e6e3ad45b181e706c20b9427484790e661cd42c288950b06228475782c11d720b8c1738279047e08d45a78b75038a18942e885fb1d7a3b0607380b69d7f012403e4ebd8af23a741b685b309be1bdc75dc6eb0d793ae65c082ed0e661cd42c28eaf0b060bdc5ba80e71d560ef474e846d17553ade31480b70bae17fa75ac23b03e906ce0d9801d03753ace2c28eb1812604ea757c15316153ab60c181c49d57092c754c0b70c7a3a9e37185f69d4b1614075824b0c7a17242fb80b7077e0f0474d4ea3964a3a860a0814315e22b5474fc05101513a762c283cd07923a6e5cf8e5b174925362c180c901960baa3b4c5db16711be62c180bd017e0baa35bc23f0bb706240e7436186c2160c4aa89510af20b044908769156e227c266894d08f6157c74d86b70bb61be42d74e9b895a3a6c25747698eca177404143618b0615e41608e1506c2156c266894e8d6702fc07985e186160b9a2eec58f0a9e0134027849e86c30b042bc8e150b06248c4a987690b1e16342b886d50dba17842ee86b30d021334450894f08f612b42578e9b156e0d841f483570a6a2e5c079804f01010d8655b858f0a9e2ea41b080f506560204026849e9d370d6c0ed8ba90a622dd274cc01f006206c274bc04f1c4d1bce37985e10dcf1b9c2c54e958b0a3a4e049813e9c2b156470a42e58b0615e41608949128e15642d786f30bc21b541724e8985222e02172c5831d110b8e17280cf05c5195e2e085110b75177e2ef86569d230adc73fce7f0cb139be73786589d1f064c0ca85549d1b15647388e8b9cfe1bca744ce7712913a1e2ad85709ce315647384e679cce1962742c6d71d071bac3234e818db2176c33582f09cff178436a85749cfb0fa429a4e7b822209ca73cc175102939de2ac85749ceb06340194e738ac216c2328c6f50ca139c62bd85b09cdf1bd4322464984e6063e2c5818f0c9139b613182729cd713dc2d04e6987f614d234cc6f50d31399e37a86d49ccb1b6c3244e6384ba095406a46a1889e13ec19c83b2842b11cc36c86db0d4107c60c5821503e1398603480829cbf042c08c4e5d857a241a717c3231c5d396e04b83db06460e1272cc119005a06da72bc24d1cab1884371863c9ca7160c2e182bd0b413946036856b06a9393e33d8e4d8d8e1822725c06d07b639261aa8e47896e12fc2aa4e45818e03340194e43892639062c586ab031f1b6c376418d831a063c2aa4e3f812e2ad471ec3dd070938ee1f280d49c73160c4fe4e3780d238d607980809c6701a40404e318cea1b8c3474e2f812e0f6c1be4e2d9562109455a4e25812e0c847124e2b87aa38a6036831f06a9389e034807f81ea01fa712c3a107a60df2711c58b05e21ba437586689c431bd43734e1f847a07d270ec573091a386e36b86a98dd61aa270cc58b0c721b34377442d8afe11041b5842c9c2f10fc2144e158ae616bc709c6d51c231bd43794e0f8aba15d2706c53b04e1) (ReplayFast.packedGroup 6 0x172431e8faa9f5b025411d81f503f207ec0be8ea49f57160c756827905c63ea617682509f4f019475681c909522d6a7d2cf391d593e8e36986249f43040c7984adf95f22b7c5518f9f824a046a7cec1d703b62a7a7cdc14115bd3e6636985e69f2f01942c185f70c4202dc1e583cf1f2a076c7a885050a1223ca7cac5851562396c5574f7780ca076c7bb4f9382822b727c1c2e51e92039c57b81531f053d26043808b011a2c3c59d81651e913e0e1728af700c6095c7c680b70bf617443038f83024e048c5508add010701a402580829f073e0c7c8c06302393e3e26d8b489f1b16141e583cf1f172d2472d8b469e63018c7984f8381f6040c7c14f8984e239bc15b4f878dea19627c2c32107753e0e7688b0e9f0303441754f7f8b0a025c72d8381159a0e8c5cd4f7d84e23dee74285729ef318c4784824c9eef00e403a4f758c8e09c27b9cb4909522e622f7c6e50bdd3aa6754824c9ee309e47564e218b0a2c3c58f84a91cb62c6a379c5470b16388436745b18de616c27b7c1fb011e01942c185f90bf617342e886850c4a07240e3827900261be41758371018a0e1c05080af15853db6046806503063d447b5c1eb0c463da637286309e733ce43124f6780ca3d427b2cb4915623d440718e569ec717dc37185ec9ec301540564f1f81223c7a7afc0371e4201e40e385e30026172433a834a9d8b0f4c7624f5d87960f3c5cc45d98cfe02dc2ec86009e43188431485c90bae178c33e8f209eb717ec05b4f59816e17dc2fd85c90ba2178c33c8f219e4201e27abc6d30cf13d560328067168d3d4e0be81f89ea3060c0e34f4f89523d2a762c0910b0a3b127a6c5930b1a160c2a88549053e0c2c1714f4b862a0d3a7a4ce9504763d1e01681f89e6b16141e583cf15c72dbc72d8b6c95b7396c5ce42e595b63ba475a825705ca2b8c5aa4f138c0e046a5b3c0fb02063b445884ae384ae2b6c172823f00d6164c2c68583011a2d9c18582e305ce09e405e814f02d2059457e8f131e6a048c03e804b15c53d1658d8e5b163d3d0e0818f329e8301d4001811a9e6f01347194f2b81d60f147944f279e560f145594f098dca18fa5b3c25715b60b945b34b81809601f2172cee91d6a08fc03585850b060a4417186f905d6073c17680c301a2053c0b48165003a00c40be8189070a2e041728b131d83050c56242e580c63c3c1728ec103fa07fc55f42e580c62ccc78482e49e1f2b0c744c14316212e060618eb51d122be256dc23f00d62b6c0c48f0f15b608fc12b85930b1a160c5c08f27029e05a40b2830b05c609e479b4f3f9e7602da799cf33016d3cf636986069e6f02447818b671e6e014c78e4f1395fa2c54031810301ce046c7898f3b8c0e3ce636985fa9e6f3c2c57e8f359552018c0718b151e26049c0818f338bfa3cb6726811a9e4f08fc5c08adb0312014c0488f0300d6160c17380d505da3acc77581fb1e1607447938b6700d613040408f2d15f93cc605b85fb1e5f174430381209e5b018c1de85491e560f5c2094f2b9e0e3ca605b85ff049e190e2eb86429e4f2bf40ac8b149e4b3c8c591816115e53c8e0ac815d16113c86003834a9e17022c0468b109e0f03ac0718ab29dd7062402981b095b708fc0488f0300d6164c2c785830aa2089c7858adb05ce0bac1768291170203547598eeb1e1a043c7838afd16ce2c540ac808b077a02442a780631d5603ac0718b7d155201241e983d5015a39141d583289e2b2c440ac8af89e0f2d9c7838b2c9e1b024474f4f0783fa2d52782c6e30c053bae2c1823f05d60a4478380491e092b6e78585930b1e08fc0488f03044e01ac12b80bd029e05a40b28f0d011a2b6c78a81cf05223bac78fc04901512b6e0358b2b15ea2c3459b80e707a23b64091812715b62a7c028807c9e3702440a080a900a22b6a78ac257047e02447818f0b1e1a02340b4814f017a3c5457d8b7307a23c6c55280491e393b660318ed89e3b01ac03e4f1b80c600ec07081271e3301d478bc0b71d4f3a9c2f14f1584ae08fc0488f031e163c340b4814f00d607f478780e7011a093431e85c90bee3c4e57e8b7f00c60f4405b4f11847e01ac787c291039d3c3611f806b039e0a445aa4f0b8b26163c11f80911e06089c00e8f07017a02a2784c1dd03fa3b0403e8ab09d8302341e584db03d618c42e685f91d813c1e2c9858f047e024478182270b060bac1488b8101513c165968eeb96ce07745544e89805a3b44018858501a205a41c28afb15ea2bcc5828b0903fa136c21289389703164c2c68583017a1782172c08d16de2ccc5d181fd01ce0f4475542578b26163c1728eeb01223a2412b823f1702089c781c19103f12e0612b8eaf17013c060c0808d07560e8c5cb8ba5008e0c4400a4ec989420d3a757c58305ee0a4417142579d122ce47758257169e3abc0ec8f009d5f3abc7644ecb9caa092a764ce8916722d3c0bf80651dd6024412b82e50b063b2c5ba823504262d8c0468f031d920bac173827905ee071431286d31d9e17ec06a83bd016d3b261728eeb04262d8c04680650b0605a45d58e9d016e17ec2e886251d5a09e47644f039dd6095c0708f01956e3bfe0248e329d933b241714efd846a160c2a885491df70bac1738ef985ee0a7a765ce8916722d3c0bf8eeb01220b940fd85930b1e091c113823b03f200b47688b250116)) (q (ReplayFast.packedGroup 6 0x1c8c1668a9d162a06ec08882791f8a0a445798b1702be3bdc30486c70c6a3f44586819d034207ac5888fd5832208e40fc4fd18b2616347e88e37060d0b3608885830252222441d8727110e0b343758fd38dae39da166c26500c206ec13c8fc50af2191c32d8271056e0aec0ce81a1059a07ac31986d315e6181c77b4fd18222164402d840a9f9f0d6458c4fcd8d3e17527e1c233039d3c0e2b98ed58b161b5c37586e89d4f0ce424f462b8d9a18aa71cc4c108252e0605b8ea700ed1e6600d813c8cab099432a82728d6f02f40648b808cab193c33786e11ced06ee0dd8a251f7a0b042c9858d05560c120ddc65503762c5c2c2879d027616144f18e3902ce2e2c22989ec837719547e2879d0f3206ec7e18ad9022a20ea0ddc5930b1e16cc58a865916261adc58681a103ae06ec5878227047e3c0a35bc5b30cb22c4c37c86b700ae2c3c0ed807d153919662c182f705c5195632a8583135a15e413282b70cb21bd436a8e7713553a4676a863296ef3e0c59e47ef8982075234dc6eb0d351956748856104d23f142bc8fcd056e196432e86f50db6191432a82710512069c0ec87ef151e0aac5bb8aa90df2177403e4fcd8ac215e42b986d70dd6196c3594e9184d215e42c18a930aba3a427e1c5851f8539fe2ac8e7e9f971b6c36c4fc98bfe02da7e2c8bb0b0623cc478855904ca3f147e3cf7b04e53f1608a88069f87059409d4fc184ca09ca7dfc0f317013ee61c28b86944b0bb45128fb91c7124462c1890d12a60b144884f6b83063dac7564fbd937a28962c18fbd05860b2c5124fbd8b0626b416289729f730b1c4b24fb79d5a0b1c1284f8b84ca09c27a6cb8707962e3273ec0931cf93a960b282ea9cfb07dc0fa802d019e3a525b3c093112b161439948138126161401c8ae50e67042409e46b384d20b2c15b45e1858216142bc85830bc2095c35988a1111e225444e87350e66141c44f8559102609947484813826639f237dcb1109b62c7a359c2470bc20b940dd8b4103ae076c5968aa91e6e02f435945e18376091c2c985830b1a090c37d85e08fef38b454e44598266116459146fb848606ec12385490b0603440b4851d0fee3d3222bc06316c22d9c0b081208377091c0dd8f8308ae1bec7528f8b05222bdc58780831542049c4094f8b8376091c7c184570df6090c7d88eb51e1616142c182e305d60bb406881690a3a12f457b80e7169a018c7948ed1879a0f247c54ea5848615242c18ea500d60a4417581d502d21fde26384128df7091c7c182430b06059476882eb005a006c1488e61154206c40ee8b2688af091c0dd8f830486160c3fb84570df6059476882eb00360a447308af7024e2a8237dc585112a223c0988ab90df63e5e0768f1e8df73e5c54e45b382123b4222bc24703763e0c07381110e661cd42c28895111e160c4508501058215e413282730c9e191433786f50df6196415b81331d52115c2d94f93817a030c74f4ea59f262c3a55ccea51572050455e4ea58292050c56c41bb83761644730804b009e102a0ddcfb91f6e3ad407381bb00363b447858ea51cae076c7ce805300ae2a540a48a989e1f12ec20941bb9d6a3c3c7688f0b1f6e090c0738fb900ca3a9472b8f9d03760ab417684cd1ecb160c28e83bd1e51204e2c2881302622032752caa315f2076c09387f69caf090c032858303063a941de851d0942395c7a84f0f9f6e090c0738fb9037a019475a85850b0600b4013802f1f7a02f4068851d070a12840b280a91e1606c47ce8f0f0b0a225444e8ea906da3d927dec02f004e00b47db824301ce3ee40de80651d6a16142c182e705da06c47ce8895113a1cd475583bd06da14741c284a11eca2d727dcc585029e3ac47d84fb7848e17247d8814f1d2a00bc04985851f6e095c75a858d0b1e3ebc26d8fb9070a3eee1e985349f73054c5824fb78b92161449c889d121a075c099890d058215e47c4c2651f113ec60a9815115e53ebe0a98af89e5b132c72d8f649e4f3cb42844ef78236040c07e8ad88a1301942fe8627016e14240e54e7d81ce3aa22e4c2470b91202e0f58705816e3b74318462f8dc618ba2ebc58f0b1a39f22e4c5c90b1e16342e685348ba3013473045cd80d203d404245c984ae3e0c2e485cd07960f3c7ca45cd84ae3e0c2e480e700ca1c14551808d016e3eac2fc85fb0bfe17342e885d70c621a1431286c910163c9c0ff8a9501223bda793c06504ae023405b85fb0ba218942fc85cd0c62060c2c181eb09b63e5425481cb04f23ca417682e29def3e74046858f0b1a014c77b8ab109b6142c25084a9155e01b429a80f107aa02b41aa8387061a0dca77bc58f0b1a3b1429a480b83060234032858303f63ba40f584db15623e5476284a91e4e3bdc0e54705812a08ec0fa81f903f63ba410b802d02fa3e747688ea501162a722e4c0e703b6172404a823b03ea07e47748023005a00c4768880b1f5a022c3828f97824e2bca405c585077a0f141e583d1070a2e845d180f102d203522e4c1db01ce01942c18fb11f5e0ef41e283cb079e3ecc7cb85c90bc63ed458281271016141c4034fb58b0a396c7bf8b03006e049c03a4fb38b0a2d7472d8b5a9f630234382812715f13ebe0ed80e700ca160c05b85f70bf617242e885e30c4a3eac57c812700ea202c40380050a06071a7d5c065016e17ec2e886250bee) (ReplayFast.packedGroup 6 0x3f1430486c70bfa189c31a879903b6076471c8ff304be3bdc0fd8b290306148c0f580b70396141459c4e39829e034406785831656060c05b81cb1e6a128428e8b748f33049c070814f06c119ae09380e1029e0d840de80cf03b607647e88b12837b033c061858502ce06f43358799169919ae0b38fe70cd6403471c83d1112a3a72806c5850a9202340478eb916b938e6806812701c238e4806814f018601842c2813d01f63cca805c5fd016d19ae7f38e39201a059c0a7806116c20384046900b016e17ec36986070cd5402e0b380d101861614811900b1745408e06880cf0b060f1c1e58b9d17564086263851c9c7338e40b38279037a2d347f38b61025615d406880cf0192030c2c281cf006222541c28bab1e97136c5d14e39837a033c06185851c721e667a5879916753d2e0de8ed101c204ac2ba814f01a2033c0308583011a02dc2fd86d30cf240845a484db169e14742508f4b09762d1a810c1bd1da2034406180610b0a396c1c28b47061a0c841a4835916893b462c28ed0a03f0bbc1284e3984f2059c06780c90a9238e40ea45db819e03242ed476984f2033c0648768a03312840e8501388de0fda806c1bd15ee3f9c57c812b0aea03440618585112a2c2c26d8b0520170e14017813c912b034406785830f0712f428e41bd8186161444a81bd2016403455d4771819e030c75681c51ea62be20dec165112a2bfc07087830aa215240de82a300c2164c2c6830715f6076c17787712031225607088950f0604ac2ba8167029e034406780612026076c0ec901f1655404e3c1814f024e0d860308f410d3e18a40e2800f000a0d8244ac78302ce053c06780c300c222540709013024e3d0434f86291d5a07147a98b609e8301842f5860b1e81404e44a8783029e034406780610b06408436385fd0c4e07140e4800b094202dc28e8f3987a23a7276dcf3903912256095857502ca076444a8edb20262cba80fd0010d8e407a80dc5850b062664162895c9db701840ec80e1025615d406780d1029e059c3c181650aa215240de82a31db6406a810c783203f18240a78061024e047a80dc5832042160c59b85230a622ce480f8b34912b0764070878302ca15442a481bd0546225480d90231652096473e502382ce160c810cfe316c2148c2988b6316be407e2d5846f134140763638664a0371e0c095857502ce053c06880cf00c23b6e80086c70c1219ae0a780c300c21614093866a912b1e0c095857502ce05940a780d1019e030c0308585165e03840938fe316ae400436386090cd719ac08d4783825615d40b38165029e01843c18281112a2e2c0ed81d901c2049c5b48b2f1fc62d5c046901305da148c2988b8d17120f4423780b71db605ea809cfe316ae034406780c30b2216142c78ef70a4614c45c684db170e3e161c08f8507091e0e0b280610b26160c2c68aff01c2404c183900303b60bbc80c878305961eba80cc16515fe0bbc0b38b09200e053c80bc0b70bee1b8c31e8250a02b2c1c2928b0aa027402c55d80c30b0a4036806813ca0230bb4807c1fb04bd4036084814915ad402e0b38b09200e03840a78061019e402c05b85f70dc6178c5b38ad7007204a403a81d90e522bd2805c08d01122be4804cff31575401e2c283c9079a2c1472d8b02912b059403082811026038409380750bc61b8c30188948f331e640fc489582ca049c0a78061112a2b9407e811ca00b0f2405b489581862252801cb6905022bea800c183011a160c2fe8627016e072c25085050a3a3a745d54ea58b0608d47524fff944a26f276ec015016e3b742e54ffd8d3e18da595cb2b16a23b9604a8ee49fc7062c7f14ffb870a2dba7fcc23116753fde0a18b0e9feb0c1c156467f8cce19fa7f9c091042607d27f8cf8d0a462d3a7f7cf63016d3fb63728feb8bf202da7f4cb5105622da27f3c0951fa93f960a18729158d3f8e04a820f03ed3f8612c822a9e2306247884fdf826221b27eec14315813f660a18aba9f8b040c08d4f75856207a2577c58302ca08d41734799805a04f2393c08d03d11c8e3758f748277024c2c2823304be02f409d46d9812616143cc4669846207e230bc64f0cde1b842bb4575859a024c2c285750252049c3998ad68aeb0b343348167029e03442ba82ed0b0a160c444886f0c2e2c2422988788c2f0b3404985850c2e19ae07d813c8c2f03842c2886f0e4e160c4448061059a024c0dd82790b22046c30186090dc61b1c30b85fd02f6114c09e802f02120e1457780b7174605241b283bf15a6102c43283ab174d19a675982cc8cb71bdc2eec6eb0cb515d61668fc51fb21774425857505e207743914575907615e4334866b0dd61b6c32d86d9056e14ec2ba88869fb304a40938b6715ad0b360dd8fc50b2616347ec8b13059a2a740ed8b15161e0a4458b830715e6049c2ee42cd859a020c56c46478dae1bac3238fc09fb30b3456c8fd91f7f01a47df4fd99fb22a727edc67906953f66166858315e6049c34ac8891076195444345f58d2a199c2fa45dd8b0617727ebc057023117ce34f85f29fa32c3477bc0ef0436097a394c09101de086c76642cd962a0b3415647238af2160c444883b10960b147c445dd911220ec162884a859b04541668a9d0af220ec3918b0f0bba2c347c482c11fa117760348fc5034e075c43f8b130bba38d2391c7270e52))) (q (q (ReplayFast.packedGroup 6 0x5ec57b850503b62bec29181bd15e605a457f81d915ea3f8c57c82b10ee2022c070814f00c2160c5968621144a27e2596cb0b0b0a153c2a481ef13ee18c426586e51cb617e458283cb016d28960bd8af70a0a076c57d8523161606f457981d915ea3f8c57c808b01c2053c06880c300c2161426d8507160a02dc2988e5b070a17ec5838b03061a1b4c1ad8fda8c4316142a785491616132c26d8e5b160914160bd8af702d22bfc2a88549054614141778a250a122bec72a8771037a2bcc04580e1029e034403086210c521a7c2ff85eb016e0db41e283cf1f6a2c12310c583038a0b0c16388be8a0b05ec57b8771037a2bcc045816915fe03842a885490546053c06880cf00c216142c18621038e1284282851d15f62c2c2548b031cb62c141e580b70bf21b943188e3915f20ac426d81ee8a0b1dc40de8af30116038457f814f00c2164c2c68247060e3ef45638b0b0a0a2cb23b8c0cf018605f40c181f915f11886030817b02d22bfc0de8af315ee03843b886210dc618f4766825120053b360bd80e1037a2bcc0458af702d22bfc0a780610c521a7c2ff80b70c4a1b4c33186331c722be40c182b105a207bc2838e558a462c2a71cc1bd15e6033c7f98fd88ee3022c0a780d1019e030c2c287710c521884312869f0dc61b4c2ff863d0cc602dc16782b115f207e40fa803103f60e141258b0515f60f2c1df901492db07ec0fa41c992da07225b5c4db16ad2cb603080e3202d2b660fe8ac91d9a2cba563c0d1019e160c28e84a1038e25b672a82508da3096475a466b8dd6189e36885468c1718a434f860b024117ce2f986288c37060c158861983f607a2284c5850b06406c16182c713cd06fe2c2858312da285416589b482f719ac7c2817b037e142413c8659168114263358f8502f605a45a68ed11e9206f4587812701c2053c0308f42837f3e140b4866b02f603440678583167a3e0c28e85491e1d05ee0b4812701c206f40a780d1018601842c285090c4e05ec30c861b0da61b1c2e785e70c0e17f4563807503b606fc5898b730116040c05b801507920c347fd4ac7824e053c0308003023905ee3138169024e03840a7806102f62b1c30186090dc61b1c2f1863d0bfa2b6403a8035006e00f41288b7308de02f40618ac516d63fc45b84ad982d203840de814f00c2076c5898b73011611bc05b8b711e6a14845ba4ac7829e049c59681bd00c22b1c586811d01f603f47eb8ad8965b189c09380e1037a033c061806103b23fdc2f185e70dc61b4c3018641158e2c4c12581fb03fa07d45884ac7829e040c08e46278a1209e409380e1037a053c0308659162a040c3138b2d1de23fda313c1bd1fca2c52284c1bd029e1e643138b13162a0bdc2844627829e1e6409380e100c2022c7e286030c12050c37186c70a12178c2fe86271fee38e417b8ac69fef01840ec803b00e92b1e563872916593e1609380e1037a053c0308f851fee1e648158b1716d23f1430181430dc6403456485e300ee1ca401d8b2ea057053c7c28ff70f3219ac09380e1019e030c03085930b1a0d840ec902b03ea40bc7e2860702861b4c2848663060e0b3c1588ac30e522ca2817c1bd019e030c0fa8f0b029e01842ba8b131622060c298852316422c941e284db016e38842fd8fa3039540ae7fb8f850b2616342848259060d3fde7c281bd0cd6049c070814f019e01845878b431f8a3fdc3038ac102821b4c56e86631f2640ac59d902d85620b3a7c2c1bd0aa21524151866b024e03840a780cf00c23e145878b430116040c7fb8ac102822b747c981fb20562cec158902d0e522c9c0c08e9103d140b65a085930b1a0c1c153502b83f601847f98217167a2c9c0ee803b049601d4813cf990c813fde0de8ff69f0b06f41408b17011603840a780bd018601848069027171240ac01a8037007600f45648b2f170602a4055872903f60e948018b8703b60efc755466b824e03840de814f017a030c030858305da19ac13c82e31f0a0a0458b808b201a409c5c4902b006a00dc01d803d15922cbc5c180ab0e520e948018b8703b60efc78b807aa05706f458b8103024e03840a7902980c240a2813d00d037a2c5c081812701c2053c0309027205301dc778cef10bc5409e05e80c3006a00dc01e8ac91fe22e0a806c1bd02d6409c5c4900d17060d64812502786b640962068b84a01b06f458b80bd018605040a18ae5159201447f8c3ab01553e1617685830cd609e4171812716860b0c163883e8cd70bb409380e1037a053c0308509161e022c7e286090d8e17f405b8ed1169a05a45a182ef1fe22cf2284c1bd029e034406185910b0a163c33587990a122c4c2ba900d161a3f8c2988523164a3e1437d500d824e03840a781d906c114260a787990cd6049c070806101163f1430186090dc61b1c2f185fd0c4e14245628e39006e076403a4799824e03840ed83608a130184093814f1f8a1824363866b01c21e642848360a003128428e450981c201840ec8509019e030c0be81f91fa3050c56145098bfa022c0a780b70c4e034406785850b06072c250851d1d3a14142848a7d026227f274ecb631fc62ce23ccc061024e053c7e286090d8e18d431385fd0116038406880bd019e160c0c180b70396128412f851d03f607ac0f490010a0a0ac40b48b8c8cd7049c070814f017a033c030866b0116) (ReplayFast.packedGroup 6 0x7a2815c443056215e42c184db084e2b847dcc9fd03da07bc1b985a71f713e4e584842516092b5e58583cb1609086e56b8f4902f63f9c0968f9b025e04c42ed81bd1e16053c06880bd00c205040a1821b078a0f2c7bf8b0515d62b3c3948f93166607ec0c081e9203718cc36983658c0e40ba10dc143025e04c45658ea115aa0efc1b6836503f6086c5d489d703da2ce478086331fb71b4c2e74f9b9f660f2c5b14ad7837a05ec7f38f0b15ad18660a0814315d22b343948f930c322cc274dc1bd02f63f9c785814f00c202dc2fd86d30c0e04b406780c916b62be40938fc504f21fba57ac0d1019e161457a8f39173a408c7894af59f0614945ce83c317352b2e2c28e9a912b16145c28b8b1cb610945c3412d837a05ec7f38f0b029e018444a812d1f3602da096cacb1e9205ec7f38585025a2bd44f18ff102d22d5c5c68fdb09b62e1a7edc1bd02f63f9c7858895029e018456580b701a2033c06480c30b0a3bae1c28fdb06422e0a096c12d1dd6176c0bd8eaf112a06f480bcfe71e16053c03080b70bf61b4c303902f15f93bae56588951e92176c0de817b1fce3c2c0a78061171a05040a180b715ca2b242fc87291f261b9459781fb0b9618c4775445f8b56117a565c17b037a3f9c7858895029e018405b8acb1f3722547a4817b037a034406780c90186161480483851fb60c8458c4ae7870e0e02565c1bd02f63f9c7858895029e018405b85f90dca18c430785db017a033c06480c315ea2b2c55c8f9b0562404409b800f01fe07a457381fb00aa02a2565caf5203606f40bd8fe71e1622540a78061016e17e437286310c1e02f4061902b056204dc0a18011001e2b2c0f481fb0152405c1ad8ad0a057406c0de817b1fce3c2c44a814f00c202dc2fb86e30d1e178c2ed80bd01862d7c1ad814315861ca402880ab16520e1c01d83f102ea01da57ac17b1fce06f4785889515af053c03080b70bf21b9431881310bb617ec369902b028604bc3038af5028240bc56b4af5837a05ec7f38f0b029e40bc57c8abb15ea3e4c30cc1810c3140be030812702392b2e0bd8fe7112a176c0de8f0b029e02f406780c900b201445619011159540ae0bd81bd019e03240c4872903a22ae402b9021899a06da80dc5310bb5405e0de817b1fce3c2c44a814f00c202dc2fe86c70cca17ec36986790bb602f406780c90696128480ac1d504be09e417682cea023018405b85fd0d8e19942fd86d30cf217e4372863106b20c3c1a584a103a207540be827903d24044167500982f63f9c0de90078aea400e37d8b2486ef136c1bb4ffb88a23fc61a18fe58a92104a7edc5fb0da619e4186803100c20d6480c834a9f9f050c56948959e920d0c0de83cf078224445928ba91d8a050c56a46018c0202da320ceaf16fd176e0bd86410bb63cd444a8b749f73061c0c284f30de53e0e2c1902095c30ac40088013026e0dbc0f745db837a05ec7f38f0b029e018405b85fb0da6181c0de8641162605ec7f3814f00c2164c2c78afb024e040c08d82790282050c5708ac50bb6089c7c94f5980c23d627aec5d906990a1618683211f9e0d2213ec28504fa1bca78dcfa115f13c4e72d8ba29dd705ec7f38b57037a3c2c06880c300c2161401d8181002a07ac18684db1f713a263698f128c8306f40bd8fe71e16053c06780c900c2164c2c6858f1e920b9429a83070c8207ec113822b03123b140e881cf098209e448880b71e5217ec17786d3162e2bfc3038913824e3f12488cf5d173e0f1c5d24641837a05ec7f38f0b029e0184320812715fe2be4488891303fa3baa489c1ff122119060de817b1fce3c2c0a780610bce3c6c32081ff1222050c58b49118b060bbc7da89111e52244c2838b248c8306f40bd8fe71d11179e030803b03ba01d42f386d30c82093480f81fd16ad3c6e0de80bd1f062c3478d8abe9f0705ec06780c91f053f5e2fb80b69dd705ec0938abb1dd62bd27dac2ef0562240a7c2c1431efd3e0e0c481d1099a06ca7a4c89502f53d1605b8ea90bee1b8c31e901f16ae07f45974f439e162c440c18b009e1f16141e483cd1e893bc625d8b6c9da3148c5894ecd8562277275bc58507920f345c38e5b17092b6e56d8ba29cab3fcc71cc143159d28960a18ac88ee316142bc85830b560ac44f382d513fa1094211841909b2134c5a48283850609ec379450589b6278a0bdc50502f606f40a780cf018601845798af71612022c3b89007144a2be40fc803103162bd40ec8e391616395458080e301b2402457d4e5581a2032425084a906aa2c0a71cc17b037a2bcc2828b09018603440678a2515f207e457b818b15ea076480387710116053c03085830a3a128471c4b019d6e071a512c17b0a0a2c248038af70ee206f4579808b029e034406780610b062894585851d09422c0471cc1c70c521a7c2ff80b701c6039457d8525160d2c060ed852315f528960bd8af70a0a2c248038771037a2bcc045814f00c216142bc8583144a2c1421284db14fa278c2d282b301c202dc2fc86e50c621a140f5837506ee13cc18d831d028a1bca512c1bd15e6022c0a780d1018601842c28e5b070a2c0c186832109522c041ac834b0cf21b4c2fd862181c202da282c17b037a15442a4858302d20a8c57f8af315ee14140ed81d915f62bd47f18af90562148c5858621038225a428189648c43)) (q (ReplayFast.packedGroup 6 0x1842c187690ee22d7405b85fb0da6181c44a8b93970e0bac13c8b92912b2e9415885ab0fdf2e842c1846f13e11dc603080951faa07e45a48023006205f40c58b3303b22c0425083551ee51da62128ba101ca08dc79c815d011604b40308583019a0f9c1a185cf16ba02dc2fd85fd0da61b1c31286650ed2225417582e704f21dc45a4829116f51dc60308ead03b62dec17b8b6e8ed310945d2815d056216ac16a82790fde179e0ae87708b9f031c11b84251e720574045812d00c2160c7ea81f9169205f40c58b33016e07642fd86d30c4a071413c82eb1f260a045c34237811604b403085850262179c3b480971cb60f7c1c08edf070a2e741c38b61061a0c845ca803d06b2173c5d38ec515a6036472a823704822dcc5a681ff0306076c0f480791e033e643194e55812e0f7c2c28f008b9f022c03080e5078238c411b824104862dcc5a68b8b03b6056c2e74e31878203942c1851d09420fcc7188ad68ed314842f38ba3083e109c098808b00c215e45d380e5077e1da411b8241048608f45b98b4d17162d840ed818302b602dc2fc85fb0dca1b4c31886251d5207bc756820109ba0a0a3b4c5e7174e1da40a885830a3a12842f38ba31caa3c8c1a5c3bf00c20c541a54f2389762e7256bc06106970d6c1a547698bce2e8c5d380c701820f8c5ce831506b62b5c5b08f2306b6179c5d180e50262022c03087689e8b0bdc5bf4769877e1da272acba3077e039404580610bb12e4e4898f9295af2e9c072808b00c23f540fc8b4d02fa062c59b81d9007601e42f186e30b8e04be09780148ed302dc2fb85f90dc61b94347863107e60e1c1b58389071e07b45ca8ad303f63d822edc0611faa07e45a6818b0bb62cda2f3c5210bce090c06980c5084a16143b48895170e2e247a483848ed3179c120823701a6031420c8423084a0574098808b00c2161456b8e551cb60e041c28387061a0c843b48b4b16e22e6c5c981db01c60f3401e83590b9f173c05b476982ba022c03080e507861da405b8b8f0bee0d7475ec6e30d1e0fca72ac0610af22e845b78b4901ca0f0c0c181db016e2c042fb85f90bf61b8c37286d30c7a18c4312824d03de0714276847b05052b5e2f3823d084a057456b45e78a42179c098812d0b2216142c1858f1caa3d1428e8ebd012e396c1c083850062009400f832101aa0eec05280ef099a06d4804903106b60d645c950318b06273422989c49d7b160c7a2851d0262179c72a842502ba04b45c38ba105ce3e4c0818ebd1d9e11bc3c64ebd825a160c175827916de12f475e8b489d9f398c17b8ece9e8b15241f184129cab10940ae808b0b0a39547a280971dbe0e145af8fb31e930c343b44f45825a160c5c38ba116ba0b9c07283c3012a3f540fa8b4904b22dbc0ed8fac9cab022c06383bd07be2e1c5d08b5d01ca3f540fc8b4903162ccc0ec8fad1caa2dba2f3c5210bcd3c061c280251e913a6e04a81f900463c022f3c2c1025a16442c285830b1e3a6c0f19031012e396c1ef8381070a14740188025003e0c3419080d50776035c05280ef097a13340da8f4516622c0c5b681270bcd40c674d842502ba04c404580610b063e4c5d080e5078602dc2fb85f90bf61b8c37286d30d1e18c433c862520621474250903717323e0c5a482810306072a818cba10786039406380cd206140e6567822b1f6b07fc7da4f498b0a025c7a483809e03164c2c7809503ea07e406a818b1e013d160ae808b00c20f343b48b3516962dc40ec8f44a06f0f0c81ac06106b60d32818c0c107c62e641ad9019206207a2819c01106914066030817d0026060c1a59019169140c62c8858f03f640c405480af00aa0eca818cba1078616442c1858f076e2b3c05089db08a60fc274fc0c1018e05040a18aeb1d3e2b3a74dc42502ba022c74d8edf15af2b5c7d94e9b97422d741e180951faa07e4308817d03163a6a806c02501a9402644a8b3116da3e160fe85e09e930fec06a4f0181e208ba76fc095047a07e4018858507be0e1274dc0610b062e645d08b4916660f8c07283c303b214742508b0095af14841e68425011616442c2858f0c22025c1ef8381070a00c41868321077602643b4816b047a07e23b4c08b01ca0d6c76f461180c22d745d080e1012a3f5411e81f906b62d240c58b330bb702dc0ec803b0b9f17ec7cc807886cf3e0c5b68525173506f62988b6e82f72b4c7628ba682d72d845618b5f084a3b145ae412d81c205ec0de80d1019e1614096816b1636396c7c1900884372c2c5c68103056204da0b5cf4902d605a410d812d037a05ec7f38f0b029e034403085850b063a6c2ed86191cb62b5c7a681030562279c4f181370a0e184456586d30286049c1df83670b9e181c56a8fc51752273c78087688c332e7c48883c51f09176e74d8f4902f604b40b581690436176c0de8fe71e16053c05e80610b0a02dc2fb85f90dc61b942f1860f0c621a1475086191cb6405c081813705622e1c806812706ee001c03b501795fe2c1457083768c332e1415886189d373d240bd812d1fce3e6c74d4af59d5e2d520b5cf4902f6176c0968af5037a05ac7578257037a05ec7f38f0b029e018405b85f90dca1a1410d8585206240cc72d90170022040c1bb8b04a02f06f480b817aa06704b45bc503182f63f9c5aa4f4b8b563d2a750cb8d1d420ac40fd8137001e) (ReplayFast.packedGroup 6 0x17ec36986790bf21b94318860f026a2b8455f812d0b0a160c2368f6187ae0f945d44abf80c22afa1b4c1351ec20da27d5c3631f660f045af8ec51fa13d861ee8f4e86d304d411b8369081a24421b4c15b026a022c03080b70bf61b4c33c83691fce2d74593840d16b52c9e7f38061062a2c9c7a7c12d1e8b16145a2c58308d92c9e1eb8b5f157f0d6c1a443699e8a056c09a85db025e0da409a815b01162afc56ec40d168d2afe03080b7081a02542fd86d30c4a17dc371863d00c22db40ed824d03f607dc0be81c505022c0a1b4c08b02b6018405b85fb0da6189433c834306d22d247b98b6f03b6071c009834e86d3022c03080b7025a16142c1831506d22cf425180d308d9128e04a85f90dca172c2fb86e30bc6022c03081f902fa062c593803b03ba005403c80ff06b22b742048b4486d30c5403080b70bf61b4c33c84a2825f02540458061016e04d41188fe308b207d40fc81fb02fa04bc2068b990bf21b942e585f70dc617b4045806116622b3401d8368825f022c03080b70bf21b942e58abf00763d3c5a48315025d3d3e03084a903b22c0255fc5f90dca172c045806116662afc18a8037025d176e045815b0bb53d260308f4e9e8b04d411b82c10aa215245b18ba5012a3f545a78f4506da0a8c5858281026225927a2cb63012a3f545a78f2382b6022c0bd8b0a9d730f5c2364e558bf61b4c3128b63012a3f545a780611d3a07640bf81c505022c2a5cac2410f0523ce14083608c8318445cc83bf0a422e6a308c3c7078214845d045db967605ec57c45d78b0608f425d851c85ab01845a38b5b16da025411e81f903b605f40e342378b0a160c096820b87ca11b20e1c5210c2105ee08182811e6104d62c28237026a082c72d8b9d038605ec1418b8b02a22eac32083cf011601840c18e5509522e54580428382f6022c0ad82b1050505ee06c80e502f50a0e5d585851cb62e741e7809700c202dc2fb86e30bda0a0c5b985d7174e3b141e98ae715a50a0e2c28e5b11e62eac5ce83cf00c202dc2fb86e30bf61b4c33c85db00d617f436386650bf21b94318868f025a08cc3108ba705062b5c25081d103aa05f413c81ef0a060b52141c0970b0a0c3414145db97562e741e78061169a12a41a641c3846e04d45d585850416396c5ce83cf012e022c5b08fd5169a12a40e185ff1716056c2ed41c3826a2d8410580e3038608c45b945db812e3f545a688f30b0a396c5ce85db1eb22e560ed8b7291e7161472d8b9d06b20d6c5ca8e25174d176e2c28e5b173a025c09682310bb618841ad8ba6841704d410580e316e603942988ba688b308c47f9420b846e04d45d58ba30796082c5c585ff16c2136c22c8641969a19041724459826a17fc5b0808b0256160c72a8b7303b623cc7d58459117539560968583046a3d1417345ff811604b40308583012a3f5411d8b4d03f20bac0be818b04f22cdc0ec81c50c521a7c2ff8151016d082e11b813517560f2c045806102b602dc2fc86e50c1e18c4342820b1fce40ac5b0420b846e04d45d583cb0116056c03080b70bf21b943188b4d04162d8426d82b1030607ba105c135169a08dc5d583cb0116056c03080b7083e109c72a8b7303b6082a253c0b70bf61b4c33c8f4e894712a41a7420b812a02dc2fd86d30c4a15e475481fb03ee05f40c58b01038a2cdc25384a304f6082c3794e55812a17e437285cb0bee1b8c2f68135011601841188ff303ea07e456981fb02fa00dc1b4c1bd06d204ba573c1ff15cd2e4e05b85f70dc61a3c2fd86d30cf2025c2c2835b07e60e1c1a4830d07052b9e57381bc97232e1417382f716f12e36096858309b32d0c26c82e693f309e41754621812e16143104895864203bc1dd462187a603dc2f3d00d0709136617b8b4089a7095c5c644578c0e04b42c182eb04f2115c57c41358a92161475c8134884712a42e744198b1a163c29a42d180c22d3c5cf8b75172e076c01e835900f10a0e1c1838707e5070e04b812d01ae038c06c80e502d607e401180d507a62dc47f98ad0837b00dc0514135884a08dc79c815d011606f409a8b5d03862e1c11f823501c239520e1c425026a2d740de8237174a3ce40ae808b00c20ac42d5828304662dbc07180b70bfa1b1c33281c2850708dc2128ba5026a2d7479c815d0116018431084251692160c2d582b113fa13642698419084605742bc85fd0d8e199414182d4826b06f411b8425174a3ce40ae808b00c208ec1188b8716de16ac07180b70bfa1b1c332813503870bbc1684135846e3ce4045815d037a0184212823116de038c05b85f90dca172c0628fd516922e9411d8b870b56034c06585e7026a173c2508f731c562e4401e8355061a00540e18f311f25173e05b85ff0d3e1b2428741bd846e10942f38f3902ba022c03085cf016e038c0de45cf846e10942e78b5d0bce057409680610b0617ec369860717261dc62fe86c70cca2e940ae82b10b560b4429882ef16dd1da65d2854f0a92160c4fc45cf846e10945d28f3902ba022c3b485cf0ee11da607180d916de3fcc56745e7846e109479c815d011601845d080e50ed202dc2fe86c70cca22545ae85e7170e08fc11a8e5596922dbc0ed8faa8bcf16342c785e7046614d22f3c4250bce2e924fcc4cb1ee627e244ac58d0b1e08c429a4769884a2e840728237174a3ce40ae808b025a)))) (q (q (q (ReplayFast.packedGroup 6 0xfa4097808b00c216145c88f4915b63d745c58b43170a05740368e5b170e148c26980b70bee17e42fd86e30dca1b4c2f186850c0e4064186801100262cbc1aa84a116022bfc039811c95b716141e183bf15b53d760ad8f49172204bc045812d00c2148c05b85fd0d8e1a7481e8f5d169a2d3c22ec5ab08de11727aec5851cb6022c0ad8061016e17e43728685025e160c7ae8fb91fe60ac44f3900d02b6022c09785f90dca183c10d4ff38bfa1b1c34e85f90dca1a140ad812f0116402472a4fb98116056c03080b70bfa1b1c34e85f90dca183c0978011026e0ac40bd8ff31ca93d762c28e5b0bf21b94342812f0116160c7ae8fb90562279c778900d86ee40327dcc5851cb617e43728685025e022c2c18e551f7216ac51c4f5d8bee1b8c34785e300c2001c7ae8076a07b16142c18b9d173e16ac4f387d305622d6c81bc231206d40ee03080b70bee1b8c2f18079000a2c0281bc09503ea40ae12d80d49e932e44097808b00c216142bc8583018e034c1de8f4917162e140ae8e5b07c62e1c26980b70bee17e437186e50bda183c31886852032001c008801306360c7409b902b16ae0acc26d8a7d03d60dd42d284f320630e2c379502b88b207d456481fb071e028a80cc37706e22d5c1c7845915912cbe2c28e5b170e01842c8858f061a001c188807917060764597849d00b61ca41db8340a01b16ac5d1500987d216442c285830b1e3ee42d5845d07da0dc45298fb308b20eda7dccba316c20dc422c838f15a53d265c88061025e3d241de808b02b602dc7c185fd0d8e1a747dc815b077a05ec7f9c45f16113e0e2fc86e50c62183c0ad808b159639545708f829f73056c1de8faf969a117c5a74f838bf21b9434283bd0182031c097808b15960dc41c38389071e2e5c56a805501553d760ba83f6966304bc2c28583173a2d1c5cf85ab13ce0ac45ad8fe3166207644724f4982b60ef406980c701160f7c1f18b99168e02dc2fb85f90dc61b942f6860f0c621a1430d8371000e2b845c7cb5b08b207d456681fb0145186e06080c701160e1c1c4838f171e2b3422c805516b6186c0564efb82b6022c030800715c201e45ad81d91fc62cc25c8c08b00c20f041ad8b910a463d245c5815d1df53d265c8852306b60f04045806102b63bee05b85fb0da619e41a64ac1967611645604ef1825e16145d58e551d9b11bc766434d86860d241a6830d062a13647b98ba497230d6c1e0808b00c22e445c58b4302ba148c26984a91eb92e461e0834307d2022c030815b17220f9c05b85fb0da619e42fb86e30d1e178c063835b078201842c28349061a001c1c18077070e05d41f84b9187be056c1ad83c1171b022c03080b700c217e42fd86e50da6183c33c83490387056c097808b00220c5409b82b1038504be070812e96f714842694af5881a3e8458141c9846a3bea09ac12d00c2160c12182e705d614741768279094212ec7788b4703b60722097c1350b0a160c096812f08d927e6003834889b316140c2c097070904be09a858d0b1e0f5c1f28535025a160c0698185026a0f845c8813507ca0f5c2c6858f0a6a04b42c180d3030a04d41eb812f17120b9c17b8b7c825f04d41f283d70b1a163c097853482670d6c03084d8825f061409a83dd026604bc5c38eaf16f504be0988185026a0f94269812f09b60d6c4e444d9862a0d22099c185026a04bc1ee80d3025a160c09984d9170e0b9c17b8b7a89b304d41f2854907c2153c265818509a6034c096858309b627dc25484d88267061409a83e509a604bc1ee83bd01a6022c09680610b0604cc05b85fb0da619e43128b8d030612a41a581cb13f22e1a097c13507ca0f5c2c6858f0a6a06140978fe715ea2d5a097c185026a0f9426983dd07c20f5c1de80d3018e022c09680610a9e152426581311f062754097845916763d247d785d8825f054409749d58b22163c04c838f076e27527c1c58316ba2e1c0fa825905cd27562c189d713b6140c4ea412f830a04d41f284d307ba0ef40978ac2830b03840c24e9f8502136c4b24b9587ae0f845cd4abf80d608cc06a49bb96c6116456a44a58c1e18c434284a4830b04d409685850b0606141ee846c8f2709047c14185826a061435ec5850b0604b41de846c86d30bbc4de418586d2056c09a808b00c202dc2fc86e50c1e18c434281850d7a12942068b988d7b061435e47698b062e5235ec585026a160c09684ab08d9169e03084a11602076c778417b82b6022c0bd44ab87c20f945cf4185826a04b42c2858308da0da4045815b00c202dc2fc86e50c1e18c434284ab094a061403585fb0da619e4158813501a60f5c5d0835b203207a40fd8e9e894b0ac40ad808b0af2160c213841f15c2136c7dc41878b4e1bca0c2c4ab0a020d0c1b4808b02b6018405b85fb0da618942fc86e50d0a18c430782b1025a153c2a484cb030a2d243b48f7303062c040e587930f2a07a40ed82c703f62dbc4dd8e9f1cc5061628085490686153c26582b102b6022c2bc8427083e2b8426d837303de27dc0f684f3030e061425286f2895704d42c184ab157e2e941f28b9489573fcc1b4808b02b6018405b85fb0da618942fc86e50c620ac409a84510af2160c55f8b4916de060c0ed81ef03d23d44276847b09be12ac35e86eb0dee16b445f4ff3957e148c5d24abf86d2022c0ad8061016e) (ReplayFast.packedGroup 6 0x16142c182b10b56279a3b8c45d17520f545cf46bd96be0f545ad445d87b20f8c5cd413383920474119808b025a160c09982eb1d5e09e459882571f42117218dc31b016d117608e812d046607247f3812f011601845838af90c422c1405b831d06372e3c2fc4133839204741198fe7025e022c09680610266148c05b85f90dca1a1418d8ad70116018408e8233039204cc29180b700d604bc09685850b06395415889e70f1616ac159c0d501ee2ea2099c1c90116018409980b705662e241eb8b8a856717e4372868503920acc08e8fe7025e022c593828307ae0f747b0831d17410ace1f283d9174d04ce0e4811d04663f9c097808b025a018409980b70bf21b9434282b306372d5c5c484d30c420c745c342b38116018405b85f90dca1a14318860f0182072408e823300d604bc2c285790b06395415889e313ce404409b85ab0b522e5c008800f020e04145d48e2503d21dc427684dd0d7a0dc2099c08b0b0a15e42c183df07b22e845c48b5f062a0ac405b89e313ce17e426a84dd0b521b943078685026604da0e4c151023a08cc045812d0b060acc175827908ba0c6c57a808b00c23cfc0e4431b85660474096858304660b9c18d812f0b0a2cba22ec2b3023a0c6c7fd8eaf1e9e2dfa159c31b023a117415987690a0a40945c54afd869a2e1a282cfe7025e04b42c2858308da0e362c28b9d16c22eac72d82b10a0a2e8a159c08b00c2047422e80b70bf21b943428fe7025e16142bc85830a460e345ab84d3170a396c1598b8688bb0c6c045812d00c216142c1845d0a4602dc56b846d17152b5e2fc86e50d0a04747f3812d0b0a160c2368283825e022c5d58b6105060c745d1445d863604741198fe700d604bc04580610b0a148c05b85f90dca1a141c68b5709a60c745c380971dd50e362fe86c70d3a1144097845d1de10c6e08e8233025a160c18d82eb1d5e054413c838c8b4b244c58141c980c207221c6c08b00c202dc2fd86d30c0e244c57e438b87c62de218ec31506ed0c6e56b831b02b62df41f08b8486372b5c08e8fe716d604bc04580610b0a15e42c180b70bf21b943428ecf16ae2e142698e5b07c22e1c5c582b389b640644f18a7d06ea0c6c18e82b30b4a0e2c1c686f29d9f04747f38b6b0116018405b85fd0d8e1a7456b812f0b0a160c7c1845f1d9e0ac44f189e709b6140c4f084c1173a0f745cc4ecf96c20f845ad4ad795ae3a860ad815915fd2b5e5b5812f0116018405b8ffb0bf21b943428ad71716134c1ee8b87062a406256bc11d0116018405b85fd0d8e19942fd86d30cf217e437286310c1e3fec060823300d604bc59382b1026e00440078ad703d212840fd9014964f3f9c5b083dd0bf61b4c33c8fe7164e2d7272ac5fd0d8e1a74097845f1ca904ce099837096fb056c0ae8b8a96d70f8c1f28fe48393244c58441c38bf61b4c33c85f90dca183c1a58ad703862e1a08ec12d0aa215242c181c902392d5626d8b54966314945be4b2f88de1f247674a13800a01d22ffc5ff16c11f2e76d80b68d7b1124379434d8b0a02545b587ce823b04741a6853117110d36097812d069a1af43e547d3881a18661de86188f970ef42c285231e722eac1e783cb1e2640f21a6c34d023a3d3c09785850a9e15242c180c701a60f5c1f083e507ba3d845ca8b4b1742132c2548a7513c229e426d82c50bb6284c12c81f4869b0474097812d0b0a160c1a685230f962d345a58b4f0b5603dc4f387d30faa03541588ff88f97056c0458061023a0d3429180b70bfa1b1c34e812f0b0a160c3e583431cb62cc459782b113c63d2c4f34b2f80da04b47508ba716c203dc5974ea182b604bc22f4b3182b6022c03080b70bf21b9434286310c1e04bc2c28ba91caa2b2c07b82b103062b841b8878b03d20e1c05081fb015e2b523e5c11d025e04b42c2854f0a92160c265903d166212a43e589e114f20ac42d5903716c12cc62fc86e50c62183c0ad812f01162ea472a80f71d410d360ad811d025e022c03085850b06031c0698523016e17dc37185e3069a2cc41ea8ba716962ea42d589e705622d7c7f181f9166a00740168ff7022a0464576434d82b6022c03080b70bfa1b1c34e812f0a9e15241a184cb1f5e056c0458061016e17ec369862501a6031c09785850b060d3425489e114f20ac416585ab16c23d4c0e5434d82b6022c03080b70bf21b9434286310c1e04bc2c285790b062eac5d48e5507a61dc41588ae113c6279c09b837109aa13742d481338892041c08286f2823b0d340998b43023a04b42c2858308da04bc04583e107ca0f745c284d3170e12a418a834b203219de33b8b8f8dca1a12099c133069b0f041e283bf0a462b2a099c11d026610341a64b2f812a08c406a434d8a46022c0ad8061016e17ec3698679069a2d1c0bd8b028c37025c1c0434d80c20d6c1a6413382b60474045806107c20f7405b85fb0da619e430d8b4702662d2230dc08b02b6018405b85f90dca1a1431885f70dc617b41ee83e101a6031c0978b2f06b612ac5cc861b06ea0dc426d8007171d2cbe045815b00c202dc2fc86e50d0a18c430785f70dc6178c1f283e107ba04bc5978b990c363bec1b84b2f8116056c03080b70bf61b4c33c85f90dca183c0978b2f05622e468198136965f022c0ad8061016e17ec36986791caa176c2548fe31eb20d2c0ec8b32823b)) (q (ReplayFast.packedGroup 6 0x2bb45688b350ed2015c06080a8839309047f3858316be04161ec878280b300140a881c3025e022c0308585020a02dc2fb85f90bf61b8c37286d30c7a183c31886850c4a01640e4821b17122e145a184d31cb6076c5c38f5106ee12841888e2b1705086e097800503c611740a8808b0b0a0ac44f18137001e07a40ff8f7f04360b467c78b4e84370544045812f056216142c189e700c2076c7a882d10435072602c800502a2022c03080b70bf21b9434281c3023a04bc096858503922e245c28af516862d5c72d8e9b03b62e1c05f83671c562e0c1888371070e0ff21b3c09509420e320e4c05902a2022c0308105016e17f4363869d025e07245a78add06cd07260a8808b00c2041405b85f70dc618f40e1812f0b0a160c0ed85db03923c8c47282d18b0a140c4f182c504a1072604a80b70bee1b8c31e87cb160209e40be850903ee07ec125405982a2022c0308105016e17ec36986250bf21b94318860f0bee1b8c2f181c3023a0d0c20c81c900b20ac45a184d303b612a47a840598a92153c265811d025e022c2c2858313c6279c3c5813713c2003c07f850303d22bc416881fb03fe016456a84a381e202a20e4c10502a2070c045806103922d0c5ab84d303b60254254838d96020e2e0be81f703f63aa20e4c12f023a041420c81510116018405b85fd0d8e1a740e181c9169e2cec1418f4f06cf117c5a6428381a60f4c25183151691072609781050a92153c1a184cb02a2022c03080b70bf61b4c31285f70dc618f40e181db03920254754825103f614240fb827902fa07120e4c3430b0a160c5b18fa7095227841658a78826b018405b85fb0da618942fb86e30c7a076c7db4105820a14840e18005025e16145a581351711041629081c3000a2d2c5af8b89012a08f40fc81f502b605f40fd81048387001408e812f025a16145b881c303922dd41418b6d02660f5416a8b5109b6238451a807310dd0b5611d8e9a85070b9459e8b750b2616142a785490b1e0d0c25484cb14ea278446f81d90506078c26d81e516de24dc762822a85072d4411d8b2a83870474045806116d2056c0e480b70bfa1b1c34e81c316da2da45ba815b025e103422f8b72838704745b4815b011601840e480b70bf21b94342800516e204bc09685850b06070c7f38b5106ce3ae414141c396e2070c1eb8f4e83930474002852116e1001600283c1078a0efc56d8237159504d60ed81c882671614571400587d204742c6858f000a14d2083c1db16ed04160458061016e17ec3698625025e076c75581c504f21422002c133025a160c002824305d604143b482910715041608e8105026a04b42c1824305d609e4045806107ca0f8c5a38b9d03b605747d680b71f4a2d6a082cb6d07c61e4c09a4005826604bc04580610b0a15e42c180051fce1da41f283df07c62df45cc8b9d170a2d6c05b82b10bf2278c4f386e509aa13742d4860f0c621a14570813706e2041c0829030800b3a84099838d0a0a047404580610b0600145c28b430bae076c5ab81830b4e147406280bf1d5207ec0ff8ad8800b04cc280811d025e022c03085850af2160c05b85f90dca183c00282b113c6279c09b800f020e041416a89e108f6157c256866b0d690b5625d85a7168d001608e808b00c204cc1c680b70bf61b4c312850505aa2d6c002806d09760d741aa831f16b10b562c1823d0bae147425082d48a0b04bc0458061018e034c1f283e316fa2d1c5c281db016e17dc2fd86e30da618f43128ea904a207ec28481f504f23ab45ad438d8a020474097808b00c216142bc858316d22db40ad8e5b07c6175c5b7879316a23fa459e818313c6279c2d380b709ba27842fc855f0dca12b430786b5026e1bac08381050c4d04ce1f4811d0b1a163c099853483870d0c2a4854f099616142c18b69167a2dd45b985ab095229e2099c35b025e16142bc85830a0204cc1608a391c2a28da099c38d0ed204b42c28583026611b45be413386b6022c0308133016e17dc2fd86e30da6178c33c81c30a0a0ac45a181db13f201e2282c12f0b0a270a0e1c08b00c2047405b85fb0da619e42fc86e50c1e078c0978fe9172104ce099838d06b6022c0308583016e001476f823d2002070a002c08b00c202dc2fd86d30c4a17e4372860f0bee1b8c31e85e3025e2cec5ab81db00f2000c0028137038a0b0c1284133823a2da45a88edf02650e361f4811d0b1a163c29a83e51fe10d9e5b48ad716e90ace06980c703f207d40be81fb1ddd072615888b482670d6c5c6411d825e04b42c28583048e04740358fe7046604cc1de81c90a0a0d9c79c838d09a60acc07b80d50faa141c3e7438d9e7204bc3e9838c8a0b07241de823306860f3415986210a4a2442159c5850b0611b45d341c9877a16142c183c108da2b6a099c151039204741198fe700d6091c097808b025a01842c2858302660acc17582790b4a0d9c12b8913016e17ec36986070a0a03dc31080d501221f3c26d8e38922704b45af80f701aa02447e845a58116018405b85fb0da6181c28283d50b4914160308913160d0ace09981c9023a08cc7f3806b048e04bc096845d06ce2bf428282b3164d2bf65c484d301ee188457e80d4856716141588ad70f160aca593c5850b062d8c5ab8b5f0b5603dc3ea80d488bb2e5422e86bd0ee22bd456b838c95eb2e241ea8b8495af) (ReplayFast.packedGroup 6 0x2c6c017813e869b04dc2918059025a3acc002812d163604bc0369036826f148c02c8005025a01842c2813706c6025c1c08385070e00bc18683211d2a2c645928e21007a0d641e7834f0cea1b8c338832e826f04b42918eb3026d0b560968eb2826f0d0c488800500c22c945878b1f025e12a418a8fe3069e2c3433e817f03b21a7c31481c6825f00148034059800a15d4096858501a6016409b8105025e3f9c1a687710d7a136c16a8b9907aa2e821a6c0d3019a148c7f382d10b0a031c096813f005a03ec09b83bd06863f0c13c834d0c42086c5838b5f011a3cc21a6c53107cd0b460028575025a2c8459286210df504be0028059026e041406980c70a4615d409685851fe21dc4168813f005a03ec08481f90d7a136c09782d59cb618845cd412f825e086c1ea8b9885a32c841ea8b1a826f034c06380050aea04b42c283d71ec20f745908ba1027e136c01681f916bd01661de80d3019a031c291812d00c216140728059026e041416a8fe705a204fc01680fb021207441a683631cb63ecc5818ae9011a049405b8fc30bf609e4744434d87d213041f342d580b204dc082852305a904de06980c7000a15d4255840d07ba04dc26d8b9885ab03941de80d3018e04b4030858505a204fc01680fb021207e409783631cb63ecc5a38b0315d2023414081251e6504be1de80050aea0184097808d016e17ec369860705aa136c5a48b0506ce2baa16ac06116162bc41b38b4e825f0ef406980c700c201bc0978b3b15f2023c14080b71e762b7a168c0e5077a034c06380050aea01842c28b1b164a396c37d8b1f1fc611640fa808f161a2af40fd80b700760e3c7b180a280b3034c06680c70a4600142ba812d0b0a0b5409f802d021207e416881d109423fc41ee834d06b603941de80d3018e018402c812f160a2bac0468039024a2e02168c0d3018e1614096813f005a07e408480fb000a15d42a8854905463fc41ee82d1069b057c5858b050697136c57c42d181ca0ef4002857500c20d341a5808d016e17ec369860705a201842548b0b15e20d9e1408f9e869b0d0c2a4854f099603941de80d3018e01842c18059174a2d240978b0515d6060c0468281024a3c9c4d4434b96c612a459d42d581ca0ef4002857500c22c9416a8fe71e161bec1ee810517250b560028b2506b603941de8575161e12a416a86fb07ba0aca16ac00500c23f8c22c8b0d157a07647af42b3800a2c9458784a9068615242a784cb01ca0ef40308583020a2c8c2d587ed016e17ec3698679206908de3c98eb31635086e002812d01ca3acc59041c99dc2178a08ec005025a161458b8b570126047209bc005025a161458d811d16b504be002812d0b0a2c7c5ae811d9e8e04fa082c15f02c62c2205ac0b71d7a17da02cc061011e17641a5400581c20012007cb4309a616142a7854909962e142548a74800b04bc096811d001e0ef409b800504ae0b940e1821b079e3e3416a8f9b03b60722002c521023a0014007813700b20ef405a812f011616145b887691696076c72b88b503ca238202cc50105820ef4096810516f6016209bc00f023a04bc2c985850b1a04dc11b81c305660ac4183831d85de26d2159c00f046e16147a684d31cb60f3c30c42378a4204dc00783bd000a04bc2c285510a922e243b482b116962c1c14082a312b906fe28481be826f003c08e812f0b2616142a885490b1a04dc0e18237079e0f2c7cd80951faa18641838e5b05462e1c141c2ef037d08de2c985850b1a134c5b180951faa2d3c18381db05de230210dc00f000a16145d483cf0796186472d8ba083873cd45ba4137801e041c09b8fb3079208dc5b041379f561842083c3bd1dbe175c320410596e22d4411e8e9a801f047409781c3001e041412b82e5026e041c0e4c06100de16142a785490b0622d447288e10a06079426d8f2d11bd04de08e800f020a0b9412b81c3000a04bc045812b025a01842c2854f0a92160c02c813705aa2cec0ed88e511c2140c46f84cb06863ecc78a80b71ede3aa209bc0050386003c02c808b00c20f5c09b80b702ba17fa09bc12d0b06003c06982eb04f20b9c1768005038601641ea83d7023a041417285fb0da6115c09b8283168d04de03081db056501665af823b00b104160078005025a160c12182eb0a4209e40458b07020605647984059825a160c175827905ce0bb40308b5f012a3f5475a81f9169607ec0be81db1ddd003e0e18005023a04bc04580610b0a054402c8fe7016e17e4372860f0c621a1408281c9063a003c5c484d3170a396c5c3834d09b60ddc1ba8013070e07ac0fd81ff159203c4057400f88ba0544045858505621e2c09b8419001e03fc08181e903f607fc0fe8f7f202e086a18ec1c9020a00140a8808b00c2070c05b85f90dca1a142fb86e30bda04bc2c283671712134c18e8b87012e3b141e98ae715910d9e0e4810502a2022c03081c3023a02dc2fd86d30cf217e437286310c1e04bc2c285830562278c4f3878b026e004400780ff03d207ec0ff81fd0832086c281834e84372bc456a8b3900ae128a0e4c0591fce2d5c0a8811d025e164c2c681c90a120c1c0df41c99fce022c13c8f1a820b00140a8808b00c2070c02c80b70bf21b94318860f0b0609040e4821b020a2e2210dc005025e022c2c282b10f1604dc00780ff03d207ec0ff81fd0a42))) (q (q (ReplayFast.packedGroup 6 0x108406d809a8843001454e838f1c4e2c821c0c2471da10abe00782af000a2aac05e80c906ef3afc51242af801e033c06180050aa2152429182af15622d241518b0505020e041bb8b5c87032d240328ba50116053c2c182b1030625a44b285070a06072c31485310d3e04bc7e442af801e033c06182af08b207e41b38380855f003c2a885490546148c05e80c9055e3afc2a8854905460abc20bc6b715710f9e0028ab70fee2ad456b8aa308b20b5210dc42515ae086a1c6c5ab08de29b21c2cb5f16762be41df80e902f50b462c8858f076e3f4415882d11fb20a047ee4381800a0b560a18a9485a316144b2895d06d6256a157c00515460ac416a400f800a003c04a823103f20abc1b38a9c855f003c04a823103f20014157836715550abe0458523001e025411881f9004607d40fd84591fc6056c157838507020b421c5c01d01010b4600282d115610e1607b83d501a90e06007809504620dde0fc83678046007471a42d1800a2adc1e58aa100ca0b42157c523001e025411881f9004611642a8854912220a8c7f28375055e2d245828ba1159e037c0bd42af8b1e164422c83b7012a08c40fa81fb03f215242a784cb1eaa05f40f182af06ce0ddc0a18ac086ef163c2c883b70b060a045838abb16060e3c4ea84a90596298a1b3c45903c6160c1b3838115820ddc5a543678b0a0d9c4c943818b0612a45cd8acd06ef0e3c4c4850313190d9e4d3836b130d0abe0458b0b175226ec74e8b9f02060d9a0c3c2af030d0dd607b836f87ae03521b3c31500820e3c06f80a3002a3f6c2f842d1800a2acc54f8a9500820e3c06f809b9fde028a007c00f0a463a84142400f9e160014291828505a2003c04d8aab01e60d360028aab00da02041a5c04b00922ae204dc5510a920a8c2c182b101362d245828ba500ca060c081828112d22594281860b0395026e15885510a920a8c2c282d501e6026c1a589e3026e136c1408b4e86970ac416a80f30136103411bc4251f260a045a6409b856216143b5876f12ba25941b6813709b60dbc0818b4f030605ec09086090d8e174c31a801503d200d404d81fb01522b52007c2d10a460a142a4854f099608dc0078b86846f1524291854f09960b44142855105460ac411b8b49160a2e947b9828112c508de1688523050a15442a482a31e163f947a283d70562161411b89e312ba136c1a68b4e846f0ac416a89111eaa0d2c1a68b4f046e2d2a1a6cf5503060a045818b07161604dc25480e916590d2e06080cd0b22163c4b2836b12b63afc1db42d5800a2a8454d8e9f156d0b462918285000a2a8c5ab8b5d16762be45b1806901e60f2c0bd82b381b63afc561421b9756086c5d44285a0060b32007cb43170a134c25484db001e04c44fb427b81d202da11bc0e91fda129210dc5851d9904d623789dc825f03a45d0412d800a03a45594079884a002e237845a800b001416a8fb0800b04b4759812d0016038410d82d5025e04d42c28e5b00160014030854f0a922c3c58d8b1303b601e412b84cb079e12a47a187471f5904be0968eb3001604bc096821b8b0608fc1758291000a2c52097c0e1025d04fe5778ef91d4904be16a813500160b040028b13163e2c3c09783cb077e2dec590412f83b6001458f808f001604b40308583016e3eb42fd812f16221b4c12186251ee20baa09ac00b025a3bf2082c3e50ed101661de83c70f262e12005c00500160b5458b400b80b204140058fe7026605542c28e5b012e00140968549026a086c58d41358b0a396c04b812d0a92086c002806116263c2c59280e3079e02dc2fd86d30cf204d414284d8826b16342c78fba82670f7c3b4400b82aa01642c281051cb6025c1b18005025a002c0998b1b168e038c09f81db021204d2005c059020a161472d8097025a1524005821b827e00bc1c283dd0825002e03c8363000a01845928b13161e38841e780e303b6086c26c832116320d6481d8f210016071a10dc00507a60f741598b2080f3161472d8005025a01841ef8edf09b200bc1908e9516322c4c58d8b0f1e1600f41ac80e303b601e42f186e30bee02dc1e0852116410416082821b020a016416a8005164a04bc5898b1f161e023c1e5823702be2bca11bc1db01c602540028061016e17ec369862515e60a041c581c484373f9c16a812e826f0d2c585411d96de2d4426d8b74820b00140968b6b023a08dc08e8b6b00b204b47598104826b2c0c09b8ae8820b001458f8b1b161e10340028b1b0bae2c440c1857509aa13740478b1303b6038c03085850af2160c0828b231e1e2c0405b81350bf61b4c3128ea91d5a07942b1827b13ce108420b86f2823b04b4759811c826f0a040928360823b2dac0028b1f0ed201640028b13025a16142c1846d000a2c3c0ed811d047a2c440c183c7011e038c2ba80610b0a160c08280b70bee17ec37186d30c7a1a3c3128521049a09440e28b2103ca0b1c1ad83f306d6279a08ec315000a15d42c2852116420d6c718836b118d01660028575025a01842c2852300b22c5c57f84d3012604fc409802f02122b94092811d011a136c5c38e5b070a2e141de83d307ba086c5c48b8b06b605845c0411d80b204741188b5680b3148c09685910b0a163c02c81371fce08cc75982d1025e0fa404b8381070a225455f413780b200140968585026e0d3404b8e5b070a) (ReplayFast.packedGroup 6 0x278c25286e50d86142c250838b03a109160798fe700d60aca083c53100163f9c78581070a4608dc079815b00d60914158827d05060f8404084c1003e0d52141c911016e019c3cb84db173d09f615880f3046601ac2fc85fd0dca1b1c318866504f6097c0fd81ed1eea0604040804d09b62ce213dc0f302b601ac176902d04f2020400e8fc2848b3f9c119806b16c62d7c1e5824516b60d9c26081d0848b03cc0338315016e17ec369867906923f9c03583570102013c5ac423782b63f9c0028585156e2a8c1e584db0562278c3cb84a504371b942fc80b70a6204b2083c005020e2aac079834d1fe22e120fac0b70bfa1b1c34e845a820f002c7f3810717462d7415881f5174a16ac29887ee83eb152409a8412820f002c291810707cd061e1e483cb1755041e5be8fe71e16003c298818701d20efc0834187974e086c5af4107820e061c5d58b610562136c0c0879703871c140f741878b0a160c212821b071a2d8a09ac3e30f25041e2c28b29166e0ac42128134801f013471b400b80162c3c0328b1f011e003c58b8b130b261634183815501ce061c59283cb016e17dc371863d020e10620c3cb17161e0b342a88549030e0db41414187811e039c0aa806505de3ca40fd81871622025470f4187800a2a7403481ff157a04760768ebe820f407c0028a9d01ea075c79b8b0c8017041c0078b87011605440058f4d16d2039c5a18065016e17e4372863109a600145558069083203d40c3808116ae006408e4187800a2aac0c184db03d607ec0ff8186823b03d403485930b1e3cdc040801d009208bc0fb400b9686047400541879e3e2b2209bc04d010104761f28005155601a47a280bd06ed002e290815101162da4073806517160f2405b85fd0d8e1a74212800b1711041e083800f02b6022c2c985510a92160c2c683070386030c067811d16922dbc5d2806505de039c1518b051f7a0a044ab89770562141c5ae896d1e5104760e180bd019e030c2c68593001e0c1c083811d03ea07e41b4821703f615442a482a3037e107c213815b011615e411b82ef01ce3ef41b6818709ae13441228af704fa04da122c0651e51061e5a78b3900ca075c7554137837e107c21385790b06061c7de411d8aa21524151858d0b260c1c08e81bf02b6022c17780e71f7a0db409b8063016e17f43638665048a136c0bd8b3a848b056c5a78b63050240b208ec11d1fd23ffa0e1c58d0b26003c183810702b6022c2c2858303862d245b78ba505de039c122827b174638e423683bd070909ee5d285850b0616ac50a8131138109165b782ef000a2ac4034858d0b260c1c2c7824516ba07a4158809101da09ec1c041c3801e041c0e1842105a1061e26b84d112ae061c4bb44218b0a160c236858d0b1e082a1c2c065012a034c1eb81f503f6085c7958eab03ae2cd2168c58d0b26003c183810705a20e141ecc0ed1dfd0e1600285850b062adc3fb8ab505de16ac50a42d18b1a164c18382d11f9d070e0028aa5167a070c1c2804901da00147198aa4870b2b1406d817b15f50da604a85930b1e3b9c0fa42d18aa2152422b427b81aa082e1eb853482d7001455b8aa309b60ac41b4410782d608f404a81f9031607d40fd800f02b6022c1058b4916de2ccc03281d705de039c0838eaa8417003c0b58095047a07e40c5817d0046007410580bd046e02040028aa101ce3e7403282ef158d08de011801d000a0204552420b8b1e164c04a823d03ea07e40c5822f02fa008c0fd815b01160014083820b07ca035407682d11549082e2c68593060e056c045858504160b4407680d507b20f8c7aa8237169610845a642378116056c13d85fb0da618942c68593060e15442a482a3037e109411b8b3703ae0712168c0051542039c7ce806505de3aaa105c0050b0a160c5528b7301da109406a83d916e211bc50889dd058a29b20b5c00f02d6082c0028ab1017a03242c9858d060e3afc0f4420b82d602f4064800f0b2615442a4858d060e0a8c10582d105623afc0028aa1154a2a6c177828112ad0b462908384841715442a482a30a420b420b5c00f02d6082a22ec0eb078602da105cb5d05622dbc2c985850b06163418382ef04160e062c289b50b0627045d18453136d07a65ae8b6f0b26163c81c416b83d20f6400785930b0a160c2c6830702d62cec59e82b105de26d4212846d169905ae0f4816b0b0a0f645a2416b80ca16342c9800f060e056c045831d02d60ac422e838105de039c4de836d016e17f43638665046e40b21c0c58d0b260c1c2a88549070111762a8854916e6115e2128381854606fa0b5c0990b1a164c18383e90aa215245a8816b05070a8c141431d8b26163c1158fd105623b0418e84251f6a2b4a18ec58506390abe002858515462a943fb82b1063907a60f48b3b0562003c59e85930b0a160c2c6830705de26d4212820b169907a600782af0b2616142c1858d060e0e0410580ed00ca056c04584570562060c13d85f90dca18c40f481fb1e3d09ee13d8b71174e039c802427b877e09ea22bc58516a22d845af842185de10942378a10870315442a482a305a10abe0ad808b000a2a845598aa3154a019407583bf016e17f4363866502b60014177902d05022a6a007c00f0186033c0a782af163e2c3c047806507020a145928fe308b207d40fc83cb161a2af40fd801d0082)) (q (ReplayFast.packedGroup 6 0x2a52152c00515390a160028aaa848b09146b3428382862ee213ec6cd0c7109ee0718f7684930af4113424582863212120c4ff044d08de0a18c8c8463050c0a08c4883770504672416b9e1218c205bc0b702d635c41ec817d8286324a0b5c16b1ace36ac6e38d210116056c158810300ca060c14081ba82d70f640b5817d043735840f4c14318fd05f60be8d03037f050c62b417d830602340be8c6b01ba07fc17781eb0c621b9431f824e82fb0a040af8183011a0ac40f786310dca1984177902c820f056c03282811f8904160318e90816f041c0828dbb1bbe35c46e58c231a5e040c0ac80e30306022c0ed80b6826b040c0ac85e30dc6180c81740b7826a038c032809103f607f46ce8053015202c407883871c0a04ec70383650da617ec05b83c1081a380a09dc45d078611bc2fb86e3026f1a3c1fa4105820e04146d38c031aae345c158815b02060504664901b00a202340f781ed02fa06040fd81b11b0d0476093815b01c60184158808d1f8a180c30486070dc61b1c36985e3023a18d433181ed049240b208ec061011a3d0434f8637142607ba082c1050502340c6908bdf1a3a022c0ed80e30562060c0f786310dca18fc80f4105820a2fc46b38d0302be1e62082c0650116056c08e82b1030607bc31986310da61b9431286611d5a40b408282ed054904760ad813b1b8d041e09b811d020e05ae6ab813f828631e2083c281020e340a08ec11d026e022c0ad813f1b56369c6018d1718f20ac4030810303fe05ac0f6413f82b6022c032813f1b8e34841588183020606ee0f7816b9e5e18ca09fc06502b6022c09f82b1030607bc31986d30c0e189475681db17be040c090413f82b604ee68e8799181504de6dd8ddf1ae2372c6118c930116060c0ed80e303fe04d67bc81ea823b355c5f88d6718d6358403281db011207fc7b5411b887211b2083c08b050234845ef8d1d18ae076c07182b1030607fc7bc81ee820b37640ed8c1881030c242cc830080fb002c2a88549027e002c2c1807d05c61b4403e81050016196403f8049129a1be40404105820a002c11a858300fa0bac20b8106820b002c03e86590a462d5412b407d8aa2152403e829e8167199c344407d801608d42c182f705ce030c06480bd00fa002c11a858305ee0b9c05e80c901663afc00582350b060bdc17380bd020a097a059c0b3001608d42c182f705ce05a405e8fb100f2023c0028aa1156a2a8c1e4818304be07ec0f5821b0c61041e00282d5059902ce00582350b060bdc17380bd0192030c059807d88b219a400e807d000a0b5454e40b3801608d42c182f705ce02f4059825f01923afc082c5930b1e003c11640b3800a02ca009c0151f9a18a2005c01300160014082811b15fe2aac5c38b6900c6054c083808f01ce2b9407e8123026e059c09d8ed68237002c002811d0026002c08d813482770f2481141379d66002a09ac08f000a2a940738a9b00c6057c5b38a9901fa048c7598167156a0f2476b41058026002c0028079020a2bfc5558b8716d2054c083808f01ce2b9407e81231d66059c5c58eb71dad04160058005020a047608d8ab0820b002c00985510a920a8c2c68593060e041408dc6d900d201f405e8eb2820f042435b8e94820b06fc09581bb06da023c03c8093000a16145508aa501ce2a6c140815f016e17ec369860700b21ccc54c405981fa048c08d401380b2002c009800515561b640358e3480270164035800b0256004c0dd8fc3003a00b474a80bd00fa01647f38005156202ce551852309b62ada009c059002603cc00586d91e39004e02c82331fce01ac005800515622a8c2918ab7002602cc55a85ab09b6001454d85831112048c5b38a988167024c0b38374802700147f38aa309b60f2c54d806302aa023c1198ab3025a02dc2fc86e50c621a14059813b03f607ac009818106e62a7c1c78ef7152902ce2fe86c70cca00140aa827905da0b4c2d58ab502ce3aca03fc005155101660058059000a01fc5554059801615442a482a300b201fe03480f30db2020203cc06300ca2bda02cc12b0376024c00285850b062a845588a9b00ca023c0aa82810a462adc1e584db154639f47f18459046207e40fd8a9f152a00b406d804101363a541b58167133216ac55a400b80163f9c02c8b1f050a04d458d83c7062a01e47f38f0b162e055409a8b1b00ce2c4c07380b70bf61b4c33c82ef048201ac03f81891d92074203fcb13026a2c6c03382411fce2c447858b0d03fa12f47b2407980b2002c7f3852305090166005806b000a0414555807f020a2e1c0058fe71e1602cc20c852100b205445b480e7026a2e1403380b70bfa1b1c34e8b890ed20f9403c8b8a820b16342c980b3060e002c7f3806b000a0414558811d03d1041600580b30b1a164c1838107020a0d2c07a8f1c825f0efc1e58ba8820f02cc083841880ff0d2c03f4107801602cc2c68593060e04147f3806b0ed203041f28ebf063904167f38005154a0abc082816a816702cc0058005155603cc0358376816714c40598237000a2ac4079800b0a462e947f38b5d02b63c2c5d0812f078a02dc0838136846f018c582413781e608cc2fc85fd0dca1b1c31886651eea09ec80741079fce2d740028ab100d6060409b8b328167148c0058fe71e1608dc08382450a620ac405980f3046601ac2c28ec709b6) (ReplayFast.packedGroup 6 0x18846e880f10c5218b41118d8c8c5b049c10dc21b1fed188668e8d6102b2022c31083c10786373c2068dd28c43049c2df85e300ea00f42048dcc840305046b041b987b20d2c05b8419040206e2111c6210152088c11085a08c5303c41d680aa837306e4078864e8c333e1c37342f985f20ab214cc03d00e906e620c83d9069602dc0dc820183ae076c5fe8bf102820a4c5e641b98c72035c20c818307b202dc0dc8b1d17e2080465c80511a06049c30f82991a9a07ec314420183060b04094827b0bc63bb431781c503d607bc1008269056e3e1c0a586e6837318e420c80b703721862312c6250bc506e606b81830cd2199c09386311a1a18b40fd81b88ccf19a430f86370cda07ec028815101ae02f405f8065011a02c41c3813b037234346d085fd04f20bac2d185b70cce368a336c63703f6187c0dc8d9e8cd319b440346658bc619942f546398832060c032808d07b2024405b864f03ae076c5fe8bf1185a014c0a880eb0c71193e1ec864f17e2340c09388068c9f106430c864f00a2014c334866d8252049c65246698c3e050465d44198832355a331c14119b519060a08cd28c6f039c3164619883202dc30c80bf017a03b40788c2d01ce05440c18065011a18dc7e48ec30c86071413c8fa905c118de1e183c1185e10346154619816e1064331866901ce0d2c31b8bfd00a2060c054864103f609e430c81ea8c7318547e48ffd0c7118561de83c307820f146178c2b186205a403686148cd301447194667878a3f2425e850c8ccb190c7d486588c7718ec170466387b219860a08bcc8cbf07ec056465983063bb432bc1c504f20b82327c0e3030602a40fd82988c83014c0dc80ab0446088422786210b4118e631c81ea8c3f038c0fe861e8c331864319463b84860f8231cc1fb015108a62b383e0844b08a42ce82248c6f060c318c1fd053118b60c182988c4710cc75184268c2b090c06a4419816e188c30a8c0303ba1062314c1b3015202c407886a08833361c6d98b4902823324149c6070832125c2aa82930555189e17682e08c47185460181411992188c68b46259e0a17fa311c12701ce04d403a803d081236fa0dcc051023202a4058802d01e21a840dc462185f20aa230fc181007607ac78080748c2b0f6409f4105820a07aa308cf3d1f210a667bc81ea849f01d410dc5e3023b3c147c840b7853202dc122404b809638ca05bc2990436047414c81830c2a3da431f80b71ae231ac17780db03fe093a05bc11d016e09e40c182990c2a18d480e81430c22324a30ac1eb0c2a07fc63546199f4610ca30ac1ef03d60ac40ff8c928533047405b827907b20a646ef8d671b8e3044158818303de18cc79e8d21024e109a14cc3d9023a02dc13c8299181617f468e461381e202a2150c56f05450a6608e83d9016e09e414c8c230bfa34ba14cc18304f20a640ed8bf105de0ac416781ef1ed2198214cc18304f210cc3118f6903de0ac45f885fd1a0507b614c854d0541047605b82791aae36ec6d38dab0562047463c81ff03da18d480e861185de0b3a090c103024104766ab8dbb1b4e36ac05b827907b2300c08e8d16827703ac09d409b8112026a2d8c57b0b61183e0368e488c170c8c72546098786404a22fc3d108bd181e02b8e5880b3054c02c460381e63afa2ffc153205d17f60a98798837b02240de45fb8b023e222fcc5810d6517de02b81b08be30b945bb45db8af638522ecc57b1ce5175e2c28e3e8bab0014716407580c201d203bc06100ed01ee030807a89cb15f427244e38afa138a270c57d09c1137e2be84de885715fc21541c580ca0712051c089014507ae04681ea86e7023c1b9434980ce0d221a7c067069d072e03281ca838f01940e3412180c6048208fc063023d0dc6047837083df02340f745ad8af616b215ac581056910a62bf84288ba715fc70b42bb8b020aea15cc58105710ade2c082b68b5f15ec2d741ed811a07b22e5c6db0d551176375845c8b8f1bac34545bf8dc63f5a21bc6e3086d16f637186828b7719bc33645b98cde197a2d4c66f0c9d169e337863a8b4b19bc316458b8cde18522bcc6a50d4515d6352868c8abf1a9430945478d9a1b02284c6cd0d71141e36686808a0b1b3435644578dea115a26ec6f50d75135e33386ca897b1a7c36444038d8e100a256c6c70d3910e6372843889571b9433944a58dca187a251c6f10b151176374858a88b71bbc2c544598dda162a22bc6cf0a8d100e34b8402802b175400a443b8ba6005221cc5cb002910de2e38014859f0ac40ad82ce886b08ec0fc443380ca3ab2213c10300c63bd2210c06b1f85107e2c186568833015c72f41f1812a07c21bec09706f902c604880b0815b024405641cf80d6073a1bfc09706fd0e0e04b838283a701ac0e941d180d607420eac06b03a907e604a81f883e702540f941f7812a07da20bc5830b7d0f9e2c185ba87c3160c2dc438d8b0616f21c5c58508690e162c284368703161421c43778b0a10ca1aac06d06a9021603480848157024405540a9812202a2057c091015d04e60498138827b024c09e43758b0a10ea03ec36300f90db60028f9486d303d479b4367800a2ada1b2c00515690d360028ab286970014558431d800a2aba184c00515590c060028aa485ab001455142d3800a2a82168c005153d0b360028a9a8567001454c42af800a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc03dc04f1c6500d624e8340801f00d4007807b020a302c0938d1c80f701ec0b8800e80f7003c0e1807b024e340a03dc035001e04d40e1853103060194046807b046a086c05e814f02d2049c69481e91f920bdc0f7421b80f6086c11a8065011a05440938d3b1a5207a469e82f70b7e187c34780730c11086e03d823500ca02340a8821b1f9212f40938d2905ee0b9c2d185b70a1a34fa03dc1510306019410f807b0462049c0f442318306087c0a8806500f6086e0938d3b0782086a10fc1271a5d086e2068d3883df3ff41a341e99a760f0c69e41c3826a003c01a81c317e214c40f441eb843a16820f4cc19185a07a4611829902a20a0c17b82350306019404680910c2a180a0f4cbdf03060ac40f78635203a0a040b982ce838700d40078fbf038632e40918d0283870f64118415b864a155203dc08d0562070a007c00f01c201ea083c3d506a901ee007807b17e2041c06d8c6a80f7003c01a815b00f63efc0dcc0db177101ee03d80e90a6230b20adc2310cc2041e06b8efe801f04d401a800f020e056c0dc8dc8837714541f041b99ac207a468e810302b20bdc11a8ef7043636320adc00f1ac204d4083803502b607646c6872903d1056e6e58d6102b623cc68e4107801e00d460581059ac23efc320400f826a019401a808d001e041408381bb18d600dc0f581d91a9a14c46bd836100ee178c2918d031afe054c0dc41eb806e01d42f18d6d030618bc0f581fb046a0bdc76986588377041c11a81bb03b235346b682f71ded06ee0838d6d046a0bdc77b8d4d1fee06ec2f1814f0cb106ee11a808d00ca3fdc2f185bf0cb214940b48d7c820f05440c18065020e08dc10f80bd03760bdc11a808d1f923d6c25e8f3d05c20b9c13c85a3084e14342918d3e843f0bdc11a808d04be07ec0f58f691fd606ee0a185310a46325c1e28c9882fb0f0c2df4107820e178c0c1862f03d607ec0be81bb01de3c320bec1070bc6060c31781eb03f603bc11a82f704bd041e11a8ff7020e0bdc3948d96820f03bc0c1808d00ca3bdc12f81fb0a62148c0f58d9f043e368a082c1051ae205540078105006a04d4083817d1ae10d866bd835b06ba35dc6ba831f00b612741a084050a520eda0bec36103b235340be80570306340c140852d03d607ec164c5f7005a04620bec53318d5041e6b8852b02fa0b242f18ff7020d0b260c18eed0c5e10cc16481ee8a5735c40be836191e6340a0dfc2fd0b4105f60ec81078e523532082c00f026a04140ec803506c205f401a8135001e04140ec836103060ac40f786331e7a041c0df43618c46060c15881ef0c663cf408387291a19041601a8135001e060c1b08d2f056207bc3198f991fee01d4686803702090d862958361050205f429583610502040c10d86238e523672082c72918ad003e09a8035001e04145f88d0302a603cc034823503060234032862304be07ec0f58f691fd60ef42928d7d02d23efc314452587a20f0c6bf85251af518a665c80d501220524635462385ee35b2082c10501e60a660778282820b188c0828bde843f3da41e28fea820b0a0c04881590696060c0468065053205040fd821f043a2f340f580511ed23fac30a8c2d0c520412301c6031fd50d1e1a3825e8c5b087405446239dfe012c118461f830602340328f5b1f46195a301c25f1ed20d1e0fd81ea801f04d401a83471ae22fc40078d028a67052465c400f850201ec63581550a66003c6a645338306080c0f5852d8c663cf408f434782860d1a20cc43f08b10d1e01a8135030610640c1807b068d14ae0ad81591a5d106661182b103de18cc79e810717bd0d1e64982b103de315c3198f3d020d0a667cb80a900a21982149c5330a56168209fc0d307f904d66ab8135027d09162e183e6826b00d40778135180601846ab808b1b4e1ca46c3818102a203840a08cc900a202a40fd85230a62370c6e083c5101506e61e285be8277113c2d041359aae04fc03d8034820b14cc2d040ad82d202b205bc30f069101ee0348602806b00d46ec803500f63722056c2431c7501ee01a8d6d028600d46b68035191a106401a80b707b2306403d81271a5101ee69481bb03b6039c03d80bf017a02b403a803d081237c2056c0e70cc901ee0ed81bb00a2039c03d863703f602b41d58135053237c203dc1db02a2039c04680651bfa18dc0fd80ad070e04d409d807b1bfe0d6c2068df6806b00d412280350832039c0828d6118d6060c0ff81eb0c663e6468181b917e2076c01b812700e906e66358149010632e2082c105037207a2127c265056906e60a181db01ce315c08181270c3e31c40dc803d192a12740d981fb0c6d06e6093862500e9041608281431772315c0a1812301063122082c80703ae050c5dc85d118e100d605b83d9069606e46d58d671b8e304429681051bca00d40ec8d930526198a01ac52d01c2054404580351a42040c127403581e2060c0328035007a37841d580ad03f607ac7b686331ed212847cc8feb1c5601ec1a38de28a5b049c690410581c205446908183020614b40ec8d9300a6188c814803d1bc212740d981fb0209188e1ae835b1bc2378c24e84cf097e18860c681b68a5b188c13c82aa8a4f393421d422387aa0ff2100c52d0a4e16820dcc3d9069602dc0dc8da71ac2302c03281db01c6080466980511a3a056408185fd04f2) (ReplayFast.packedGroup 6 0x13b40f286cd0fa204c430c46d98582107e2b2841e8d1b0b2c34646b9841231f2149c781040f1ae43bc800f05261ae436682070f911b4e2c08f02840f031404880950052024c221813104d216046ad8c6519fa081c25185b9056e0a040e78d528da3128c2d481a91f151b0e27986ea8d731ae40ba87068d730a4c22385810d7213c433746bb8dae383a35cc55d088e160478180970122139c27984ed0dd61f94227833907711ad622e86d70aed1a7e65a814318810a4e00780c500521b343ad81cf0e6e1d4406280c3012e025404981311ab635b467e8d5303820a043af8d6905d614446b784db0ec5003e37786bb0526003c37145338b521b84707400f8d921d4413480c5017200640148093039e1cdc00786b50a660bcc0d8869f0222012c13986cd0c8a1d6c7c38131056e1b643698d5103ba2f9a299c5810eba111c33784e70a651ad62ae8581087a113c3ac83931e05003e0628029039e1b243a882ff05ee0bf400786b4872713ac3b1400f89ce025c048809501261684366844f0eb61d6409884eb0d720e4c00746b58d92031417b8029039e1d4413485810d3e044436686b50eb51a7e361869f05621b4237cc091012a08ac11284fd0d791bc624686ed8a0a192a371c2930eaa1b2615e8091012a096436446db84c6045413942938d760a4c3b786db0f1a111c70786d708ba15f43ce46db89da1e72365c3cb0b9d162e0a18c388527024404a80930526162c36586cd089e1d0439f813101423182365c02903f600640d886cb018a00a40e78091012a1b6c37186ed028631ca376c091012a07640a18bb28dc702e402586c28db702e400c80950126353c0ec8e3317d11b2e04a80930de235122c5c2930d76031401481cf03ca1b2c17b858a8d73313462f828118cd162e21e85810efe1ae43688111089e1f1427980a10b16128a368c09101261b4434f46cb83ca0a4c35d80c50052073c0fd80190dc61bec36d81b50bee1dfc3a486cb038213343f546e383ca1ae621e85810efe1ae42ae844d0f8a13cc781418f831e3e2a149c6bb03f61bbc00c802903621b8c14986ed0b8a168427a86f90de11bb60f2874903421dfc2ae86e98ae21a8e35186d685271b8c0fd801900520a4c0f286e90df606c436d46e983f6024400c802901260bfc2d084f709ea1f143a481b50dda1f92149c6e3018a00a40e781fb012e024404a809318c233ec6a78d610d9e35141048d5905fe0bdc14985a11aba13dc6b18281071e1dd2371c091012a024c17e87050dd21b8c37dc0910126080c0fe8c628dd30bcc09886e90df61b0a382c2f305fa07ec00c802903621b6c09886f10dd21bee158869e8dd307ec00c802903620bf417980c5039e02e402586cd0eee1ba43a046f9834206a43a246f588f21232379c1e50d871b0c0a186c3012202540a08c3c8de3024404a814318d91bbe06280c3012e160c175800a8ddb02840d18c5c8dd713b43e246e9812a068436d86e9056236145fd81db1b211ba66c58d0705023602366c0970126112c1c046bb8f3e1aec09887d108961e7c35d81310d991b961b584e28dc731841048d588db7024404a809318ba35140ff8d468d771b6c35d874d034217ea36dc6bb0f02031401480930db6073c3a681a10db11b6e0fd86cf803200a40d846bb8f02031400c80290ece0af436782cb0fea073c3a686db036e13f435d8e528db7024404a8093045a13f43f381a70db3350c1408cf88da70a045ea81d919f11b4636582811936052462646cf857a024404a874d0bf6066c0d3822d09fa1f9a25ac4b50aa91b3635687d08d9702440498caf0292317a30cc5810c320aea364c4f904551b1e22d850509151b0e0488095012631840a48cb08d8311f42aa46bd803200a40db4427884e138235dc59f0b36024404a8fe08d7304c43e74375812e024c23183748d6f160422e468d8b021a32351ce831f151a7e04880930d3e1a8a145c55d0516177e2b885df0dc11ad622186488d67099432446ad812e024c1c046ab857a096418546a58b3e0c2a351ccb70292319a34fc1410286310a34ec2390322074234bc2330d091a3627681e50dce3e1c15a468b832e06642aa4689811a3f22342c18903a110de032817f086d1a0e1e583150d0312a41a7467d86fe0614226838a8cf3023c1e485be8ceb339c1ae8ce08ce7386c2b94671865a0dac705466f9daa383a0e4c1c9069119b61f183e08987103419283e109860d52212c42506e119a626d83728ccf025411d80d48ccb018c76b4663893a06da0b5c24b02d61c9a330c49f09f613f4058464f87b6193a32ccca9081a328a08fcf3f023d195e23b848c8c9f0c8c1aa458b8b160532320c5cb0d7d18e627a85a08c6f098c2d48270853313a414c4635858a0ae2319c339081518c62b784128c5f042409c46298cba188e7328fc08c3f15bc14e461584c209ca304c4530855180e11d82e68a6717142d0452b8a5609ca296c48108fe00ca295c53b0ae1105e20b87d88a4b094c815450d8a2e0352219c5670719109e2a3845a882f05d43904361894614dc2b843478b021b9c1328f8705750b3e13282ba8533023c046828388f2138a11bc567082d08c600d81b0843f11341c0421b80aa02aa0f7c057036d07a606e83910086026a0e4c1c900ed06e607081b88093012405541c380423a4a0b8c46106ed04d627f83b8820b)) (q (ReplayFast.packedGroup 6 0x2eea143c069152e01ac5e08bbb0566017c13f828717a6098425a42879eb63d5c1a7801106320c5c7988287094d09fe2548f5b1eae0d3c0088319062e3cc4143827f094f15c422b86d4849b01a408f824d0f96036c5e740098cf63d5c7268f5b00123e4206dc0cd01760ff4034806b17822eec0368bcb00be113c20583a10756054c5e68bad011e0f1c06d8521094e2f4a28fc47909d21232258c5770e55126e2188e92849b1f2c126435f9d0609da126c11f019a02ec036824d19e60ff43af806d19e614c466c84b10336126c1af859f075a311c11782090ec90d7e0368cf30a6233640358cc703b60d7a283c3a3188d0d7e3a585770dba141c1af832b081512c6035806d198e33cc2988cd903b6328c3a585770dae3a0c2fe827f04e1093608f8359037233b412684b10bd232f2258c06b1996076424d874a849b01ac6658339093a32f40ec874b0e7a15dc22282148373033405d83fd0a4206e40358cc519de12a41e783870196008c1268ceb062a1a1c26d81f919a109360358cc50a62335c0ed80e3070e032c01183a3188a022412681f319a207fc7b385f3037906e61c3853107420eac258851f189233dc04483cf0371147e04783c7037306e4126c0c9004207ec09c824d187e050c659424d80be038c0ed8ea9049a18fc2f781bd02a630da258c06b00be330464e8cc91876038c1e38037096207ec0a9809a896301ac6668cc90196008c0f98cbf03fe136c3b041b980be06e46558cdd19ee312c07181db024e054c04783c7006e3c620dcc06900be0f3c28f81b9194a336c624812702a6076c04480370961147e25483cf0196017c011808f062a1a1c26d81f3193e30f4667803701b2076c0938153096301d47cc8720893715dc3ad86de88ef37e410ec3591be505ee3a28746823f01b4034817b023e305c3bb821d0812338a10ec17b00d201b408f8c171a4e0494088821c87df12742f442e982920504634411f85d20d740bd806d023e0fbc20481271a650fbe08f82e902f604a40938658823f0ba408f821d86ba05ec1f6872b0e2615dc36b86dd0daa1aa42848e11043a1c741f4c44f0c6508761f4871f043a1404288873107d715642d643e98ab611dc258848f03b21c0a10ec06d00d615ac2658475091613a4392411f85d20d740bd83eb07da0fbc3c3872b0e261dfc2bb86d51c221bf41f480cb017601b4035805f089e10247048d33077636f408f8e011ce21cc42e085b70b4214d4179821d04bd11c62b584ce884705045f742e980d205ec0368bdd02a60fac1f787cb0f062f2a0bdc3ef07da0fac1ad817b0b8a147c2ca85970b82108c24d847105d21e42238c41500d601a402f8c0517ae10c4601808f062a0dc405981530c010ba620a806905d210c42388be50d062f7a174c0cb019201b40348c35082612a42b7856b05d21d743be4471881211c2341c3150d0619dc1b8447188e21e940bb870a8f530b1473847a580d205e409187a90f5a2a5c5e98bcd0ab212a418a868709a23c0a3c8c35706b60fb41f48069184e10c41d9871302f21e9224dc3ef07d60d6c1ab80690f222f6c24d8bec8f2301a4204879117761f3e0a08bd48f2301a424d8bbd02a61e0e07e81230f05126e045815902ea3b62140c08b0501108e06680c900d601a402f802508da30145f18c3503862fcc04581590c0219fc0c28683185d05ee1ab835b07d60fbc06680c900d2008424d8c270f9e11b43c885a300d22f6c0358c0100be022c0ac817b184216dc2118c288f9f008400b844b0232102a3e5c021002e04623ccc31506e11e467498bec8503054c76c41c38192070a08fc15f0502047a24dc49b0f0f033406480690b06161423683648937126c20284090f0e0d6c3c882ac8f2f1c8c36b4793834e3e2a323c6470aed1e462d080c9017601a40108017057a02a409c878d8f1a2eb40a18bbc8f1b05240a08bae8f0f0d5c1ad8069182a10243c3449b804a005c27b849b06811e1e1f583ef0ed601a45ec8bc701fa054c3c1c6fd0cc91e063bb8c168eff1c5c1f684f70e251de6036877906b60d74674477980da01a45e5835717911dae034876a8eef0d6c1ae8dee8eeb13f4729477189fa16823b7c6ed04e11dae3b18bc700d21da60918bd88ec7049c0948ca08ebf033405d84f707f91d760348be3050230923adc579088e11ca3aac7b30e2205e43d14751824e04a4653474780d601a45ff8da903ba360a3a2c1db03b2363a2f4c017004606da003c5e90cf60d6c1a4800700ed1d060bf81c6809f013c730473f9c8a0d521f1c3e306a906ee2e081ba8e6715a41f3472181ba3d6a383ce8f039d1a1e1b9850b097a1a1a090c15902411c1603181611f910de6193855482e311341bc81708dff0cfc02b849e8df7137432246ef8a221bae2b283e08dc715bc2aa46cb88f2122a30cc3770c9e104a058c05501610ed66fa8c1f06b237ea149cbff1b5e0d646d842079b4a36cc26d8db8836b1b240074087888e3c0a007c00f040e1d543b780c50172024400c8029039e1cec14981c10f2a38cc2668791036a068c5fc8c6f01b234240498d49012e365c3ca86ff0ede031406180870502365417581590b4614443658d9a85271d5404b8091003202540148da518ea36cc0ff82031b52360c2948531036a12741da8db51b5e0e243c34207852609a410387e10fe21b343e8843f0ece) (ReplayFast.packedGroup 6 0x117422c86d71cca14aa2ebc675178d16f61af86d68b6b114c74645ad89d2285a294c01f036d141e1678e6f1f15130e23d850309c9062e0c5849e849b0934707433d867a12d60d7849e8963096405d44a982ea2122252c57b0937156478144778822130a01ac05b0069001e072800688bf0224390444d808217a221bc0650a0d0fbe21f8608879b058c22f43b582ce126a1d8c5c50d5506f606c81bc800b00142eb427b811616140478b1f1cb62c6c0468b111fce2c3c76f8b250a9e152413d43a98b0a04f40178eb101a206140b2800a83e3170c0f84025897200921c9c4f307250dc62e086ee85ff022c04682ce84f712a42658416848b06a41064221822209da0f8c2d70e65071e11981d48387159c12241bf801a0d22094c0f1015d047e1f281690b6e11b207fc46307150126076804881bf059c31740db81be0f1404d40cd8ab20bfa05dc5c50a69017e25d83e28073007c08c40258a96153c747823303a1008e0798084804303fc08f80230042036c258835906b6009401c805f038e01a4166820080bf11340e181c70752314c0a18cfe8073009401c8405075a0ed201cc069059a08041c3812901c20d6c03482cd019a0324035805f076a34641d883a5037e168469d8d23011e0f1c18a827b0bc616f42df837102aa055c20a8d311a8216d42364025825203841ad8039019a02ec0358025002e0ff41da8d190682122424e8d0f03b205fc7fb85e5094a05240d5865f18b103fe08f802101b603fc1ac83cc81ff047c01080db08ee0444035803906b607c41da8d1907de343c0ec875101c23fdc07f85e2838f052462c40ff9dda01ac68c817f038e0d142f98d05011603fc21b41f183e20884035853107de148429484b503b2077468844b58252038401c806b00ea178c776814918a212d462d45298292313a0f8c0cb00d6345409485310a42347c69b81db04f612a42f18eed1ece1d0468d81f11a1512c608f847781b60f3603485f30f9d0ed61e6835906b634d208fc02301b6048c08f806d0e2e12c436f8579029611cc15584510c610bfe74585ac823f036c091811f0e2d00fe0a9803e82f706c424f4159886a0c1a051c7271ffa1a2202cc089011e31e201fc0e70cc9008e06d81110ed601640348023183600841e080db17b203f437e815301d218440348bd902a6017c7ad402380b2008c01f860d0cfe00840348c15061e01ac5ff806d0a420ed41e78680807f01a402c80db08462f62011c0db00d201645ec80fd004208845db803f05fe0e1c1d08c19062a008c302817b02b217cc5f54023811201ac0348bff0196017c01185ef087217f40bf8c0917f207cc0fd820f01460374607417b80b201a406d83af17b1016602c80e301b200841ad835902f6376c6eb8221190105ee298805901b200841ad806900fe02ec036801708ee323c20285290a5e18b42d0405980420d6c036806b00b205ec23b8db51fee0fbc6cc417b81b60164010835900d605ec6d7827b0a62375a0bdc0db0072016403a853107de05ea211c153075f03f47c8405981b601640a085f319f9016602c80da844302ec00b83ab0155016607e86248043016406d80c900da00840a08221027235e2110c0210192036c211835d02720882174c44d076d08860a0812901c201b4034831d017601ac02f801705d235546b58d011ae602ac0a983af074a0ec46bb81bf011e0efc6b28f1704f508661628e8c80b3036c06680c9017601b401083fd00b2088410c844d1d260ba2110c0cd01760ff41d6821980da01a418e820080b3108c06d806d00d60864110853100da01640ed81491905016609480e10072032c064806d00be01d42f185eb1e0a190c0a48c551906016480f825104f2189c6484221829231da10cc0cd01760ff421180db07560e8c05d80170152050409480e100720324036806b00be008410c8221027235dc6a58d5f1ae6355468083111fee03f42fe85e48847108c06d411f88de047a211c06900da03240108139084517f60468183087117ce0648021027107ae2768f0281b707ac06d80cd01760ff43e581b9889e102a06dc1eb01b61f2c0dc45078112037430043cd80d22f6c1ab8be0837301a43bc8bce81b701b403581b901b61f2c66340db8be60f3401e81b901b6055c07080cd01760ff4036805f0f96328c09385210a6233d466c83d103b601d42f186790b7e33c404485068be70f341ae81b900da1f2c67945e98412028a1e6c06d03d606e43e58ce8837307ac1ac835b0f9606e467642ff819a02ec1fe41eb879a036c228806d082615bc15541bf819602ec0df825f0a5e07aa0dfc2ff037d07160bf81c48b2b16a413b43cd8bd2036c036840919c632841e6816100d6330c6508069178e017c09386fd0b2a14c466a45e980da01a42048bc719c60d6c673459581c6076c2df86650bc6000c03a44b589521d02249c4f1035209dc1a7c6ed09250c667bd8e6c862f3e1416a428780fa0d2a13fcf7b1f81036e3e580da849b1b5c7418e6c81b7036c03680691796093414340db81b60d6412681b906b20d6c13f8cec850f1c5c039874284ff09fc1f78cbc84ff01ac66581d90e85036e126806917a2103c0348a9700d62f045dd805f0e021f7406d8bcf0ef20f0418b80e904fe2f4c14384a10a462f14034806b17821d0c26781d7093a2efa143c701050e1f5a18bc06902a6))) (q (q (ReplayFast.packedGroup 6 0x8aa562c90b034e223a561c4d90642002a15ac2cb04d20ad2560c10907152aee0a48aba957f05240a08c5e8c0305540748600847b08f40fc4abd9876050c6574abb8282319255bc1a7034223f23f3c7e703521d9a01dc03b156d0a560ea81d1052a3a3a55cc10b02312ade0ee8074956b0ea41524ab3806e01da558c0a1103108e600d8238955f09a415b4aad82ce04e2555c08d011631820b5c18103fa05aa11cc02f068106460c88239039d1a5e34b8a1d02ea213a34bc17702e621f2012c0250d2e127a554c3210fed11ce1e883c508e52a8e03180650519092627c82488a4f0a3455180630a4d2a9622580fe8edf044432a473d8e7a14e43b7473d8e7a15ca551c289051a057c7c8437d87ba0df2550c449094924a615e825912512a7e7c382b693ab016c4ea4a9d951e13bc53243af9d1e074a1b7c161075d01a607a806902d20dba54dc3c7062a0d2254cc44b07152a5e27c8e52952b0b0c53a4a7d9a56049c60e4a7984c628d253ac265056d29b609585f894c704447e34a5f8aa6152c14f44578b02099422b4a579d061604132845708ba10f43ea47b380421eca528c5530545004e0bf80130389108e0918422867b13fc19e46cb89d21b2a4fec4fb1d4d113606e844c84af15ec4fe41c98b0a2e7c12b8e5b001500260318008800f0d7401e80768007049c003835b1c9a17fc00880030391146e2b2851b07cd28e61328a35822a3f1a286c5150a19289616d82d901a9285622985d88773024404b83b894270b1440d49699cc201fa3b4c9690a69094e116822f04a607e23b1c7630df71da45e344e183ca264c37d84e08bc30c042f082ae870b09941c249ff86720eea4fec5810afa27f24fcc3370815275e27984ed13ad1ae66e286b91b11275604b89d484bf161412f4385858a0ada18bc30100160c5c168425f81961b8a08dc11b070905ee0bd837e81a7034c12f4891817a224212fc0c104bd27de0bd81848bc33ad42f081ff05a9278605f80d307fa14d2118c02d0461275619080329383261c1218f80937b096411749bb92d202ea0acc5c504b2056411343179d6a0c5a26cc4d9001526d627988d4935308fc0e84987848614724aac98712a9269e3fb83808c371acc30d496d919e23ac1f688da929b25344b64953858a25623a2c95317f21d146c1499383423e2a4c3ca9303ca27fa065c26b130d032603580cb019125a605f80c10a39254e4b48952930f09b4019497787ae0ff24bac2ad00fd25b64df82cb12e925a60ee81d717fd25962b7826d0aa9258e08f82a092bb0b0c41f49539b521d14607494d858e0b144b3410b8216155249bc26504c6257a351c6a31ced0b9e47581c1150d032606482e703d924b61a782708f4706a43d145e787be179a1fac5f507e924a62e28306922719bc25289a48edf1dbc24645cb8666102a248c4f1035211642e58e6504ee09c408885430922102a37ac4e90de9244627884e912a123ce07583f291bf17041f348c78b821cca051c1830145129e2ae84a68deb15c470d86f49183170473545e7812e179a248c32b09211cae0d3872a8e8f15f43a3489583521c92380c1c1095d0e6e1b5839a864f0c9c380489181a20ff2437c3dd0c35204e2bf857d14a11fde1ee837e842b08542b847b78afa1eda3fac3610b5209c429f853b1e051fbe3f784eb09da249a3f7ca5709e624fa3f6c2630aba0a22388c0210e211fae2ac855d0ab626a21b0c6e106c1197e32f83b88fcb0ce4190837e8fbb1f7427584ed12611f764a984f314cd1f663ec84eb09da24ba3ecc95109e629923eac5450fa91f5e0d082708fab39ec20547d3831a06c23e7c1a711391ede2bd857f14f91ebe0d087168f5b0c841c147a58ab215744d6452b8a5614dc29f8fc68f471cf473b476f8a761dba2b6c4f10ad918de0d481a7112d15b60d48636890b15b424285548f2f06a40d3889e8f23111c2218a6a8f0f0fb4239478389da24d23bfc1a111cd1df670e853b0be51de608a88488ed711242238a588ecb111c2248a548ec3111c2248a5a8ebf112c0f9c05b00ae102a0bdc4f502f5062e0c581f2896313d430d838307a60f7c258817a8ebb13e4258475b9d0215ca24dc447093519ce27486730d951d46278845c8e9706a40d388908e8f3904365418b8902062a3a1c5a91c191d062ad8f02894f098c2534595835213c42ca473d8dae3a0c13885431c391b062b786c08e6306a4341c6831c1d1cae13187258e4a192c138472588f2141424647218ac63c0a38fc5010a691c760d4871784c609c22cac59509451c4e0d48276864f13a4193417b8062007c0bd470b88f6140c26f470381ee097a31bc63709451c0638084f109de24b2380c94509e62972193c4ed09d624a2106ce19041905ee193832102f51bf602980aa8ddf13a424d46ed89d613a452f46b387a60f7c29a4657834e195a355c32307b60dfa344c57d08f213a4343ce4109191a0e13187968d0313a4252467b88fa15ae2b5855485df0bbc2d587ae8cb3160c32c467982ee05cc43a467584c6259232fc18507f20eea32cc5670aa910ce2e084328c7f00843db463380421e8a316c131059d189e0b282e6850713a414145af8ac20b1c2d74625864e0612311c5c307c118462be847b0ab6129a306c5810d65182631186be8bfb0f7c11e81f9006206122f9c7970aed17a67e585768a57) (ReplayFast.packedGroup 6 0x3342cc83210b3a08443fb811108160c841a0801b0716104c09c84c9112214d2139c2bd03ba164c13985770dae3a0c355840d1642185430546ab8b3e0af40ee8b2304e61f94355863110c2102c56a80390fed21862cf80cd10c208e611c8afc90c30af40ee8b2304e61f943558aa90c611f96507865513651aae35587cb82ee2742355c2650caa3f1c2ae898c84e728340bb8a58819b077413983390b3e2c8c19b859308121aac232840f019a15543df89a68f0f156451a40cd88a20ce419f847d1cc21e1c432886910ce218c28180cc8f0f0af415687628d572c84139833914062c8415e827308120ce419f81dd0ade0aa43f280c11c661d8c421817710c109ce2cf840b04e6152c2078ac084e7167c20586ad0d5611f430c846108ca09ca355c593096a2ae2139c2bd0b26154c240847d092e09cc156829c84e70af415487cb0106074c29287451185097e58c8a1902e621e20eec59f0f0e0e1c59186ad057a09cc20589f9067e125412f82a905c61274266804f11861d8c1638c131b2a07740ec8dd5038e36b212fc25f055a0322139c59f0f0e0e1c5918ad5081200e435582730fee18c2139c2bd05520b8c266864f010609cc34b894d182637a45768de706b22172139c7eb0ae61b5c7418111165224dc1394b2989d60af458c4ac1896a2b0408c4b2788c603fc2b3838d0cb22c960b287be92bb12a450b495392a625723c3c2bd0b3e0e1c3c386971647118c2b38b2114071aac209478789de287c2ac8a030f0e11441c5812b09de39dc36b85dd16460e140ba8836964713bc2544a0393d228e443a478789de16247468e770dbe15e45918787058a280a591c4ef0b12271c3c389e8943f287c541817911012bfe2a6855112e119b6234866c95fb2bfc1c0437b821a04f210fc37b043d23ce1e288f28f330f1c3cc4ab38b8a2bf205bc3c1016d172e22785ca8bc33ba42f040d981b22aca124c259049126f627c89bc9643112c1bb4ae18ace2b82555c0891555039607880e482b313e40ac4b1f89f2094a392c4e90e4922562768894937b0af44de448584d6121258ec0571ce9173e02a8321074a0d0217dc2f505f616820b1c1630b56173a3c0c7811bf12c6e11f81d4963305d40bb884a962f14440f84b15888e11620f0c1c103c12c4e23e89fc962305045574303857a17141814aed95da304a093cd2d024e307a55dc4f30a85202e046880a853b0a7414f823f15752c3e689812717fd123622d84a30a0a16a42464ae389e206a43548e83091b2b8c2464b0d95a622c2585cde51b3e075c6e04b09888a1e1a583c3c1000524b6132892c960b2894577850c960714641f04b018ab63df2579c3dd15e52bfe09c813d02ce0dda188c3cb0621026604c81ff0d7118ee31d838c8a7b0b0c1658a06884b0f24212448b88b214f42454afd857a13e45644ad595aa0e0257dc05101552a2e5458a8d02ea222a545cafb151605d44444afb889e2bec52dca5b02ea21a257dc44b0f6e13ac21e86b491bf159c46f49af929a26ba57cc169083d2bde0d386e886770cec0dc4af5822a19221dbc3bb076e2bce1908184807300bc01c4add8982193a181c2590605213e04481ff1d5109162ac840b065619ca0a3c26509d206a456e81e5028e0912106c4f301421124106482b89fa127a14dc5530a960a6a3d6c3a50f5919a60848e92858f20ac42782c7059620b20bec0e902f90c46188866895773a3c0e844c9863e017a262c26d021d0d2626284c90aa9002600483489443007c71940b786ae02da4b8c68b03f100ee071803a8d8b13040e844ad895a143a0e5c1cb1d460482256c4ad0d8918a63148a748377170406a850d041606ea2fac57d0be924c627884ef12611a7e55d869e92bb269451082c313e9254e4a98971059626e24a9c2c7058a2582427c82b12ba213a415c95310552bc670789a48c3f032c30f4aef8b822b3a2fac57f0b02278a1f9c5f507e5284e332800900220d22217c167085e3ac24a9ca131039230e461895292bf0b14163895e918705d40b988c292a720040bb87fc823711b408d80d48f7f043409c474981ea012a39bc2c712a51bce39b86f30e911e7627d87be8127079404b8091012a024c0508c7f18c20dac098879c8f93045429547bf889e0ce41dc478b8afe16043c547bd8f921efc21f87bc8f93110422287c88237161406380c3012e024c08d439f81420e7a576c1271a49162e2c58cac84eb2bb413a8bb103fa2ed213ac1ff04062fda0a3c14704e919fe33f860095db2ecc5fa8209180d16f60d385bd1ced2bae018802f04dd2ab62be84eb08921172395c4e90e55087e017821f155a0dda574c58915a52776221844713b92b9e2238443142112d627e833f09692b9611680ef01551c8e231822884cf099c08982728a87111c22e448f8e46150c247477f89de1cf231bc6370efe24f2571c54304e10a5e278829681cb0eac10d400781ca001a3a3c4e90e8d2b8623481ba95bf06a444043e387c6104a56ec26503ca0aea56dc1a70d451c062b1870095b304443234ad7843e2b5606f8376852f06a439e41cf8aaa132c747823f052e073a568c4cd10ea200443d8ad115a7069c39e4ad1899a21d42748878959f159c235838c959b0184031806717b907be0c481ee8f47156427887a295970b5c0404ac98b0a112c2d043eb88a60faa563c59b0b3e)) (q (ReplayFast.packedGroup 6 0x2b223bc0211cc5035601080d48067008401944718a02119616088de88c30e2c337442189de13a451643e189fe394a1efc1f9047a08ec1f343db89e213a448f43cd89da290a1e3c33f0dfe102a1dbc5670c310e2e2c0857d13910c3e187832e86ef066c341406b89ee04ea010c63f0e220084035877300db157453c406b80420ddc036863108a201ac16082d71d1a1eea035c711004215bc03582a304c20e2c51a855b083e1ed21c5c71100421e1c3dd437b8896102a1bbc0210ea90d2635386b11f0e169c2d48146868f156c2ae88ac85d708ec57f42e985be2bba170cb05144a237a15bc2b70b150b1e0988346858b136c6ec42b78292050462e41fd83fa31ba154c2e10c460baa006c04d1c6602fc342818920410026509800d001109ce1e2850e843f014c0db42199c1e384c2d742118b8214d41f080f512ed07760d48b00832b1e6433b8a9a82cf24444a384ed151d05960cd8f8a8007000c0b2816703b9037e00980de82cf05dc0b2c003057a286c00182bd0431052e09e8eb1005e03441aa8412828b167c2ce83b6822f177434d82b70a8a174a089c1671d61043e2b3831f0cda0d52001c10f0006191a087c2bd021e06544db410f857a05dc0ba882c81931cdc4e64013827a00bc2b7837b1d6203440b3863102ca03241aa4003828a044400182bd0b3e164c009810f081627e419f81170c66044c08a881c822f0454387411381961b8c360852d01be3ac4068816706aa18c2087c013057a1de415e80130b3e0444205832b00062b9c3a38115109503362f4865c802705dc0a58265028a044400185990f66045441187150e3221ac38d856f088604c408b8113019a21f456888770ab63a1c2f986d70dba177434d850914ea0b041c68acf0e66114475885010852043c2a083ff10ea2bdc00984ae821f167c205833f13f2032c32c810f0a59052e0a581ed822a20d20a5c2bd02ee052a0a2c2bd028a052c08a81771069052e08a882c828b167c15e855d029616640018269028a28d4425414582222b9c13c85810aba3c0c2b886d70bba09a40a2814105820b2c15d84d508160aa434b8567071a2b3c5798eb11ad9052e16181458d76177458840ff8122089206fc553021d00ee06280cb0ade3bcc30f4035896e38a2001c2bd000600ec0f680ff03da0af400180df0ade00ec2ab8145006a26da0a2c93712be0654369814b1f8219140a28a9e824f1604337403b807609cc108857b02ee26fc22382650c92045442640df81be07b208dc1150c8d037e06f82bd0236087c2cf82bd0006049c1c58451058a0b1c22381dc858f15ec2d8853b02ee2bd443d421f943608660ba884c8237046c2ac80030af6021a08dc11b0ab20af4163411b8236111c2cf80df0716114410c819582e620d208dc0030949037e001812b0236114406f819503da12942ac82bd0076167c2238449043e0b1e4db8265146a211a10fc559058e274420583e90656087c33989ec858f1ea432d838483db0af401d8696832b0af401d827302560af40018127032a286c2238265058d0656162857b14ea19742dc8e650946052c7e0411b8236167c1bb84130b2606540f642e3888e2742163c57b0dce3e1c3248115109a0e1441e4273951a05dc5134245888e27ba11ccad3117d07b619183db15ba183c59281ec8237167c0958619099a0af401d82570006046c50f821f088e244a10fc9e9142e0334542411b8076095c08d8211043e27c450e89a1152a399c707421f926e167c2ac8fc70222087c12289ec843f033401ac03512dd084650d81dd82e621ea08dc03b088e1b9c22c8f871f9615dc08d8967135e29d208dc11b0bf22a5451340ff888e129201dc59f0b32118c07f8567071a00ec13941cd8aa60a720dec265034e1c920c9c15b0c1d026e06e809a82e30f6402785cd0775049e4f7811b82ee26fa066ce7f070903262c98349054500ee2cf859908c61c8c593837707be00ea01ac5610596167c746857108a21b5c1c585dd14d9005e2d68a188007005c0b8859f0b32000c01a8463164e00ee23b8630806b0af400181950192164c2cf8017043e00d42b786ad037a00ec19d80330196187c14f810f039a189a01dc1bd032a167c00180cd15aa181c08d80830222128420a840d00760e2c53e862f02ca07b40c984c7024e16ac1e683d10959046e00b82bd0006065406485990b3e087c0b886ad0b3a18c4232852503ba089405283a3014e046c29a82430c3d07763018fe703d906f606684ce832b0af4156403b807613a434a403b9102220c32a883680070af415382bd0b32118417180cd000600ec0c9caed010608e201dc95309d200ec3d281150325000e00b81dd019a000a0c9cfc704fe19d201dc94d1525000e2ce859f057a1664230800305c60b1c10886071b2a34940418c130b2607ec070803b0bc6179478285ef0bfe06f407d8c87014e046201dc03b1fee37546d681c70842064c0ca856a842306e41d2821080070b8c56b8377037210341748763058e08446f58d251bd2304c1d583c701c2000c6f642e987b23a5c174446188c62a942b3838d04e7059431d423999be048c692421185c60b1c66f8149190d00d62b7826b1d1e0a7a00bc0cd0b3e09cc088840b0472033423880cd0b3e09cc088840b06420d0400b80350b9e08441128a030d5a118423285248423167c13981110816) (ReplayFast.packedGroup 6 0x251a309c65f00a2184c05483b30182189237ec9310df9037e06f8964876f112c1db46fd94c213cc4a446f7888e21ea361cae5044d0e4e36183930eb11b9e0ba817314351b6643d817710991b462218447149d1ab627a849e8c7f025c04885610f61076e0ed820688771274267435b90a6217c2298854858b054c16641d983b21e3215bc4f50902127a0ecc2b703b218fa128cbff1b620d6c6da41bb85b206ea0edc25103b610ea128cdc5058a377203ac0e303b609448138074843b1e04356821d18351b2e27d813a8d83154c19446bb83ca109a356c77706ae305234ec9a9053d16b628685ac8d2f112422189248cf3112422189ce870b0e140a08fc08c23110c4c7448b8ae61b5c7e586a90915106e088841a8bbf0f645ff454d8a9a08f417583e68b9f13ac48344a78b3e102a238c6cd0f7911ae2218a6888cb2ab436b443b9832307c26d8c08883b0f64082822e88370cac1bd44038afa1a72161c32b0e8d040627684eb1021005600a8101105205cc4b94101802a01b442588070aba15c436a86510dae3a0c41d82c3020108660d38716802b005420185770dae3a0c5568821043220942278339099a1f54413861104ca206a10cc2190ff1100e0b98015022a191c4ab421988f213a40d3877c8203157438b875b03ae1fb200ac015099a0404461855d0ae21b7428485cf08f608640e087010d2e11c42ef41018aba15c436b8e830afa39b408883e90db604042758842862713ac44942f1848e148c23282f084b713e405f825b15fe089a0cfc4ad044d005633c8015033d0a0e22386b4802b15742b886d70d52147c3658ebb09d21b5432885dd1d0615f4781871d0029067e2ae85710dae3a0c3548283033e147a141c6db1091067e0d38e6d022a1ff2080c087108d0056023829908f215f42ae82631cda067c2538aa30626040400a843b1ffa100c20d841d05062a54393446988d611a2355c4ed09d623da34ec4ed0a851a564eb890c8cf319e44ae41dd89ee0772340c0e1160d18be08d8a46884f15f421344a980c23c6206ec0dd109d056615e81588133091c04c417d82ae05f20c7c581031d005e12f84e90cf212a400b43dd822a20921bfc58b06fe034431783dc8cef002c72d8af3082519d612b86b48cdb111c47d46678892298210cc50304311976088837a845311ac114465b8306136c40545af857a13e42d782488c7f2afc55e463b8b0215f445d4633888e11244c146278892111c46a416387a2058a30fc61f11fa13a447f461f89da13c44d1461989da2a4230ac4ed11b10aee09882ba8a0f04c4283460f8c1e2454275891e8c1f13b42798a2c8c1713fc09d45df8bbe1fb2301c0f1045517e62c0857d121908ce34e823285bb0b7428b88c686c30d84781423383a208cc11345e18ab6253a2ecc56d0015174e0b4846c86c31d0c1b045cf82e605dc43b45af8dfa08aa2d6c0cb0dc516ae1fd83f901a90f362c083cc87bb2a641ee858b88962b522b6c2870bc1087e113821f045508562ac843f08a6085229ec5810ea111862bd857d15210f362be89f2822f032c2aa40c982360e2c0648a4d148a25fc4e583cd147e111c08b8a371566108449084f10dcd045e1658a1508a604c408b86f6879b03245028177147d032606483cd08c214f22a2c2bd00d5118673b86d70daa17742a282cb155e108409884610b5915164e3856d156615122b6c58b0d02272229ec3cd0aba046c1c58a471482111c2d78f028193046c06485ab0a7a39dc2b686d70daa17742108aaf026228040bb8a308a7b046c29e8a068b5f13a452545ab92d605cc40f459989de2a822b6c9b102ee271229ec177148111861658e770dae17743518731049e066c48b81e304910f3608d898112fa0f344ac4421859638447c385d908a22abc0958a98879b2b6c45240c9819225ac064853d1361032606482c30e6e2602134c68b03ed046e08d85ae83bb0974734411b879a07741ed811b079a07742c185c1057a01ac21041dd823614b413483cd023615b42cc81dd088e11841c5897911ea112c24841dd946207744bd4599871625642cc866e8adb0e2c5598a9712f210f433741dd8b560772134c11b04d214b616b852c84d3173c1e6838b0ba604c422185f90dce3e1c55782c1083e1c841c5856d1239077613489190352077436c85fa8bf30e2c36888f483bb24640ee8a3c8ba7046c2e78a97087a04c41c586e71f0e29d416089288b9f2c341e6c5cf0ba60f3448d45d38b06170408d85cf09ce0af409d8a2b09d6290a2e7ca3b088e1f2442b411b823616be52285c10b0616bc27384f109de24842d88a2e8b5f272c1c58a3f088e128c2d48793119d16b60988a328237046c2e0858310ae16b440784f90b5e13bc42885b1800604ea2d7cad30ffd16b614b885682370e2c08d8a45147e272c223811504ca19242748a48823705cc08d89b08b5704ac55245a7888e25ea2ccc4471389162e22189c28ad711242238a28876f118c1db446988d203522b0c561071315ac1c78389191115ae6f88399191915866478dfd072237ca2abc56708d22c0a2a2c9590e622412296c41f099d0b8657082e0815f03bc057402180422c7201dc02100750b8601082e08a4b00844ea450f8042187a0ddc02103751436010852c89ab008451244c780421432065c021019512be0108666895b008429240ad8042)))) (q (q (q (ReplayFast.packedGroup 6 0x49e08e804502f605bc313812682f705ec5694127852e223c093888c8323098c13288a282f705ec2998724823b0334022811d162e1c043b28327079a3c0c251853b0ab616a43eb8942823b01143b2811d02de22e409388aa823b01143b2811d0aba261447e8ab712c213cc0c7411d808a0c9c3b28f030632160448540e38ce61b5c36a832b14ad03360718761019a064412481e31566067c277823915a604720cfc8dd13b6294c0d38506819b038c0c880450492078c4fa8ab314e604c406682ce81c739dc36b85dd0322011412481e303562acc0d284ef033e2b6c07185bc83572acc73b86d70bba3a0c0d58fc1059e04547ef41ab906e05d44f441a5894a2b4c313419f916618b44694191808a06440cf86fd052e2b4c450419f832201143d18599112606761938ad2832301140c8894911de068437e86670fe90646022819d1cee1b5c741857b032205bc4c98694833b39e449e41918eca11720bdc2190e4905be390871c82b32bac1bc407b843a18fa022c4cd0025009602881f8802701140128013076e01ec2bb873b0dad01ee2bb846504bd0116009807b0202009402285690aee170437085bb09ce1c5400182f10d0e089a080ca0902ea210a03dc4eb04bd00960228025002615bc1568100804b011427a8013093e0cfc19b807b0dc609ac0658471055a0564012407b8b1a01ec4ba416b8a9e127a0afc687033d05660018b1f009201fc0af882b02b21b8a0afc56f0201056612d821a8203153c0e640df8a0611ec35d40c3867e0cdc2d640af80160bdc03f4013899a030c12c80c3008a0564061825d010a13d40af8025087a01fc17d8012804b040433a4013818601142e2815f04ba021412a80af004a0c1419f83370b2610240b5801301be16b401486f303a207620b5c6cd0a1d04063ee85590201057e2e284f505ee0bf456484b10f6e002c2d0843d02be1564393415f9e06040630b8100804b0c142ce849f004a0a6a0acc52303e104060af81008187133406140e586fe0dea061c04501860af407285c305ae0c1a072c4fd057a08bc0ac801d056e02ac07289ba818701140b58acb018505ae02284f50b8a05ac061858305ba0b5c2b4816f0b3e06742fa8045052a0a8c2a986ad078e0cdc06587bd0e2105be2b482d705ba160c2e2829502f6294435640c3808a17140b58191033a05bc12b80450186129c08885770dae3a0c0af86b51f8227720b7c16f0ab21782061c59308120cdc19f80df0b5a030c0638e2908da18c20cec59f0b260dfc57e84a7092a25920c8c5c5060e01142e2816b0582171427a817b0d5a153c23f85a115163a342ed84510a0218c408380ba82f7013c20283170c7105be12b869702023c0a0b5c4f50d6605ea080c5cf147204020afc5cf09da13cc4c988d880f73a5c03d411d858e2392071c115106101d6079822e808b011400a8071137a092412c83d903220aac3a24045899a0d1c2b986d7062600540388075099a0d1c2b986d71d06099c36d87171cda011413186d50ca207ec244816f12520b043f6828b02fe06ac08e861c80eb22a446a855d0ae61b5c55688e880e305ac03888f70aee1b5c55688fe80e315742b886d702d6005403884f50b8a12cc29384450bf219ba038c16b01c601d43f7860f099a15742b886d71d061c5c0ce81a50b12098c36a86510dbe15e436e862b048e071c3ab892b0382078436d82670fda0a34038834502be11cc33241c7899a071c2ae85710dae3a0c73680af07da13ac4a581c1029214220b5c0e30d8615dc0b586d709e63a0c18540e3899a0d1c2b886d701c6224c556889c81c713341a385710dae038c189c8a7155a22ba071c4cd068e15c436b83131d0639b408885c70c4e1ad4398857f0b0215f4071832b0a7e22cc1f6839e8a7f160445b431386261c62284c53118f50c662b986d71d061ebc3eb86330a7e3c0a03ac01509ea171418c80750aee1b5c25985090a4f111c35b82831cba15fc56489248a130c6403a84b3088a0c6403a85f90d6912ce2668927096611243694075863205ac03a44b38ab615744ce416b8aee3a140b5434583821b5432886dd0a1212cc1a28526863301d42bb86d71d06161c2668615125623dc2ad87370631185603a85770dae3a0c2c384eb11fe15dc03a86d71d06161c275806d102d161e27987af0617264c4ad416b83421ebc31987f480eb005426683470b8a189c2b986d71d061aac781853f1f8e01d413840e386f6238203ac0450b02189c00a82ed05560c2c5b28aa701c605ac5a98191167e1f2403a43138b0e0c4c44e45878b0e2aec30a4719936a225a355c71900da1aac457430b809e020c253830a86ff00e41bf473b90261b4422e4737822a2042398c38b0ad61ad2361c1a10d0507e63618afb017e07e203dc1050ed201ea393c7dd0d69040608088168e4b13bc27888f68e4313bc27888928d2b274c279890a8b9f1a544eb85ce8e3b226427988d685c71124171471b927e13a449e46f38de61cea38cc101100d1c560bb87ee81f3148c07c471187261ad2387c87106d6219a050c8db0142227a380c80302ea239a263c583118103e629080f9098d1bb60e088228d171bb454e46878b061a2c1ef451b8b860b6428d41a383461a1a37fc11107d104a605781290a6911ae223846a8da71b4c48440938fe21e7c3b387c701261f42312c9510e8e) (ReplayFast.packedGroup 6 0xbac6d2820701ba19f4086874481a303b403c40cf815a36dc01b8db5078a035c1ae8bff01e603b46d48c750732026c23783f4815b1034032c0371b6a09446d880ed06ae31d40328dae81471024661409b889a17446c1403f899236c201bc0370a4236e201bc0f517fe03c463a803701ae026c01f829301462c3c03b403f807e10346db403f81e231d402f815701e231d404480f517fe0f4406b80f71b52026c6d7806108be3e64067829301a202b405c8b4100ae344c208803f031a03ec01983231b6607a40fd8e9881a303d458740cf97fe2c3c06c40a38bc603d45ff806101e231d404480d7019e028c2df40cf81ae03dc07a80f118ea026c6d780cf018202e45a083cf079636c46d983230292193c7288cc3096e042c01040cf8bd6190c2f285ef1f3236a45ff80610e8a360c0a4844d0412330c1c88143049636cc6a9816d0212117c1da83d11b6d02b60448bff00c216fc31e80371b521d146c183070951028e0a98d12813703c403ccc7500cb102402fc1491985010e5ff8db504a20d747148dae80830b7406a400d801615b4788807e800b16442c2838709fa07ec0068fe7000a06b4107849d042e08f409a83bb06c6396c1b4836d1eaa0c2455a8301055e0d9c1e7804302a2026a002c00d1fce0ea413d85930b0a15442a78549070e13f40fd837f066a107455a82d105a6019402f822f055e0a1c02083a10bfa00141a6836702ba036a02fcfe705a6019404a8585070e1eb405283ab0426002c1a5834d06020efc075871f06ce017c056831d06ca0c54212815d063500362a7833d0b26161427e81fb001a08b433082410f5a0eac082800b05aa0d2c168812d058a0b042918181025e134c16684db00c6202a006c5930b2213f424e822b001a0f64162400d89fa01e405281fb019e053c2c28591093a0ecc72d836301a200347aa83d9156a0b54142834d025a0db416982b10782028a006c133001a0d9a0a7c591093a0ecc0a787290a69053e2c282430bcd0346394871e819f1ca4762836900162ad416a8301069614840a880e706ce0b9426d83cb03060b4a03cc4fd0b2212741d4827b0b0a0e1c068814f00f200bc32f84d9030a1ca40b483b306d2148418482d506020b341b2834b06ce0c4407380631e720c6a03cc4fd0b2212741dc81ad03f60c641e38729079a053c067854f1d8a0da4194800b06960b5418083430d8a05a4290818701ce072403c865b05a50f3624e859107660d8c19183a904f612747f280d1017a16142c185d31e6e0db41848285159a0d341e0867f016d0f1e24e85930b2213f4115c22b0a620eea1cfc4f308b10e16543817511090dfe24f858f0aa90df6218837c86f31e5c47681a1128d0d6630c8948868f066c351434589da138218cc1af035a00ca189c8090dd21fea086c555031a0434292430b8866118c43741d7899a193a0e2c1d703890c1e073820902e6092a182c51309950bee53b89970382238a17bc81903ca20f2178c4f907b201d4042413f817e04fa171cc8b176e0d6464440398072032c14f401387d2004a16fcadf1031060e032818310150a5614a849e8517153c23f856f01960a7201dc28b00760742165c4fd090206b424f428b8ade0a2a08bc5690b06125408b40df89da037a163c5850ebe1f4a14dc57b0afe29ca14ac05d0a19045e19f8337022d0a3622388ea851709b414f42838072172a133c94102ea206212fc5810afa20ea12ac4490da108e616f85aa81ff025407f41f9855608720f0c4670a321baa0ecc0310a5103360d980cc834713c40d140e381c600520cfc0030c15038e0ec819f03c215f4274844f01c613fc72982390aba07e211cc19f01c613fc2278e5303b2078423c84e90afa19cc19585730dae3a0c0cf844f0faa19ac13181f985062682071c1e109d215f414b80e30aba19b435a40e383c20a5c274857d01c6021c48440e388f213a4071857283c307640cf81e109fe113c72989ad04c61e9451a888883c30a5c47f87cf0d0507660ec81dd85560ec20ecc1dd091207643d181a5094a13a430f871b12720b2c2da41dd9cee1b5c36a857b03b21e8c0ee845d084219b20eec4890842187a0ecce770dae15ec3d1890d121213a42a141c7888e18420d2c443088e24ca0cfc19f02be066c39e84e90d0626220cfc15f03361dfa0afc1c7008a067c52e857d03b229840d28a550f820a0c2b484e7064e000c0af41d9819a01140cf81c71416011473b89d3039b1b5c74185dd0709071e0cf8045038e1d942958115039a15f443f41cd838e01140cf87650d69071e0e3819f008a13ac0bb8a8082bf2b842e082e902bd071e02280cd033e212408a8647137100960128252833f071c0ec8ad3033e160431386b4833f0b8c0e6819f083614aa0ecc1c7034a011427384e903b20c9c3e28a670b8215a400182e915c2057a0ecc1c7019a39dc36b85dd1d0615640ec838504ca28d442141d98f9626ca0e6c6790d6a15fc4e741c7889213bc0e3819f065614ac088837b15a61ad42bf88b4838f160435a41ab8f6e1ad20d2c0cd0029067e24585390a6e1b1a0cec32d1259066643a86db1335065e0cb854c82f717140ee416f8b2e1a92093c2590b5d047616b8928819b033408e8249024e145c11e8aff03321962093c9bd0d921d7407882e0823b0334022811d024e2c5c193819d0c4e18ec14b87411135)) (q (ReplayFast.packedGroup 6 0x203c05b80ed857a001436540eb9cee073441740dd8d52069c24740d981b2111c40040d98ff620242c086b501b2037440140e989e21232070c1a909e2063a06ec4e9100d036640485770dae3a0c06c88090ff60c4c13f80db833604441f4804481b3156c402847d00ee05943fd40d18882034206bc11302950346275839a819f0e2c46780cf118a2334275815f0892066c1b040cf919e033c468811b099a232c2ad85730dae1b5422783391d060342067c8cf0ab239dc36b86d51d06033c05b844f0672034645887d50191033e46785590716232446684e9010d00162c6800481933e2c22b819b08ea01da062c0b7103e13344bf87eb1472256205bc9c70c5e291432a811510ad02d6173899e8147028c266899f11d60e142b18263038224a416082890ca6177405a849d0492078c127809a816b096426680a3133e0e1447581c1125202d42c189c10be102d62668385133e158c47581c104c60b0414486531d763a0c2e282bd1cda1c5c32e819b14d61b2c124882b14b2078c23a809f1511028e2e282bd0556133405180ad00fe1dc405a899d00da21da05ac0b50dda200205ac55b016a29e445440b5838225ec03984070df502b62e882f081470c0c58d8000813f13ac372409d86d613ac09886291f82055432586450c9a151c34c8f870abe10b421582cf029a15041ff840103ce027c04e84df07a23b7202ac055163d026e04d89ef116e02b40cd81a1008a01dc484854f106a000c03585c5014502b64f780ad13d6156c2b886d71d0607b413b40ad899a026e41a809b014705cc4db409b93de27a407188b7034e026c484811d13e2156437a89ec81371e8c57189f10dae2c5c2b8855b13d5022619684ef034e0d3c10c4081855a1a7203bc9fd00890126443804900ee0bdc63f407985560a3c7fa40778e1e221a004c38500120002033c49d0d820c6202fc05f1d32041a032c9cb14922484467847b068901863e687c30f2a11040c7405f820e38ac192849e80b311fc24f404b818a031c28e40499562219a021c339099d00fe55b888d035222aa01ec2dd0b8213dc29a82390e6500de0e08000806b0ddc022401183aa159438340098ac2236c0e0898a800f0f942db8986800300446618035000e36cc00083c902ae023c01e8d131c9a018c80580e10bbd00066db840d00120004021803704a100060048db7081a004466180010526052401bc3d918e900066db83d700020ff40088cc3075600d60a48c74801336dc2068db1000e36cc0088cc3153600fc68940078096001c1d18db5001236dc23783c301d20e1c02c81368013018400383a31b6a00dc6d78357078203a401a80091a2500fe7278422800f00fc6da80371b5e00d40248bff000e178c02cc0371b5e3b8478280b71b6210346db803d8022330c01a803c806f01640008043006d01661d2804b98ea010e008805e807b0dbc6894037843631d2008c0371b6a010c01b8db5081236bc02c8035000221540258bff007a001c2f185e51e0a12ac187832f066236c400884890236103442f8db708aa3e44689405980020d740258bfe808710246d78111006a0e541cc839718ea0f645ff835d0a56217201bc035000200dc204804304460ff44bb8db716421d241498ae106b5010e01b803f80020f4c1fe4037889e0e1c2048daf0e922ffc01a8b4101c200dc14983d5040214842988db9081a01640018db707a200fc6a982811a2500fe5928081057d00de070803d006a01dc2f185e51e0a12ac19780110bfe344a01ac001006a2ffc68981230096330a01ac06f161d0006000806518e900060a48cc3000202f40a18042800300d454c8001017a1efa01ac0371b6a00d46d78067007e2ffc00385e31dc202dc0304067961e00fe01f8061881a36c201fc0351b5e03b40338c74806b00dc6da8035078a0f0401f8db8806b103468980611b6200d406b800982a60022030c04f17fe049405140438cd2354a000c001008636c40328c7500c201e46d78067806e36d41cc80f31b5200d40338db911e61a442f7809a80cf019c01b8db507820e640448dad015a047a044c089006a00dc6da80d702aa02d2056c0371b6a0e6401a84150286354c21881951b6501e60328c75006e36d40008079070e0e3c6d9832106fa354c2048141198501e603080f31b52019463a80371b6a010c6d883c1006a035c03c8d8307e6113203cc001006a2d04207829f0aaa12640644061808636c45ff803700c236d2032c0371b6a010c6d880ed17fe01863408d1280871034000c043000101662088192808700dc6da846f1b6d00060008db11b6e00dc6da83c3006a035c1fb8067006e36d41e180350d261a3c7ab81bf02f9000601b8db51b6e0f0c0218c7501da01645ff80371b6a00d406b8b0f00c21a4c3478f9902fa000403b4059806a00dc6da80d707ed010e01b8db51b6e0f0c01a80d70112344c03181610b7e07d4347841507e20e1c1c78e2f1b6500d603280371b6a030401a84c909761034021864f1a2636dc07980ed071201640318da918ea026c0be85ec806b01940608b411b7202b40678daf1c520c7c01a84a11c8e12fc68980d101b236a4077807881b3018c6db8db901ae02f405f80b9048e036463a805501960aa40408dad046e0bbc0b140d9806e36d46dc82471b6e058403183c501ae03045a080890e0a058c25e8dad0a16) (ReplayFast.packedGroup 6 0x153c2b780c11e6e01fc18282910ced00962c885850b06002c13c834306a20d4c72d84d9004a102c2e985b304f6174479282cd06da01fc1b282a505220f2408182870602039c7984025801616440f98005068213642c28e5b0686160c13c85d308121744166836d056601fc1b280fd011e0a440b083c90bb20a1c1d583011e0e3cc2005c00704f2000c005858f0b22102c0128031045e04144ba403184f200941ec8974804b163c0fd82ed04b2089c1178fe707b20b4c1688301038a3e740738eca801713e4001800b044e096402480030a5e182a005c00b002e1b8c25c84850ade03ea005c005099d001e27c80030066001c00580250ade005c37180051d1e12e424340258ade005c15180070dc6297c001840705f21682005c017000e1b8c00180310906101c2d0800b14be15bc00b80030049002e0018007002e1b8c24180310465001e001804d081209e41688309059a011c0318007061a2d9c13d82a50242040c302843902fe06041698fe705a9001e03f85850b06163402a805b1c7a002c14885d3000e0a1c105405b859a01fc2c2856f08260f8c1b28e5b02c2002c2e48291050e0c0202ac2cd00fe16142b78279094201542098e5b00160a442d982d3054a05fc0e540558b0a153c2b7840d1c7a002c148811f099500ce00e805104a5009611982f90545001600b80050cf61b8c019800309fa0094240856f055a08cc07d82488067005c00286e30932009423f867b055a00cc1bd80550d920c6202ac56f01ae1312019c025055a001400184070b8a1dc2012c017000a19ec2b7829c800b153c25a8969099a153c25a8017000a002c148858304f239841a58025059a0a1c04785b306020a9416280e702063cc42e483bd130d001600285850ade0e0c191886f0825009603f800b05220d2c03e8301059a023c2c28279056603f416280e71e6217241e4896306c9005e00b80330aa613f424f819b04c200941d8828f125100962f98026802f005c019826d04d6015200bc03304da09ac00180e504aa17d409e8025036e07cc2cb805b00f2096400b86b480f309ac0db80530c0e01e434f405b80ea0a3c49482ac804b00cc135800300b6102c27c802480b7057c13580030b36094c02d821301de01d409382ac80eb0ec4013405b8b2e166c13585510ade000c10f8971047a278202ac075023206e2019c05504d609b402d80910066154406181d90666000c12d80aa80b7000c02a826b0cc62c7a02ac26b0006016c02a4075800613fc053833b00ae094a032c4ad045d01361ec80751c6501260af8026808303ac0ba8a3e804f1b9c36c4021804e045c0104039892a2594061402180720194010830b0102231c013807b05d2125c0658053009a03e2010c2dd099a019c024803909ea17042b480210a6a001c20940218b060b5c013807b00820ba45708569095a03bc74c823102720084156869e810311fc194407b899a13d424f807b05ae15a415b8553010101ee2b484f5093e154c16e84cd0546019e0e88685056d01260248521118d01260138065007201ec2b4804905ae0ab414f4049808203c407b80f509ea17042b4858304c2154c136849f0a42066c1f38723051e186c360806700421d8c2f9804880f713d416e85c1031615a416583de8073009c02084cd09ea2b842e085690b06043c1aa8031003e11fc0ad849f0362000c01c8197022500e62e08027099a2b841aa8031003e13d4087847f093e06c400185830ee215a40ad82e9095a066c16e81d10a6a08f456383d9081a0e34160828f00721d8c07580350bae05042fd4065804e0b7417485ab099a2b8435083b705060612030c4ed084d00a60328384804f1e741ba80b915c20ff401384cd005201843d587e102f21cba014c2dd005213340e8809703e21b2429186cf008a1f843e887f10f8e1ee43a6836b07da2c2a013c39300061be405c80191c66024427a802904a62b841fe802b004e17042b48583092e133424e85230e7e0f9c03d828f0aa90186238878b008a066c781855b00c1046e25186490b52099413b88bd0342243a089c5310c05032e2c18965019600cc0c482a0821b078c15d40a9815202ac001824081e73f0404d40d58506184a056cf8b0135029647e80e3120100d601a883f107a20ec085809a806b20f401a883701e60292020cae105d20102052c73d09d220ea01ac83d0bd220f405280351036098c2ae8a6307d100d6052881b006a20f2052c83d015a20cc04d80a510620114222819b01aa203427987f481ab13f400185c11591029638480d5014a203206ac83b04be026c2768b14815b1c242bf809b087e0434052880d08b213b441d40a585d22b8416e80d5000612b4052803d015a03e2086c83d0e12133441c855b0ae61b5c741809b087e15fc2c18831008a066c1cf880d023a06bc156828b04e20984371410b821a13ac085815f068e20c2085c10d09d23f4c20185dd1d06044c08588371f1605dc0cd884904922acc0f1862d10d9042e08684e91fa63a0c20181130236042c0bb882c82370af400285c50d95044e40a880d1f16036c32a410d8afa126a085c76f07d10426589801281f710d415140eb81d6216a079c1a701b103ae42e838b01d6217c2c1811b0b82133442c88550ab6021c27684eb101e067c42840eb9cee156436b80eb1082171442a8aad10a20e2c043840309d2))) (q (q (ReplayFast.packedGroup 6 0x5041f7842909a20ffc1b9405b81c6000403686d71d06016c7e0824d12c1016e00080e300da016c36b406d9cee2bc202dc0e300023a0c021805b0daa39da02dc05b07ba1084021405b80f600d202ac0e3000209344d2865512c1010e4d2806d1105001e003805a80272b641f4400780aa0004003807f008606ac00281a500261e8c235404380aa0004003807f0aee1b5c2c480050026010c4f189390a7a29ba021c5890af61bbc3c1401380aa000400385590086066c009815e80ab005c0408385127601fc4f2805514e20084003879101be29ea02ac081070a24ec27881a91f1601543254081927627943c884cd01c229c203fc07f0102038c4c88a690002001c3418e77010e066c36b82490bba078c0414087926a0004003855905361a0c73b80870dae08142ee8083856a277a040c07f132e29c4471872b14f501fe03f899704c6005c49d8791001e001c4f2868d14f501fe00080070ab215ec00b808b038e23e40f58994802b09e400a40418082020c05b807f0116020400285a68103020c05b807f008215dc36b8e830ad60234040408b8d06036c126407f8082005c04180b7071601fc2bb80210dae1b54741845d0c1e022c2ac808f09da0ce422787d501922412047c0b7123e023606781a104420fa203fc041016e0e2c00a82ed00fe157478185730c1e1b5c74187171cda066c08881088117292c2768922810701041c580e30aee3f2c0418459000a0f6a041c04115d2033a040c447123101fe062800112d501de010805380020052018c6b900a607f46404001802e0002009c4fb162601dc227801306720352000c001006101f631b80ac8063133c296807d083e06d4288851b0aca057c0668ee5057a13e412c875d0c0600c203ec52d099e06d428885650b86155c02f407b8db6258202fc5c307ce05ec26a40338e2e3e2c4ad40298afe1062008c1a901d1003e0008021002a009a004c0150011000626683b7001e0ce403d8495099a10ec03b80470b06024c08b8011055600040ba80b4801f13341db807b006614542b389f70042003c17080bd00be01f401085150a02133427a852100fe127c022847f00520d5404181f880ff015c03f407d8816008400782e104ba0aac0b7405f8b561a82019c03303e2003c03d84cd00ce13d42e0856715c208a4170847702f6084405d812900be01fc24f804500f901fe2c187d280fb125c15580410e8a0284171403383e2003c03d84cd00ce13d42e0801b003e01f42a583e705b62b84170847702f60aac108812904aa0d540008497159a0a54022874502220bec47888db006622f203ec1f1003a006c137865880f70b6428b81c280f313ec4ff40338066027203ac0330c010196532892f03ca2762031c763008d018657c837080b7016c0ba81731421016e422817710d50156282865711c5010e2b986d71d0609dc37f85730dae3a0c7c589e3155a273a003c8e514fe15dc36b8e83000e29cc0d38054800f001c53f85770dae3a0c36d8872800f29fc4cc84cd00b6011427d80770026010c227847f000e184a02dca7f0aee1b5c741819b00ab3e2c4f340538d7202641018d8e809b069c5474049820e03d45104047802e221c40c82f7008e219c443857d00920832023c887008e2134026888b0b8a014c44084cd0dee0e1423d850301da206417b806080a7221c2748047109a00d4132857d0dee116c251827d0b5216e40a38819057a063c5598259033621c40868240809b011c426844f07c22064443872f006a013444082df0692147a026c283099a0edc1708ae1030a0fec350404983422022023c2ed004d00ce023803300920a642f486be8093013436b8048809b17740264047808e014c0bb87da80a7014c01980550d7e3f2c73b85730fd2156c03c40558066014c02a8417099a1fa47e98047011602342ee86350f1d0156023808f011a130c0bb87e280a7014c019804705da008400a405380921b5c2ee8054809315dc01940478066014c031804700fa0192023c03300ea014c02380e3009239dc02d87f280eb018c019807500f601f601980531cee018c02387e900b72c5c02d407b834e06a401980531cee011c3a7811d0e69018e0298063006501e6266841680eb038c02980658ef615742b9803280c7133402dce87082d014e02380530dae177402a8ebb0bba0a64026405585fe1e3a029c6d70d36022c047805300b6171427a809b00aa0af408e87a107de2b243c4405b8dae177417f40538d361774029805b05fe022c04787a101460fbc559878880b7177417f80558ea6026c201879a80a71774741805305fe1d4c3b687af0e71014e2e18ebb0bba022c047808d0eea014c23a854b0d0e013427184e509d614041f38623058210bc15c8aab1ac20e9c3c240538bba0bfc74180330eda1c5c0cd8076809b0bfc3cd40498a3e190414c40478f4e05d438640338e5a05d43ef403185b6096427c81ba804b3f0401a4017800a005c0ee8014802f001415580748017000c27c8ae100c900261538008800b0014267800b002e000c01286e3006200cc0f980530b36011c12c8ee31251011e1568a5e80670094002856f0c42002a018c025002e12e43714025801600142b7854f0b2200940198305006207bc20540338016164400285d100fe00cc0f782911586102a019c025002e16142a7856f0996258c20940318b0a) (ReplayFast.packedGroup 6 0xc04a80b9018e1334036807100a6012c1fe8099014200bc01f401380720082003c02109ea00142b78021003a007c00d857d008e127c02c84810026101c730800680270084002856f003a007c24f847d0aa600a4005801b0afa011c013840b1cc2044408c85c50c72004c134802505fa0bcc01782a300ce02fc054803c8053163c0b5401f846206c408c818d0b22102a00ec021067e007c00e8047004e00140018257006600a47cb8051000e102a019c005003a000c12b801f008e07cc2e885f7000f113c003800b003607dc0168115004a00bc00d8bc300662f32014c00b067e0074023801b03ee00a42e6853100ba0444012802f007b09d40464025804a13b404d4029867e133427a800b005201ec01e805d0083044404d403f803630cc606850300f900f6001802313760212010c021089e00141938001008e001401e8175009900f6003857f087a1164732803d008d00ee249804c804300840018257001600140008491006f002c088803b01021832010c021006d00f608a87128043002c0018257004100de002840b0656002c041403582ea011a019c36b00c9004602f8a5b0af60042017c073008100b620a8382800f112c003402b8b0a001a014c44f00f1008624880008017008403b807500360fa4088800b0b121334043858b01320d8c304870a80430004043808b037a006a005c003088e00fa001c003001500661968040801f0454023400380060084267400b802e000c04c801b08f6003c000809301021bc40054015834200dc017400b80163e2c016400b8e563e2c01a40038b8214441b8841f00060064266800b05ae010400b8327000206cc0498723002a001c12a886f08f2147c35386af0d6213742ba85a900660cb41b5809f0086364c1ce81ff011e0224052400b800617042888019099a00a427c80750a6a0dc44bb80f10172000403080150d12066c0054029800600a4238807f00021a2400a4029855a06cc00c80931b1e14446cd80010006107c1b884a10b4600a403783d918de00ac6cc8015078a023c139851f09ae1ac42d281df086e054c684402b827e01a2014c09300060c9c0d98019083e144402080010aca160c0148745097213040e740298052067401640198a2217043918ae100321334000800304aa107c003857f0082091c1608061095a11dc19380931c860cb404e40198082000c00c802b012e02e406383fd06ea001c266806d003601c4000834107da19c2001c4f70b82160c2d8800280630b0c00d4003883e000c11a803d0a22170401882f501a61c0c39181448063160c2e0806a800713dc2e08583027613dc2e08511099a00040308535003611e42be80030b5601b435e80530d9a03fc0038045087e068a001c4f70b821444030853507f2107c1fd84af00361334000803d05b20b7415380031e6e00c41128025037a00ea001c4f70b82144416e841f05b20a9c11f80610a6a0fe41fd84af099a00f400181b300621d14012403d89ee107c03085110b82160c04884cd00020f64051803d0a6a16ac1d683a304020b6411f823b054e006c0ed8191112a000c01240a38122107c1b8823501de11a2050c3ed00810276711810080ab0104155840504390006000805480cb000403240638002018a023c001008d026e000811a804f0004013409980020e12049c00106f1023e000896c811b0004133408b80020a32043c0010489020e0008624810300040b3407f80021f9a03ec00112a901ee00087d880ef00043c8407580021daa038c0010f8d01b600087e080bf0004497405380021d32026c001128101160008766807f0004546403b8002243a01ac00112cd00be0008900805b000445e40298002236a012c001113d006e0008047000205d45444015800223c40268055002a288c2e185830fe2006c4fd8f8b0c9619142828f870cae0e1458b856506e2107c28889ab05822abc0958131000e112c0f0838100be05643fb401b8002059c2a2868a802b00040bb8a88802700b400d802f0075000600085770dae3a0c009809b02ea00d2000c02500e200540008052804b005403884a51cee1b5c7418559004a00fc0368029008a28e40854071800200fc2238a8500db39dc36b8e83002a01f2029c5771f9600fc230835908b1005601f80050029011601f8993128900a64f984ed1215000603b80010aee1b5c741801700f9000600b80530aee3f2c2b48045000e00a40078001064e113c03640458002112c163806d02bd0096012803f117215dc36b8e831f8204544014025808a00942bb86d71d06004c00288bb0806223a009cf8b0336004a022c5770dae3a0c03880f28027004c022403f81c6001414b84890aee1b5c741803f158a069c7e08071822a036201fc03f091203342bb86d71d063e2c1af888f01ba0cac08881b8807f15dc36b8e8300e23e2c01f81770e9501c601f829702ee240a01fc489007e15da036c2bf098d016e2c2886f015d015602381751505010e19680d0807f1b5c741807c804b00fc00b800f099a1fac02183e9022215c436b8e8301e605d40124043807e005c038403f81c6005600a8961002a005c132803f0be5005600a80e300aa0f7402080e300b6001c02a800100da1b5c741819904c6157400080e300da1b543288aa30dbe15e470886d70d363f2c0148043087e114c50a83eb042a2c2423980750166)) (q (ReplayFast.packedGroup 3 0x6e40888005001600040018017006e095c2ca4009800a002c0188000800f001400b80030002002c0088019001e00d401d4005800a001c004804f0556018a004c4cd09ea000c003800508160aac2cb8009001a015404280230ed100362e680628013001400383e9099a102c2c882ab0822075c1d780090092018a004c2ab00c60f64011816f0011001e0038057002e0b22003c007002e01ec001825700160102003c4cd013213d4001800b080e04440028339056e011c15580170036095c0b881d3004a00bc00a8bf8800b009c0108005008e001c19c8337009e02c400e801300560ea4152802d0baa003402d8316803b) (ReplayFast.packedGroup 0 0x70012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30485 : (runProg 6 (evenMask 217) (s30485,get4 s30485 0) p30485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h28 h30 h64 h75 h78 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1080,(R Z5590 u100 100),Z1080,Z1080⟩,⟨(R u57 Z2102 57),Z6810,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4892 u76 76) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1358,(R (R Z5839 u112 112) u117 117),Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R Z6982 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R u1 Z396 1),(R Z5220 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1653 u80 80),(R Z6204 u75 75),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2825,(R Z7181 u75 75),Z2825,Z2825⟩,(R Z3947 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z5453 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),(R Z6568 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7489,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4802 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z5642,Z1119,Z1119⟩,⟨Z2306,Z6848,Z2306,Z2306⟩,Z3498⟩,⟨⟨(R u14 Z267 14),(R Z5072 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1392 u75 75),Z5980,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2613,(R (R Z7043 u28 28) u75 75),Z2613,Z2613⟩,Z3760⟩,⟨⟨(R Z519 u43 43),(R (R Z5256 u100 100) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1692 65),Z6276,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7242 u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u26 Z875 26),(R Z5493 u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7554,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4826 u76 76) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R (R Z5692 u100 100) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2356 62),(R Z6891 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3547⟩,⟨⟨(R u71 Z322 71),(R Z5119 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,⟨(R u116 Z2649 116),Z7096,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3806⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5296 u112 112) u124 124),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1761 u100 100),(R Z6412 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2945 57),(R Z7284 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4160 u84 84)⟩,⟨⟨Z926,(R Z5520 u93 93),Z926,Z926⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7618,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4852 u76 76) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z5742,Z1235,Z1235⟩,⟨(R u107 Z2438 107),Z6920,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3608⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5168 u84 84) u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1600 u93 93),Z6128,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2741,(R Z7129 u28 28),Z2741,Z2741⟩,Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5425 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6484,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3031 57),Z7337,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4238 u117 117)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5561 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R Z6759 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,Z7706,Z3341,Z3341⟩,(R (R Z4668 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z5601 u112 112),Z1088,Z1088⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6819 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3427,Z7800,Z3427,Z3427⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4900 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5848 u112 112) u117 117) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R Z6993 u28 28),Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u65 Z418 65),(R (R Z5228 u93 93) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1657 u80 80),(R Z6224 u75 75),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2842,(R (R Z7205 u28 28) u75 75),Z2842,Z2842⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5460 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z6584,Z1925,Z1925⟩,⟨(R u62 Z3191 62),(R Z7502 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4809 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R (R Z5656 u100 100) u112 112),Z1125,Z1125⟩,⟨Z2318,Z6862,Z2318,Z2318⟩,Z3505⟩,⟨⟨(R Z294 u78 78),(R (R Z5095 u84 84) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5992 u28 28),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2632,(R Z7050 u75 75),Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u16 Z557 16),Z5262,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1706 u105 105),Z6356,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z7251 u28 28) u75 75),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u26 Z882 26),Z5502,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1961,Z6688,Z1961,Z1961⟩,⟨Z3230,(R Z7578 u28 28),Z3230,Z3230⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4832 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1193,Z1193⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6895,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3566⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1565,Z6068,Z1565,Z1565⟩,⟨Z2659,Z7101,Z2659,Z2659⟩,Z3824⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5302,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1787 u43 43),Z6428,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2954 121),(R Z7310 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7646 u28 28),Z3318,Z3318⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4858 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5817 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2444 107),Z6925,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3615⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1604,Z6144,Z1604,Z1604⟩,⟨(R u62 Z2777 62),Z7145,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨(R u71 Z751 71),(R Z5430 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1876,Z6500,Z1876,Z1876⟩,⟨(R u121 Z3057 121),(R Z7353 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4250⟩,⟨⟨(R Z1044 u23 23),(R (R Z5566 u93 93) u112 112),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4773 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1104,(R Z5625 u112 112),Z1104,Z1104⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6833,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R Z5859 u117 117),Z1372,Z1372⟩,⟨(R Z2585 u58 58),Z7002,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3690⟩,⟨⟨Z440,(R Z5243 u117 117),Z440,Z440⟩,⟨(R u1 Z1666 1),Z6248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2856 120),(R Z7216 u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z849 65),Z5482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6608,Z1931,Z1931⟩,⟨(R u126 Z3198 126),Z7513,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4815 u76 76) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R (R Z5680 u100 100) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,Z6873,Z2336,Z2336⟩,Z3519⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨(R Z2637 u52 52),Z7056,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3783⟩,⟨⟨(R u14 Z609 14),Z5267,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1738 u42 42),Z6376,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7260 u75 75),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4046 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5509 u93 93) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1969,Z6717,Z1969,Z1969⟩,⟨(R Z3234 u64 64),(R Z7590 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4838 u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5728 u117 117),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2401,(R Z6904 u75 75),Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u71 Z331 71),(R (R Z5137 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1577 u23 23),Z6084,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2722,Z7110,Z2722,Z2722⟩,Z3835⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5308 u117 117) u124 124),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u107 Z1805 107),Z6452,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2960 121),Z7321,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4196⟩,⟨⟨(R Z966 u84 84),(R (R Z5535 u93 93) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z7673,Z3322,Z3322⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z4881 u76 76) u124 124),Z160,Z160⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5826 u124 124),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u16 Z2469 16),Z6953,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3632⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6168,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z7152,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z5437,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1893,Z6516,Z1893,Z1893⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7364,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4319⟩,⟨⟨(R Z1070 u93 93),(R (R Z5571 u93 93) u112 112),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2052,Z6773,Z2052,Z2052⟩,⟨Z3375,(R Z7742 u28 28),Z3375,Z3375⟩,(R (R Z4716 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4782 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,(R (R Z5634 u112 112) u117 117),Z1110,Z1110⟩,⟨Z2299,(R Z6842 u28 28),Z2299,Z2299⟩,Z3471⟩,⟨⟨Z247,(R Z5067 u84 84),Z247,Z247⟩,⟨(R Z1388 u75 75),Z5960,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2596,Z7026,Z2596,Z2596⟩,Z3733⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5251 u100 100) u112 112),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1675 1),Z6264,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2868,(R Z7222 u75 75),Z2868,Z2868⟩,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u65 Z856 65),Z5487,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6632,Z1937,Z1937⟩,⟨(R u126 Z3203 126),(R Z7526 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4821 u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),(R Z5686 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2346 u105 105),Z6887,(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3531⟩,⟨⟨(R u71 Z318 71),(R (R Z5109 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1471 u30 30),Z6032,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2643 116),Z7062,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3789⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5288 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u106 Z1755 106),Z6400,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z2939 57),(R Z7272 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R Z915 u90 90),(R Z5515 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,⟨Z3258,(R Z7596 u28 28),Z3258,Z3258⟩,(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4844 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1223 120),(R (R Z5736 u112 112) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2417,(R Z6912 u75 75),Z2417,Z2417⟩,Z3589⟩,⟨⟨(R u7 Z335 7),(R (R Z5144 u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1588,Z6108,Z1588,Z1588⟩,⟨Z2732,Z7121,Z2732,Z2732⟩,Z3860⟩,⟨⟨(R u7 Z716 7),(R (R Z5419 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6464,Z1822,Z1822⟩,⟨(R u57 Z3019 57),Z7332,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4212⟩,⟨⟨Z973,(R (R Z5540 u93 93) u124 124),Z973,Z973⟩,⟨(R u71 Z2013 71),(R (R Z6754 u28 28) u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,(R Z7691 u28 28),Z3328,Z3328⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4885 u76 76) u112 112) u117 117),Z164,Z164⟩,⟨Z1341,Z5831,Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z6965,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R Z386 u80 80),Z5214,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1639,(R Z6188 u75 75),Z1639,Z1639⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7174 u75 75),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3883⟩,⟨⟨(R u16 Z777 16),(R Z5446 u100 100),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1899,(R Z6544 u28 28),Z1899,Z1899⟩,⟨Z3124,Z7378,Z3124,Z3124⟩,(R Z4344 u112 112)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5580 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2059 120),(R Z6796 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3384,(R Z7749 u28 28),Z3384,Z3384⟩,(R (R Z4753 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4762 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5592 u100 100),Z1082,Z1082⟩,⟨(R (R Z2105 u42 42) u43 43),Z6812,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨Z3422,Z7776,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4893 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1359,(R (R Z5841 u112 112) u124 124),Z1359,Z1359⟩,⟨(R u121 Z2547 121),Z6985,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R u1 Z398 1),(R Z5222 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1654,(R Z6208 u75 75),Z1654,Z1654⟩,⟨Z2836,(R Z7182 u75 75),Z2836,Z2836⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5457 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),Z6572,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4806 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R (R Z5648 u117 117) u124 124),Z1121,Z1121⟩,⟨Z2308,Z6850,Z2308,Z2308⟩,Z3500⟩,⟨⟨Z270,(R (R Z5088 u84 84) u93 93),Z270,Z270⟩,⟨(R Z1393 u75 75),Z5984,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2626,(R Z7046 u75 75),Z2626,Z2626⟩,Z3762⟩,⟨⟨(R u16 Z547 16),(R Z5257 u100 100),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1698 65),Z6284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7243 u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨Z877,(R Z5495 u117 117),Z877,Z877⟩,⟨Z1954,Z6664,Z1954,Z1954⟩,⟨Z3211,Z7556,Z3211,Z3211⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4827 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R (R Z5694 u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6892,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3550⟩,⟨⟨(R u71 Z324 71),(R (R Z5120 u84 84) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1554,Z6056,Z1554,Z1554⟩,⟨Z2651,(R Z7097 u28 28),Z2651,Z2651⟩,Z3820⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5298,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z7307,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z932,(R (R Z5524 u93 93) u100 100),Z932,Z932⟩,⟨(R u7 Z1986 7),Z6736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3294 126),Z7622,(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4536⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4854 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5746,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2439 107),Z6921,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3609⟩,⟨⟨(R u7 Z340 7),(R (R Z5170 u84 84) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1601 u93 93),(R Z6132 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2744,(R Z7130 u28 28),Z2744,Z2744⟩,Z3866⟩,⟨⟨(R u7 Z725 7),(R Z5426 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6492,Z1871,Z1871⟩,⟨(R u57 Z3033 57),Z7338,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1023,(R (R Z5562 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z6761 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z7712,Z3351,Z3351⟩,(R Z4671 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4767 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1089,Z5602,Z1089,Z1089⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6823,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨Z3428,Z7803,Z3428,Z3428⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4903 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5849 u112 112) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6994 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3672⟩,⟨⟨(R u65 Z421 65),(R Z5229 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1658 u80 80),(R Z6232 u75 75),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7207 u75 75),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5462 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1926,Z6592,Z1926,Z1926⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7503,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4812 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R Z5657 u100 100),Z1126,Z1126⟩,⟨Z2319,Z6863,Z2319,Z2319⟩,Z3512⟩,⟨⟨(R Z295 u78 78),(R Z5096 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5996,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2633,(R Z7052 u75 75),Z2633,Z2633⟩,Z3778⟩,⟨⟨Z599,Z5263,Z599,Z599⟩,⟨Z1712,Z6360,Z1712,Z1712⟩,⟨(R u120 Z2920 120),(R (R Z7254 u28 28) u75 75),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z887,(R (R Z5504 u117 117) u124 124),Z887,Z887⟩,⟨Z1963,Z6708,Z1963,Z1963⟩,⟨Z3231,Z7582,Z3231,Z3231⟩,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4834 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1203 u23 23),(R (R Z5704 u100 100) u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6900,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3568⟩,⟨⟨(R u71 Z328 71),(R (R Z5133 u84 84) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1566,Z6072,Z1566,Z1566⟩,⟨Z2665,Z7102,Z2665,Z2665⟩,Z3825⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z5303 u117 117),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1788,Z6432,Z1788,Z1788⟩,⟨(R u121 Z2955 121),Z7313,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5530 u93 93) u100 100) u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z7654,Z3319,Z3319⟩,Z4630⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4876 u76 76) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5821 u112 112) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2446 107),Z6926,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3616⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1605 u93 93),Z6148,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2780 62),Z7146,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5431 u100 100),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1879,Z6504,Z1879,Z1879⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7355 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4313 u93 93)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5567 u93 93) u112 112),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2035,(R Z6769 u28 28),Z2035,Z2035⟩,⟨Z3357,(R Z7735 u28 28),Z3357,Z3357⟩,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4776 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,Z5627,Z1105,Z1105⟩,⟨(R u107 (R (R Z2241 u75 75) u105 105) 107),(R Z6839 u28 28),(R u107 (R (R Z2241 u75 75) u105 105) 107),(R u107 (R (R Z2241 u75 75) u105 105) 107)⟩,Z3456⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5062 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1374,(R (R Z5871 u117 117) u124 124),Z1374,Z1374⟩,⟨(R (R Z2586 u52 52) u58 58),Z7003,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3691⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5246,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u1 Z1668 1),Z6252,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2857 120),(R (R Z7217 u28 28) u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5483,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1934,Z6612,Z1934,Z1934⟩,⟨(R u126 Z3199 126),Z7516,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4818 u76 76) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R Z5681 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2342 u105 105),Z6877,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3521⟩,⟨⟨(R u7 Z306 7),(R (R Z5104 u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1464,Z6012,Z1464,Z1464⟩,⟨(R Z2638 u52 52),Z7057,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3784⟩,⟨⟨Z615,(R Z5285 u112 112),Z615,Z615⟩,⟨(R u106 Z1743 106),Z6380,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2924 120),(R Z7265 u75 75),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4121 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5510 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1971,Z6719,Z1971,Z1971⟩,⟨(R Z3235 u64 64),(R Z7591 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4841 u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1212 120),Z5731,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2404,(R Z6909 u75 75),Z2404,Z2404⟩,Z3574⟩,⟨⟨(R u71 Z332 71),(R Z5140 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1578 u23 23),Z6092,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2723,Z7112,Z2723,Z2723⟩,Z3854⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5309 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u107 Z1808 107),(R Z6455 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z967 u84 84),(R Z5536 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),Z6747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,Z7675,Z3323,Z3323⟩,Z4646⟩⟩,⟨⟨⟨Z161,(R Z4882 u76 76),Z161,Z161⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5827,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6959,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3633⟩,⟨⟨(R u71 Z366 71),(R (R Z5189 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1633,(R Z6172 u75 75),Z1633,Z1633⟩,⟨(R u62 Z2792 62),Z7153,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3880⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5439 u117 117),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1894,Z6524,Z1894,Z1894⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7370,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5573 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2053 u56 56),Z6776,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3378,(R Z7743 u28 28),Z3378,Z3378⟩,(R Z4719 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4799 u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5636 u112 112) u124 124),Z1114,Z1114⟩,⟨Z2300,(R Z6843 u28 28),Z2300,Z2300⟩,Z3472⟩,⟨⟨Z259,(R Z5068 u84 84),Z259,Z259⟩,⟨Z1389,(R Z5964 u75 75),Z1389,Z1389⟩,⟨(R u116 Z2598 116),(R Z7037 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3735⟩,⟨⟨Z514,(R Z5252 u100 100),Z514,Z514⟩,⟨(R u1 Z1677 1),Z6268,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2869,(R Z7230 u75 75),Z2869,Z2869⟩,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨Z864,(R Z5488 u112 112),Z864,Z864⟩,⟨Z1945,Z6636,Z1945,Z1945⟩,⟨(R u126 Z3207 126),(R Z7530 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),(R (R Z5687 u100 100) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2347 u105 105),Z6888,(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3534⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1472 u30 30),(R Z6036 u75 75),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2645 116),Z7089,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3801⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5290 u124 124),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u106 Z1756 106),Z6404,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2941 57),(R Z7278 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5516 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1976,(R Z6731 u75 75),Z1976,Z1976⟩,⟨Z3259,Z7599,Z3259,Z3259⟩,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1224 120),(R Z5737 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2423 u43 43),(R Z6916 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3591⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5146 u84 84) u124 124),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1589,Z6116,Z1589,Z1589⟩,⟨Z2735,Z7122,Z2735,Z2735⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5420 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6468,Z1825,Z1825⟩,⟨(R u57 Z3020 57),(R Z7333 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4224⟩,⟨⟨Z976,(R Z5541 u93 93),Z976,Z976⟩,⟨(R u71 Z2016 71),(R Z6756 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,(R Z7692 u28 28),Z3333,Z3333⟩,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4887 u76 76) u112 112) u124 124),Z166,Z166⟩,⟨Z1352,(R (R Z5833 u117 117) u124 124),Z1352,Z1352⟩,⟨(R u57 Z2518 57),Z6966,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨Z387,(R Z5215 u112 112),Z387,Z387⟩,⟨Z1641,(R Z6192 u75 75),Z1641,Z1641⟩,⟨(R u126 Z2815 126),(R Z7176 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3886⟩,⟨⟨(R u16 Z783 16),(R (R Z5447 u100 100) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1902,(R Z6548 u28 28),Z1902,Z1902⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7383,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4347⟩,⟨⟨Z1076,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1076,Z1076⟩,⟨(R u120 Z2072 120),Z6797,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3385,(R Z7753 u28 28),Z3385,Z3385⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4763 u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1083,(R (R Z5596 u100 100) u124 124),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6815,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3424,Z7782,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4896 u76 76) u124 124),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1360,(R Z5842 u112 112),Z1360,Z1360⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u1 Z404 1),(R (R Z5223 u93 93) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1655 u80 80),(R Z6212 u75 75),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2837,(R Z7183 u75 75),Z2837,Z2837⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u1 Z828 1),Z5458,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1923 u117 117),Z6576,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7492,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4807 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R Z5649 u117 117),Z1123,Z1123⟩,⟨Z2310,Z6853,Z2310,Z2310⟩,Z3501⟩,⟨⟨Z289,(R (R Z5090 u84 84) u100 100),Z289,Z289⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5988,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2630,(R Z7047 u75 75),Z2630,Z2630⟩,Z3763⟩,⟨⟨Z548,Z5260,Z548,Z548⟩,⟨(R u65 Z1701 65),Z6292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2914 120),(R (R Z7248 u28 28) u75 75),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u26 Z878 26),Z5498,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1957,Z6672,Z1957,Z1957⟩,⟨Z3228,(R Z7568 u28 28),Z3228,Z3228⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4830 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1177,(R (R Z5696 u100 100) u124 124),Z1177,Z1177⟩,⟨(R u62 Z2362 62),Z6893,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3563⟩,⟨⟨(R u71 Z325 71),(R (R Z5127 u84 84) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1557,Z6060,Z1557,Z1557⟩,⟨Z2655,Z7099,Z2655,Z2655⟩,Z3822⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5299 u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1768,Z6420,Z1768,Z1768⟩,⟨(R u57 Z2947 57),Z7308,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z938 u23 23),(R (R (R Z5525 u93 93) u100 100) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1987 7),Z6737,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7633 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4855 u76 76) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5748 u117 117) u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2440 107),(R Z6922 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3610⟩,⟨⟨(R u7 Z341 7),(R Z5171 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1602 u93 93),Z6136,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2745,(R Z7131 u28 28),Z2745,Z2745⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R (R Z5427 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1873,(R Z6495 u28 28),Z1873,Z1873⟩,⟨(R u121 Z3055 121),Z7346,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4246 u124 124)⟩,⟨⟨Z1032,(R (R Z5564 u93 93) u124 124),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z6763 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z7718,Z3352,Z3352⟩,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4770 u76 76) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R Z5606 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6824,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z5852 u112 112) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6995 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3677⟩,⟨⟨(R u65 Z430 65),(R (R Z5231 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6240,Z1659,Z1659⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z7209 u75 75),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5463,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1927,Z6600,Z1927,Z1927⟩,⟨(R u126 Z3195 126),Z7506,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4396 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4813 u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R (R Z5659 u100 100) u117 117),Z1127,Z1127⟩,⟨Z2320,Z6869,Z2320,Z2320⟩,Z3515⟩,⟨⟨Z296,(R Z5097 u84 84),Z296,Z296⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6000,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2634 u52 52),Z7054,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3780⟩,⟨⟨(R u14 Z605 14),(R Z5264 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1724,(R Z6364 u28 28),Z1724,Z1724⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z7256 u28 28) u75 75),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z897,(R Z5505 u117 117),Z897,Z897⟩,⟨Z1965,Z6713,Z1965,Z1965⟩,⟨(R Z3232 u64 64),(R Z7588 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4836 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5707 u100 100) u124 124),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u126 Z2382 126),(R Z6901 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3569⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1569,Z6076,Z1569,Z1569⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7106,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3830⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5305 u124 124),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1790 u43 43),Z6440,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨Z961,(R (R Z5531 u93 93) u100 100),Z961,Z961⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,Z7661,Z3320,Z3320⟩,Z4632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4877 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5822 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2451 u112 112),Z6947,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3619⟩,⟨⟨(R u71 Z361 71),(R (R Z5181 u84 84) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,Z6152,Z1606,Z1606⟩,⟨(R u62 Z2781 62),Z7147,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5435,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1885,Z6508,Z1885,Z1885⟩,⟨(R u121 Z3059 121),(R Z7356 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z1047 u23 23),(R (R (R Z5568 u93 93) u112 112) u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2041,Z6771,Z2041,Z2041⟩,⟨Z3372,(R Z7736 u28 28),Z3372,Z3372⟩,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4778 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z5631,Z1107,Z1107⟩,⟨Z2295,(R Z6840 u28 28),Z2295,Z2295⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5065 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1376,Z5956,Z1376,Z1376⟩,⟨(R u116 Z2589 116),Z7010,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3696⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z5247 u100 100),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u1 Z1672 1),(R Z6256 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2859 120),(R Z7219 u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5484 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1935,Z6620,Z1935,Z1935⟩,⟨(R u126 Z3201 126),(R Z7522 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4819 u76 76) u93 93) u112 112),Z35,Z35⟩,⟨(R u71 Z1163 71),(R (R Z5683 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2344 u105 105),Z6882,(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3522⟩,⟨⟨(R u7 Z315 7),(R (R Z5107 u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1469 u30 30),Z6020,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u116 Z2640 116),(R Z7058 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3786⟩,⟨⟨Z618,Z5286,Z618,Z618⟩,⟨Z1744,Z6384,Z1744,Z1744⟩,⟨(R u120 Z2928 120),(R Z7267 u75 75),(R u120 Z2928 120),(R u120 Z2928 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5513 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1973,Z6720,Z1973,Z1973⟩,⟨Z3247,(R Z7592 u28 28),Z3247,Z3247⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1217 120),(R Z5732 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2411,(R Z6910 u75 75),Z2411,Z2411⟩,Z3575⟩,⟨⟨(R u71 Z333 71),(R (R Z5141 u84 84) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1579 u23 23),Z6100,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2729,(R Z7118 u28 28),Z2729,Z2729⟩,Z3858⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5312 u124 124),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1814 u100 100),(R Z6456 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),Z7325,(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z968 u84 84),(R Z5537 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6748 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3325,(R Z7688 u28 28),Z3325,Z3325⟩,Z4648⟩⟩,⟨⟨⟨Z162,(R (R Z4883 u76 76) u112 112),Z162,Z162⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5828 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,Z3642⟩,⟨⟨(R u71 Z367 71),(R Z5210 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1634,(R Z6180 u75 75),Z1634,Z1634⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7157,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3881⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5441 u124 124),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1895,Z6532,Z1895,Z1895⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7371,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4328⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5576 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),Z6794,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3380,(R Z7747 u28 28),Z3380,Z3380⟩,(R Z4732 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4800 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,(R Z5637 u112 112),Z1116,Z1116⟩,⟨Z2302,(R Z6845 u28 28),Z2302,Z2302⟩,Z3488⟩,⟨⟨(R u14 Z262 14),(R (R Z5069 u84 84) u117 117),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1390 u75 75),Z5968,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u116 Z2602 116),(R Z7040 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3754⟩,⟨⟨(R Z515 u43 43),(R Z5253 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1678 1),Z6271,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2877 u117 117),(R Z7232 u75 75),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u26 Z866 26),(R Z5489 u112 112),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1949,Z6644,Z1949,Z1949⟩,⟨(R u126 Z3208 126),Z7533,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R (R Z5688 u100 100) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1541 126),Z6040,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2646 116),Z7090,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3803⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5292 u112 112),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1757,Z6408,Z1757,Z1757⟩,⟨(R u57 Z2942 57),(R Z7280 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4146 u84 84)⟩,⟨⟨Z917,(R (R Z5517 u93 93) u117 117),Z917,Z917⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨Z3260,Z7605,Z3260,Z3260⟩,Z4524⟩⟩,⟨⟨⟨Z87,(R (R (R Z4847 u76 76) u100 100) u124 124),Z87,Z87⟩,⟨(R u120 Z1228 120),(R Z5739 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2425,Z6918,Z2425,Z2425⟩,Z3593⟩,⟨⟨(R u7 Z337 7),(R Z5147 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1597,Z6120,Z1597,Z1597⟩,⟨Z2738,Z7127,Z2738,Z2738⟩,Z3862⟩,⟨⟨(R u7 Z720 7),(R Z5423 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z6472,Z1831,Z1831⟩,⟨(R u57 Z3022 57),Z7334,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4228 u112 112)⟩,⟨⟨Z982,(R (R Z5559 u93 93) u112 112),Z982,Z982⟩,⟨(R u71 Z2018 71),(R Z6757 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z7696 u28 28),Z3335,Z3335⟩,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4888 u76 76) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1353,(R Z5834 u117 117),Z1353,Z1353⟩,⟨(R u121 Z2535 121),(R Z6972 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u1 Z389 1),Z5216,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1643,(R (R Z6196 u28 28) u75 75),Z1643,Z1643⟩,⟨(R u126 Z2816 126),(R (R Z7178 u28 28) u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3895 u76 76)⟩,⟨⟨Z811,(R Z5448 u100 100),Z811,Z811⟩,⟨Z1919,(R Z6552 u28 28),Z1919,Z1919⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7385,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4350⟩,⟨⟨Z1077,(R (R Z5583 u93 93) u117 117),Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u112 112),Z6800,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3386,(R Z7754 u28 28),Z3386,Z3386⟩,(R (R Z4755 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1086,(R Z5597 u100 100),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6818,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3425,Z7784,Z3425,Z3425⟩⟩,⟨⟨Z194,(R (R (R Z4899 u76 76) u117 117) u124 124),Z194,Z194⟩,⟨Z1361,(R (R Z5845 u112 112) u124 124),Z1361,Z1361⟩,⟨(R Z2556 u117 117),(R Z6992 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3668⟩,⟨⟨(R u1 Z405 1),(R Z5224 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1656 u80 80),(R Z6216 u75 75),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2839,(R Z7203 u75 75),Z2839,Z2839⟩,(R Z3992 u76 76)⟩,⟨⟨(R u1 Z830 1),Z5459,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,⟨(R u62 Z3181 62),Z7495,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4808 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5652 u124 124),Z1124,Z1124⟩,⟨Z2313,Z6860,Z2313,Z2313⟩,Z3503⟩,⟨⟨Z292,(R Z5091 u84 84),Z292,Z292⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5991 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2631,(R Z7048 u75 75),Z2631,Z2631⟩,Z3775⟩,⟨⟨(R u16 Z551 16),(R Z5261 u112 112),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1704 65),Z6352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z7250 u28 28) u75 75),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u26 Z879 26),(R Z5499 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1959,Z6680,Z1959,Z1959⟩,⟨Z3229,Z7572,Z3229,Z3229⟩,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4831 u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R Z5697 u100 100),Z1182,Z1182⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6894,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3564⟩,⟨⟨(R u71 Z326 71),(R (R Z5130 u84 84) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1560,(R Z6064 u28 28),Z1560,Z1560⟩,⟨Z2658,Z7100,Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u14 Z657 14),(R Z5301 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1771,Z6424,Z1771,Z1771⟩,⟨(R (R u57 Z2948 57) u58 58),Z7309,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4171 u84 84)⟩,⟨⟨(R Z940 u23 23),(R (R Z5526 u93 93) u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1990 7),(R Z6738 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z7637,Z3317,Z3317⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4857 u76 76) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5749 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2441,Z6923,Z2441,Z2441⟩,Z3613⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5172 u84 84) u112 112),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1603 u93 93),Z6140,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2772,(R Z7132 u28 28),Z2772,Z2772⟩,Z3873⟩,⟨⟨(R u71 Z746 71),(R (R Z5429 u93 93) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,(R Z6496 u28 28),Z1874,Z1874⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7347,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4248 u124 124)⟩,⟨⟨Z1041,(R Z5565 u93 93),Z1041,Z1041⟩,⟨Z2024,Z6766,Z2024,Z2024⟩,⟨Z3353,(R Z7733 u28 28),Z3353,Z3353⟩,(R Z4688 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4772 u76 76) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z5607,Z1103,Z1103⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5059 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,(R (R Z5858 u117 117) u124 124),Z1368,Z1368⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6996 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3689⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R (R Z5233 u93 93) u124 124),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨(R u1 Z1663 1),Z6244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z7210 u75 75),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5481 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z6604,Z1928,Z1928⟩,⟨(R u126 Z3197 126),(R Z7512 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R Z5661 u100 100) u124 124),Z1128,Z1128⟩,⟨Z2325,Z6871,Z2325,Z2325⟩,Z3517⟩,⟨⟨(R Z297 u78 78),(R (R Z5098 u84 84) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1459,Z6004,Z1459,Z1459⟩,⟨(R Z2635 u52 52),Z7055,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3782⟩,⟨⟨(R u14 Z606 14),(R Z5266 u124 124),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1734 u42 42),Z6368,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7259 u75 75),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z909,(R Z5508 u124 124),Z909,Z909⟩,⟨Z1968,Z6715,Z1968,Z1968⟩,⟨(R Z3233 u64 64),(R Z7589 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4837 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5725 u112 112),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6903 u75 75),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3570⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1574 u23 23),Z6080,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z7107,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩,Z3833⟩,⟨⟨Z705,Z5306,Z705,Z705⟩,⟨(R Z1791 u43 43),Z6448,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2958 121),Z7320,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4187 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5534 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z7667,Z3321,Z3321⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4879 u76 76) u117 117),Z141,Z141⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5824 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u16 Z2463 16),(R Z6949 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3620⟩,⟨⟨(R u71 Z363 71),(R Z5182 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u16 Z1614 16),Z6160,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 Z2789 62),Z7151,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z5436 u112 112),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1888,Z6512,Z1888,Z1888⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7361 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5570 u93 93) u112 112) u124 124),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2048,Z6772,Z2048,Z2048⟩,⟨Z3373,(R Z7741 u28 28),Z3373,Z3373⟩,(R (R Z4714 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4780 u76 76) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R Z5632 u112 112),Z1108,Z1108⟩,⟨Z2297,(R Z6841 u28 28),Z2297,Z2297⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5066 u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,Z5959,Z1378,Z1378⟩,⟨(R u116 Z2590 116),Z7022,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3703⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z5250 u100 100),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u1 Z1674 1),Z6260,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2860 120),(R Z7221 u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z5486 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1936,Z6628,Z1936,Z1936⟩,⟨(R u126 Z3202 126),(R Z7525 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4820 u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),(R (R Z5685 u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2345,(R Z6884 u75 75),Z2345,Z2345⟩,Z3524⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5108 u84 84) u93 93) u112 112),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1470 u30 30),Z6028,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2642 116),Z7059,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3787⟩,⟨⟨Z625,Z5287,Z625,Z625⟩,⟨(R u106 Z1746 106),Z6392,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2938 57),(R Z7271 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5514 u93 93) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1974,(R Z6721 u28 28),Z1974,Z1974⟩,⟨Z3257,(R Z7594 u28 28),Z3257,Z3257⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4843 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1222,(R (R Z5734 u112 112) u117 117),Z1222,Z1222⟩,⟨Z2415,(R Z6911 u75 75),Z2415,Z2415⟩,Z3579⟩,⟨⟨Z334,(R Z5142 u84 84),Z334,Z334⟩,⟨Z1586,(R Z6104 u75 75),Z1586,Z1586⟩,⟨Z2731,Z7120,Z2731,Z2731⟩,Z3859⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5418 u93 93),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1819,Z6460,Z1819,Z1819⟩,⟨Z3018,Z7326,Z3018,Z3018⟩,Z4211⟩,⟨⟨Z971,(R (R Z5538 u93 93) u117 117),Z971,Z971⟩,⟨(R u71 Z2012 71),(R Z6751 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R Z7689 u28 28),Z3326,Z3326⟩,(R Z4654 u112 112)⟩⟩,⟨⟨⟨Z163,(R (R Z4884 u76 76) u112 112),Z163,Z163⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5830 u124 124),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6964,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R u71 Z370 71),Z5211,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1637,(R Z6184 u75 75),Z1637,Z1637⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7162,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3882⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5442,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1897,(R Z6536 u28 28),Z1897,Z1897⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7377,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4340⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5577 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),Z6795,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3382,(R Z7748 u28 28),Z3382,Z3382⟩,(R (R Z4751 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4801 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z5641 u124 124),Z1118,Z1118⟩,⟨Z2304,(R Z6847 u28 28),Z2304,Z2304⟩,Z3489⟩,⟨⟨(R u14 Z265 14),(R (R Z5071 u84 84) u124 124),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1391 u75 75),Z5976,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2611 u122 122),(R Z7041 u75 75),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩,⟨⟨(R Z518 u43 43),(R (R Z5254 u100 100) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1689 65),Z6272,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7240 u75 75),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u26 Z873 26),(R (R Z5492 u112 112) u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1950,Z6652,Z1950,Z1950⟩,⟨(R u126 Z3209 126),Z7552,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4825 u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2351 62),Z6890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3546⟩,⟨⟨(R u71 Z321 71),(R (R Z5114 u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z6048,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u116 Z2647 116),Z7095,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3805⟩,⟨⟨(R Z651 u93 93),(R (R Z5294 u112 112) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u106 Z1758 106),(R Z6411 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2944 57),(R Z7282 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4148 u84 84)⟩,⟨⟨Z919,(R (R Z5519 u93 93) u124 124),Z919,Z919⟩,⟨(R u7 Z1981 7),Z6734,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3263,Z7606,Z3263,Z3263⟩,(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4848 u76 76) u100 100),Z88,Z88⟩,⟨(R Z1229 u84 84),(R Z5741 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2427 u43 43),Z6919,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3596⟩,⟨⟨(R u7 Z338 7),(R Z5167 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1598,Z6124,Z1598,Z1598⟩,⟨Z2740,(R Z7128 u28 28),Z2740,Z2740⟩,Z3863⟩,⟨⟨(R u7 Z722 7),(R (R Z5424 u93 93) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6476,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3029 57),Z7336,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4236⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5560 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z6758 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,Z7699,Z3339,Z3339⟩,(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4890 u76 76) u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1355,(R Z5837 u124 124),Z1355,Z1355⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u1 Z392 1),(R Z5218 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1650,(R Z6200 u75 75),Z1650,Z1650⟩,⟨(R u126 Z2818 126),(R Z7180 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5452 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),(R Z6560 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7387,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4356 u117 117)⟩,⟨⟨Z1079,(R (R Z5586 u93 93) u124 124),Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R Z6808 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,(R Z7756 u28 28),Z3388,Z3388⟩,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30485 ok30485)
