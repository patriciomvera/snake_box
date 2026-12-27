import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23865 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953878499386) (lf 286725) (lf 286725)) (node (lf 1369129474381414440) (lf 1103486373316771876) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 48934106603545) (lf 882787994900365334) (lf 48934106603545) (lf 48934106603545)) (lf 3391845)) (node (node (lf 112711552966797) (lf 8855301946572114755638) (lf 112711552966797) (lf 112711552966797)) (node (lf 368669) (lf 1130522266477199422) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 118759604551712) (lf 15369789635) (lf 15369789635)) (lf 14228185172)) (node (node (lf 50031738724379) (lf 9150666042126304673878) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430101703) (lf 7305658325498614562824) (lf 14430101703) (lf 14430101703)) (lf 2056439) (lf 1035940071326973976)) (node (node (lf 1026915284114751620) (lf 1130493676355878932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184724396580940) (lf 7969732107153134878732) (lf 184724396580940) (lf 184724396580940)) (lf 3326221) (lf 14227767336))) (node (node (node (lf 1597579) (lf 125358016593996) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 1130512369261789222) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 7969786155846221561878) (lf 16711885015) (lf 16711885015)) (lf 3424627)) (node (node (lf 14026940557) (lf 1080966172667363386) (lf 14026940557) (lf 14026940557)) (node (lf 4362592289) (lf 5682227753418909384712) (lf 4362592289) (lf 4362592289)) (node (lf 7986798663) (lf 7969930278730879074340) (lf 7986798663) (lf 7986798663)) (lf 1080963975187660854)) (node (node (lf 2214830093) (lf 1103458883646619656) (lf 2214830093) (lf 2214830093)) (node (lf 14564237449) (lf 8191237149027105013768) (lf 14564237449) (lf 14564237449)) (lf 8121147495) (lf 1117015860944044056)) (node (node (lf 22542605918217) (lf 1130496975025029142) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948497) (lf 828744804740546580) (lf 16174948497) (lf 16174948497)) (lf 3309873) (lf 1035953265466703912))) (node (node (node (lf 9463472261) (lf 126458199326806) (lf 9463472261) (lf 9463472261)) (node (lf 135802505339063) (lf 1130525563669954602) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832738461) (lf 101165404782618) (lf 14832738461) (lf 14832738461)) (lf 3441023)) (node (node (lf 46731190542357) (lf 9150539935839179931724) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 828743704423596040) (lf 15235326147) (lf 15235326147)) (node (lf 7181459531) (lf 7969885243834116915238) (lf 7181459531) (lf 7181459531)) (lf 837755296490422296)) (node (node (lf 516119) (lf 134702523547656) (lf 516119) (lf 516119)) (node (lf 113263322349706) (lf 7305577262904345001996) (lf 113263322349706) (lf 113263322349706)) (lf 206716307161176) (lf 116558702215196)) (node (node (lf 837765199679471754) (lf 1130496975293464602) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531272257522516036) (lf 882786895388737556) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195211) (lf 136350985551916))) (node (node (node (lf 145137145552900) (lf 15301689444) (lf 145137145552900) (lf 145137145552900)) (node (lf 16644571321) (lf 138001998348358) (lf 16644571321) (lf 16644571321)) (node (lf 53332689952801) (lf 882795691481792544) (lf 53332689952801) (lf 53332689952801)) (lf 131950455947288)) (node (node (lf 963870385950048390) (lf 9150593983432754987092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295802051) (lf 738665108095631368) (lf 14295802051) (lf 14295802051)) (node (lf 7583965233) (lf 7969930296323065118788) (lf 7583965233) (lf 7583965233)) (lf 12482723864)) (node (node (lf 12013838499) (lf 1103472078054785036) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 7305604284502109274124) (lf 121510062301325) (lf 121510062301325)) (lf 3195139) (lf 8486421093999130017820)) (node (node (lf 130304007577741) (lf 16443179040) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 828753600833699860) (lf 52232641372183) (lf 52232641372183)) (lf 3424599) (lf 12214550582)))) (node (node (node (node (lf 548899) (lf 117660629778496) (lf 548899) (lf 548899)) (node (lf 132503030849709) (lf 1103500666968145956) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 6125057705276382412822) (lf 66526963769429) (lf 66526963769429)) (lf 3391851)) (node (node (lf 1187979) (lf 8412724203990356328502) (lf 1187979) (lf 1187979)) (node (lf 4362592311) (lf 1103500669115629636) (lf 4362592311) (lf 4362592311)) (node (lf 1035953273856082082) (lf 999910174259494944) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1138778)) (node (node (lf 102265051635850) (lf 1117015860944044122) (lf 102265051635850) (lf 102265051635850)) (node (lf 14564253893) (lf 8191102041038283653128) (lf 14564253893) (lf 14564253893)) (lf 2056419) (lf 1026937269984591896)) (node (node (lf 1368103) (lf 138001058529300) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 8191102043237306908684) (lf 123709085573325) (lf 123709085573325)) (lf 3490073) (lf 15301640232))) (node (node (node (lf 7158066364012550996100) (lf 136353133035596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388643) (lf 1130517866820010022) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 909828289865531414) (lf 16711950553) (lf 16711950553)) (lf 3408249)) (node (node (lf 1204243) (lf 8855355995265201438784) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 7231754255613330292744) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 7305703377987562766374) (lf 15503777959) (lf 15503777959)) (lf 1026937272333533268)) (node (node (lf 86321998758028) (lf 1103464381204840456) (lf 86321998758028) (lf 86321998758028)) (node (lf 1712265) (lf 7969903241739952013320) (lf 1712265) (lf 1712265)) (lf 974903) (lf 10469310492)) (node (node (lf 1400875) (lf 138001058545686) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 6051225691885624573972) (lf 5839167571) (lf 5839167571)) (lf 3522881) (lf 100067101294636))) (node (node (node (lf 10000375941) (lf 15033172058) (lf 10000375941) (lf 10000375941)) (node (lf 7010591510958326464662) (lf 1103489672657010736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 936833390257373210) (lf 6510338135) (lf 6510338135)) (lf 9060024344)) (node (node (lf 117108525670533) (lf 8855401037858544992332) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 675614713043927048) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 8191327237512327004198) (lf 16175177933) (lf 16175177933)) (lf 105557411561496)) (node (node (lf 6509830173) (lf 1103489669972656136) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 675616912067182604) (lf 42336231399437) (lf 42336231399437)) (lf 1121531563521802424) (lf 125354795368476)) (node (node (lf 3020251173) (lf 1130507970409906202) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 999880487445200916) (lf 117112149942421) (lf 117112149942421)) (lf 3457357) (lf 8265105209906579554348))) (node (node (node (lf 1269899) (lf 131956831289446) (lf 1269899) (lf 1269899)) (node (lf 3959775259) (lf 138002669437008) (lf 3959775259) (lf 3959775259)) (node (lf 1585320401054597152) (lf 792724797103849504) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1026906486007955484)) (node (node (lf 48929945346069) (lf 1026938369496268886) (lf 48929945346069) (lf 48929945346069)) (node (lf 13758931077) (lf 882780298318970888) (lf 13758931077) (lf 13758931077)) (node (lf 16174948529) (lf 8191327260602071187536) (lf 16174948529) (lf 16174948529)) (lf 14362001432)) (node (node (lf 15235080355) (lf 134702523580428) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 747674506507845644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3482023) (lf 9150593952646429409308)) (node (node (lf 1062946280693907596) (lf 134703328296992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976631447) (lf 7674593213570546450452) (lf 122609976631447) (lf 122609976631447)) (lf 3359067) (lf 12214681654)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (node (lf 132503030833297) (lf 1103478676869480486) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691792317210438565912) (lf 6494001593950499291158) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3285391)) (node (node (lf 1433739) (lf 8486421110491804434490) (lf 1433739) (lf 1433739)) (node (lf 106115691405487) (lf 1130525565549002822) (lf 106115691405487) (lf 106115691405487)) (node (lf 1603336999258325028) (lf 7969741127546529169444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 15436177510)) (node (node (lf 18143888236565) (lf 136347495776346) (lf 18143888236565) (lf 18143888236565)) (node (lf 1712327) (lf 7969786148149640167432) (lf 1712327) (lf 1712327)) (lf 1859763) (lf 1008923970718318616)) (node (node (lf 1324114369164140578) (lf 1103500665894404116) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 132506252353743) (lf 936849886958714892) (lf 132506252353743) (lf 132506252353743)) (lf 3309863) (lf 16643981352))) (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 1130500274902138922) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 7674728322658879438870) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506553)) (node (node (lf 10403094675) (lf 1008911876090445888) (lf 10403094675) (lf 10403094675)) (node (lf 12953567408) (lf 8190984947447971807240) (lf 12953567408) (lf 12953567408)) (node (lf 16712081639) (lf 891813892429758502) (lf 16712081639) (lf 16712081639)) (lf 1035945571099918422)) (node (node (lf 120956816359564) (lf 137997836353544) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979623499) (lf 5534689831825006821388) (lf 58829979623499) (lf 58829979623499)) (lf 16712130743) (lf 7527046286976412385308)) (node (node (lf 1342130966965354539) (lf 1103490770423824406) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14430150867) (lf 7231817312605183361044) (lf 14430150867) (lf 14430150867)) (lf 3227973) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 16107044954) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 1130514568956166192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269340878) (lf 7674584209669826576410) (lf 123160269340878) (lf 123160269340878)) (lf 112159246352408)) (node (node (lf 116558232961156) (lf 1117004865827848268) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505150531) (lf 828744803935240200) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 8191291214212866113584) (lf 15906480301) (lf 15906480301)) (lf 918828887084204056)) (node (node (lf 53330676293661) (lf 1103496267042521096) (lf 53330676293661) (lf 53330676293661)) (node (lf 121510062301387) (lf 7674521151578461880332) (lf 121510062301387) (lf 121510062301387)) (lf 2007277) (lf 136349911810076)) (node (node (lf 97318390292645) (lf 1130522264061280282) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 7010501419716539875348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244369) (lf 9150593961442522431532))) (node (node (node (lf 42334217805837) (lf 136355548954736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004372998078618) (lf 1103489673596534846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764496) (lf 972868784883023904) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 117656804573224)) (node (node (lf 18143619751945) (lf 8412724221582542372950) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289221) (lf 972852292208558088) (lf 117111747289221) (lf 117111747289221)) (lf 811091) (lf 15435874328)) (node (node (lf 1351717) (lf 1103496267310956556) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 891789696731185164) (lf 14027448523) (lf 14027448523)) (lf 3227913) (lf 9150666010240467468316)) (node (node (lf 11879702695) (lf 134704133701664) (lf 11879702695) (lf 11879702695)) (node (lf 8191327264458147414166) (lf 7453367392674450538516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490139) (lf 112162668904506)))) (node (node (node (node (lf 1335431) (lf 116561923440716) (lf 1335431) (lf 1335431)) (node (lf 1080961229026328720) (lf 1103486373450989606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 7674593214670058078230) (lf 14564384981) (lf 14564384981)) (lf 3457393)) (node (node (lf 1695919) (lf 1080966172667232314) (lf 1695919) (lf 1695919)) (node (lf 105565935583406) (lf 1103500669920936016) (lf 105565935583406) (lf 105565935583406)) (node (lf 15906676901) (lf 972878685588357156) (lf 15906676901) (lf 15906676901)) (lf 16644104312)) (node (node (lf 1946378261) (lf 1080990361923174502) (lf 1946378261) (lf 1946378261)) (node (lf 14564335813) (lf 7969849198544423469064) (lf 14564335813) (lf 14564335813)) (lf 2007269) (lf 123151745499160)) (node (node (lf 1035927981061849222) (lf 137998775877654) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085556881) (lf 675621310113693716) (lf 123709085556881) (lf 123709085556881)) (lf 3244331) (lf 1117004865827602472))) (node (node (node (lf 4630618117) (lf 136353669906516) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 1103490771766001706) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7969930271034297679894) (lf 15101305037) (lf 15101305037)) (lf 3416479)) (node (node (lf 12013723795) (lf 8855464081656258527296) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 6051198663690790535176) (lf 5033730115) (lf 5033730115)) (node (lf 1974501) (lf 999900283486847014) (lf 1974501) (lf 1974501)) (lf 85764591550488)) (node (node (lf 778273) (lf 1103475376321282056) (lf 778273) (lf 778273)) (node (lf 927853687049044106) (lf 6124985642184786214924) (lf 927853687049044106) (lf 927853687049044106)) (lf 1117028512710705334) (lf 100066027552796)) (node (node (lf 102816082649251) (lf 1130525562327777302) (lf 102816082649251) (lf 102816082649251)) (node (lf 14430134419) (lf 738671705165398036) (lf 14430134419) (lf 14430134419)) (lf 3227975) (lf 125355869110316))) (node (node (node (lf 1237127) (lf 15033253984) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 1130525564072607792) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967029966) (lf 7969741122048971030554) (lf 14967029966) (lf 14967029966)) (lf 125353654517784)) (node (node (lf 47832447000599) (lf 9150548947436481200212) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042021381) (lf 8191029983444245594120) (lf 55531042021381) (lf 55531042021381)) (node (lf 925799) (lf 972886383511928902) (lf 925799) (lf 925799)) (lf 1026915279751708696)) (node (node (lf 2885984291) (lf 1103463281961631756) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 6125012663782550487052) (lf 112713566560397) (lf 112713566560397)) (lf 778303) (lf 8412535038512355262492)) (node (node (lf 130303739125925) (lf 137999849668640) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 7674584206371291693076) (lf 1761367) (lf 1761367)) (lf 3424597) (lf 105565330604086))) (node (node (node (lf 95118293082253) (lf 7896071254737473241142) (lf 95118293082253) (lf 95118293082253)) (node (lf 483373) (lf 1130514569895690302) (lf 483373) (lf 483373)) (node (lf 123709823844560) (lf 104465953177632) (lf 123709823844560) (lf 123709823844560)) (lf 11543830572)) (node (node (lf 10330573015638421454868) (lf 1026938369899003990) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 179227241013314) (lf 7305649318299359805448) (lf 179227241013314) (lf 179227241013314)) (lf 2056437) (lf 102261695397912)) (node (node (lf 125905692565667) (lf 1130488178797658132) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 999876089398689804) (lf 14966972619) (lf 14966972619)) (lf 3178765) (lf 12214255656)) (node (node (lf 12819226791) (lf 1103473179177041956) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 8191327227616722354196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440993) (lf 123157785346106))))) (node (node (node (node (node (lf 548869) (lf 136351925076026) (lf 548869) (lf 548869)) (node (lf 1369155862660481064) (lf 1103489671851704356) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 66526963769431) (lf 891795194289324054) (lf 66526963769431) (lf 66526963769431)) (lf 3424613)) (node (node (lf 6346382602072256233604) (lf 9150449851752004452406) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564735) (lf 1130525565012131902) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 972885277557686304) (lf 15369789603) (lf 15369789603)) (lf 14362402902)) (node (node (lf 6107389979) (lf 1026943867054456922) (lf 6107389979) (lf 6107389979)) (node (lf 15503909063) (lf 7453232278088559411208) (lf 15503909063) (lf 15503909063)) (lf 2023651) (lf 1117004865827602456)) (node (node (lf 125355399856260) (lf 1103473178103300116) (lf 125355399856260) (lf 125355399856260)) (node (lf 184725470322764) (lf 8191093036038052151308) (lf 184725470322764) (lf 184725470322764)) (lf 3195157) (lf 14362001448))) (node (node (node (lf 1335443) (lf 126457528238156) (lf 1335443) (lf 1335443)) (node (lf 3691405347) (lf 1103492970520854566) (lf 3691405347) (lf 3691405347)) (node (lf 15101272277) (lf 8191147084731138834454) (lf 15101272277) (lf 15101272277)) (lf 3506547)) (node (node (lf 11879456905) (lf 1116994970223198266) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 630578716770140168) (lf 35738356162593) (lf 35738356162593)) (node (lf 6912794663) (lf 8191327236412815376420) (lf 6912794663) (lf 6912794663)) (lf 954875280248963148)) (node (node (lf 86322065875085) (lf 1130480481410842632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613961) (lf 7969885227341442498568) (lf 1613961) (lf 1613961)) (lf 8121147479) (lf 131948912394264)) (node (node (lf 26940786663433) (lf 1103478675795738646) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353681) (lf 7969669061156398088212) (lf 132506252353681) (lf 132506252353681)) (lf 3359031) (lf 126450951569448))) (node (node (node (lf 10000343173) (lf 14362165334) (lf 10000343173) (lf 10000343173)) (node (lf 101717107859607) (lf 134702523875376) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 855768595756744730) (lf 1826911) (lf 1826911)) (lf 3473791)) (node (node (lf 10182728842672787832836) (lf 963882476483821644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13624729795) (lf 7010429355525432049672) (lf 13624729795) (lf 13624729795)) (node (lf 7181262891) (lf 7969903258232626429990) (lf 7181262891) (lf 7181262891)) (lf 1035913683047514136)) (node (node (lf 778263) (lf 138001058430984) (lf 778263) (lf 778263)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (lf 25233924184) (lf 117658213859356)) (node (node (lf 1417261) (lf 1130500273828397082) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 891794094777696276) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244363) (lf 837764095804915756))) (node (node (node (lf 145138219294724) (lf 131956697071716) (lf 145138219294724) (lf 145138219294724)) (node (lf 1531963) (lf 134703731900490) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 909817289648668704) (lf 53332287299617) (lf 53332287299617)) (lf 136348502523928)) (node (node (lf 117659959222406) (lf 1026937270387376212) (lf 117659959222406) (lf 117659959222406)) (node (lf 117111747289283) (lf 747672307484590088) (lf 117111747289283) (lf 117111747289283)) (node (lf 202317723467824) (lf 8191327254005001420868) (lf 202317723467824) (lf 202317723467824)) (lf 12885426200)) (node (node (lf 15235063971) (lf 1103473177566429196) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323533) (lf 7674539165976971395084) (lf 130306155323533) (lf 130306155323533)) (lf 3227907) (lf 8265105201110486532124)) (node (node (lf 130303739076749) (lf 16845832224) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 7010510426915794632724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490135) (lf 123157516910646)))) (node (node (node (node (lf 1161964990027153412) (lf 12885639232) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 132504104607919) (lf 1103503965503078436) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 6493992586751244533782) (lf 53332287332377) (lf 53332287332377)) (lf 3441003)) (node (node (lf 1187975) (lf 8486511180285328752694) (lf 1187975) (lf 1187975)) (node (lf 4362592311) (lf 1130514570432561222) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 999917870841004064) (lf 1876069) (lf 1876069)) (lf 15033491552)) (node (node (lf 837755303000948874) (lf 126450951569498) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1630405) (lf 8191120055436793167880) (lf 1630405) (lf 1630405)) (lf 2056403) (lf 1080980466318344216)) (node (node (lf 56628540153895) (lf 1103486372243030036) (lf 56628540153895) (lf 56628540153895)) (node (lf 132505178595533) (lf 8191147079233580695564) (lf 132505178595533) (lf 132505178595533)) (lf 3195173) (lf 15435874344))) (node (node (node (lf 1089541) (lf 117661971955796) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 1103500667102363686) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 972878684648833046) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3424633)) (node (node (lf 1543675923) (lf 8265105220901695832128) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272048) (lf 7453115184498247565320) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 7969786164642314584102) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035944471588290644)) (node (node (lf 120956816408724) (lf 1130485978969063432) (lf 120956816408724) (lf 120956816408724)) (node (lf 1777801) (lf 7969930263337716285448) (lf 1777801) (lf 1777801)) (lf 7986667575) (lf 864776894657396764)) (node (node (lf 58827831877675) (lf 1103486372377247766) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 6125012668180596998164) (lf 6107603027) (lf 6107603027)) (lf 3547567) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 15301640282) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 1103490772168654896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 972862187813208090) (lf 6376087639) (lf 6376087639)) (lf 1105944)) (node (node (lf 85771907383428) (lf 1008918473831350348) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235375299) (lf 6051207670890045292552) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 8191291210914331230250) (lf 16175177901) (lf 16175177901)) (lf 123151745089560)) (node (node (lf 6509830169) (lf 1130511267736879112) (lf 6509830169) (lf 6509830169)) (node (lf 44535388872717) (lf 6124994649384040972300) (lf 44535388872717) (lf 44535388872717)) (lf 2056379) (lf 126454307012636)) (node (node (lf 3020251149) (lf 1130512368456482842) (lf 3020251149) (lf 3020251149)) (node (lf 119311307415701) (lf 6125057704176870785044) (lf 119311307415701) (lf 119311307415701)) (lf 3490125) (lf 9150548925446248644652))) (node (node (node (lf 1400971) (lf 136354877866086) (lf 1400971) (lf 1400971)) (node (lf 34638576050203) (lf 134704671424600) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212121) (lf 101166210138144) (lf 123710025212121) (lf 123710025212121)) (lf 1105960)) (node (node (lf 18143619768329) (lf 1035945568885227606) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369674949) (lf 891787497707929608) (lf 15369674949) (lf 15369674949)) (lf 132506990543024) (lf 737304)) (node (node (lf 12013887651) (lf 1103489670241091596) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 101164465258508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3514795) (lf 8486529180390187106332)) (node (node (lf 1062944631225090188) (lf 134703462531104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976533143) (lf 7969741118750436147220) (lf 122609976533143) (lf 122609976533143)) (lf 3391835) (lf 131953610063926)))) (node (node (node (node (lf 1335429) (lf 12885770304) (lf 1335429) (lf 1335429)) (node (lf 132504104607889) (lf 1130500274633703462) (lf 132504104607889) (lf 132504104607889)) (node (lf 12691900403601495457816) (lf 828753600967917590) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3309935)) (node (node (lf 1695883) (lf 918836585679126586) (lf 1695883) (lf 1695883)) (node (lf 106115691372719) (lf 1130517869235929162) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848296484) (lf 828759099465662500) (lf 195719848296484) (lf 195719848296484)) (lf 1106026)) (node (node (lf 18143888236557) (lf 8486529217773582450784) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027382921) (lf 882806691161735176) (lf 14027382921) (lf 14027382921)) (lf 1728691) (lf 1026938369496236056)) (node (node (lf 127005875298467) (lf 1103503964429336596) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101206733) (lf 8191246158425383026700) (lf 15101206733) (lf 15101206733)) (lf 3408169) (lf 102260621656104))) (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 138001058709546) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 8191237156723686408214) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3539321)) (node (node (lf 12013707411) (lf 1008911876761583680) (lf 12013707411) (lf 12013707411)) (node (lf 12953518256) (lf 5534689829625983565832) (lf 12953518256) (lf 12953518256)) (node (lf 1974503) (lf 909828290939273254) (lf 1974503) (lf 1974503)) (lf 1035951068658057312)) (node (node (lf 270363) (lf 1103472077786349576) (lf 270363) (lf 270363)) (node (lf 1486237360156401730) (lf 5682263784414951669772) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 16577781975) (lf 7822194192156302082076)) (node (node (lf 1342130966965346338) (lf 1130514567211335702) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14295916739) (lf 7305604288900155785236) (lf 14295916739) (lf 14295916739)) (lf 3342661) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 16643981402) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 1103496269726875696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212566) (lf 7969732114849716273178) (lf 15034212566) (lf 15034212566)) (lf 116557292929048)) (node (node (lf 954848892909928580) (lf 9150666036628746534988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 7231799291609604079624) (lf 55531042021443) (lf 55531042021443)) (node (lf 1080994217999302828) (lf 8191327243009885143088) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 954857684640038936)) (node (node (lf 53330676293657) (lf 1103500665089097736) (lf 53330676293657) (lf 53330676293657)) (node (lf 130306155323595) (lf 7969669056758351577100) (lf 130306155323595) (lf 130306155323595)) (lf 2007261) (lf 7822239228152575868956)) (node (node (lf 97318390292621) (lf 1130525562596212762) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 7231862348601457147924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3342673) (lf 8855473077860397006892))) (node (node (node (lf 1206988891270258692) (lf 837769593363054646) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1126004372998013082) (lf 1130511271360757822) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709958095064) (lf 999890383049900064) (lf 123709958095064) (lf 123709958095064)) (lf 123154362794024)) (node (node (lf 48930482233365) (lf 8486511197877514797142) (lf 48930482233365) (lf 48930482233365)) (node (lf 8412670172895966150788) (lf 999873890375434248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 679987) (lf 868376)) (node (node (lf 55528088969251) (lf 1103503963892465676) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448519) (lf 909804095509102604) (lf 14027448519) (lf 14027448519)) (lf 3260681) (lf 11543085096)) (node (node (lf 12819243183) (lf 138002668584992) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571222) (lf 7674728321559367811092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3318163) (lf 116560715481146)))) (node (node (node (node (lf 1597575) (lf 117661435084876) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880016) (lf 1130507971215212582) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136903762043093) (lf 7969741119849947774998) (lf 136903762043093) (lf 136903762043093)) (lf 3482023)) (node (node (lf 927837190414745734) (lf 1008908578226700346) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105565935550638) (lf 1103503968992739416) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369543845) (lf 8191210142822503530532) (lf 15369543845) (lf 15369543845)) (lf 954863185621057590)) (node (node (lf 1946378253) (lf 1117019159479009382) (lf 1946378253) (lf 1946378253)) (node (lf 1712325) (lf 8191210127429340741640) (lf 1712325) (lf 1712325)) (lf 2007253) (lf 136347495645208)) (node (node (lf 1035927981531652230) (lf 1103472078725873686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178579089) (lf 6051207677487115059220) (lf 132505178579089) (lf 132505178579089)) (lf 3309867) (lf 126450683035688))) (node (node (node (lf 2483200005) (lf 14362034262) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957911) (lf 1130512369530224682) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 8191327228716233981974) (lf 15101304989) (lf 15101304989)) (lf 3359103)) (node (node (lf 14161207443) (lf 8855473088855513284672) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 6124985639985762959368) (lf 5033746499) (lf 5033746499)) (node (lf 2040037) (lf 8191210143922015158310) (lf 2040037) (lf 2040037)) (lf 774704900767711256)) (node (node (lf 221207) (lf 1130496974085505032) (lf 221207) (lf 221207)) (node (lf 927853687049044106) (lf 828743704692031500) (lf 927853687049044106) (lf 927853687049044106)) (lf 2039929) (lf 102265050841116)) (node (node (lf 783720904639398026) (lf 137999044313114) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 747678904554356756) (lf 1744981) (lf 1744981)) (lf 3260743) (lf 126455380754476))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (node (lf 136352328261814) (lf 134702926594110) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 747687700647411744) (lf 1843297) (lf 1843297)) (lf 126452897726488)) (node (node (lf 118209782145171) (lf 1117009263874228308) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953868503918561476612) (lf 693629111553441800) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 876647) (lf 936859785516154954) (lf 876647) (lf 876647)) (lf 1035922479140667416)) (node (node (lf 2886000675) (lf 1130484879725854732) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 828747003226963980) (lf 121509793849485) (lf 121509793849485)) (lf 210014640521278) (lf 837755299711893532)) (node (node (lf 130303739125901) (lf 138000118136864) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 7969732111551181389844) (lf 52232775721031) (lf 52232775721031)) (lf 3473749) (lf 112162400469046))) (node (node (node (lf 112711552868493) (lf 8265006136212335362102) (lf 112711552868493) (lf 112711552868493)) (node (lf 483357) (lf 1103496270666399806) (lf 483357) (lf 483357)) (node (lf 1859683) (lf 107764488110112) (lf 1859683) (lf 1859683)) (lf 12214919222)) (node (node (lf 1269787) (lf 1035945569153761366) (lf 1269787) (lf 1269787)) (node (lf 1468229559387742274) (lf 7453223270889304653832) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2007267) (lf 105560230330392)) (node (node (lf 125905692565637) (lf 134700106776596) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 7231862344203410636812) (lf 14966972615) (lf 14966972615)) (lf 3195149) (lf 12482723880)) (node (node (lf 1450033) (lf 1103478676735262756) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 738672804677025814) (lf 1777753) (lf 1777753)) (lf 3490145) (lf 125356808634426))))) (node (node (node (node (node (lf 286739) (lf 112163071557696) (lf 286739) (lf 286739)) (node (lf 1369155863667154988) (lf 1103490771363348516) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53332287348761) (lf 972859988789952534) (lf 53332287348761) (lf 53332287348761)) (lf 3457381)) (node (node (lf 7526974222789667537028) (lf 9150503894947532996662) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738356244535) (lf 1103490773510832196) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 999907975236206624) (lf 15504007363) (lf 15504007363)) (lf 14362435670)) (node (node (lf 102814874558611) (lf 1035951066443415642) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486466157489704943750) (lf 7674593206973476683784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023635) (lf 963886874261880856)) (node (node (lf 1026915284114751620) (lf 1103478675661520916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184725470445649) (lf 828753600296828940) (lf 184725470445649) (lf 184725470445649)) (lf 3227925) (lf 737320))) (node (node (node (lf 1597587) (lf 13691076684) (lf 1597587) (lf 1597587)) (node (lf 3691405331) (lf 1130514568285077542) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930389) (lf 882806692101259286) (lf 136904298930389) (lf 136904298930389)) (lf 3252619)) (node (node (lf 14026940553) (lf 8265060184905422045248) (lf 14026940553) (lf 14026940553)) (node (lf 4362477601) (lf 6051162634893771505672) (lf 4362477601) (lf 4362477601)) (node (lf 15504007367) (lf 828755801064947750) (lf 15504007367) (lf 15504007367)) (lf 963882479503720524)) (node (node (lf 121506572230805) (lf 1103463281693196296) (lf 121506572230805) (lf 121506572230805)) (node (lf 1777873) (lf 8191246156226359771144) (lf 1777873) (lf 1777873)) (lf 8121147447) (lf 136347495776280)) (node (node (lf 26940786647049) (lf 1130500273559961622) (lf 26940786647049) (lf 26940786647049)) (node (lf 8855446076609906966672) (lf 8191029990041315360788) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3522871) (lf 1080990361923141672))) (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841239) (lf 1103486374122078256) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 882790193923620890) (lf 53332690034775) (lf 53332690034775)) (lf 3506559)) (node (node (lf 83418980732527781374738436) (lf 8412679180088710447180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161600707) (lf 7969660047360073564168) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 7969930279830390702118) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116978477548142616)) (node (node (lf 2214830105) (lf 1103486371437723656) (lf 2214830105) (lf 2214830105)) (node (lf 44535388921925) (lf 7674512144379207122956) (lf 44535388921925) (lf 44535388921925)) (lf 16712130745) (lf 10469720092)) (node (node (lf 26941055131685) (lf 134702523695130) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 936830091722489876) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293515) (lf 8265006130714777223212))) (node (node (node (lf 79174032212100) (lf 136354743648356) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228341803) (lf 138002266783818) (lf 4228341803) (lf 4228341803)) (node (lf 1585320401457315920) (lf 936838887815544864) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 10470088732)) (node (node (lf 18143619768341) (lf 1117009263874359380) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295867589) (lf 792708304429383688) (lf 14295867589) (lf 14295867589)) (node (lf 16175177937) (lf 8191327255104513048646) (lf 16175177937) (lf 16175177937)) (lf 13690830872)) (node (node (lf 11476983971) (lf 1103475376589717516) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 7969687071156861091852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3260675) (lf 1008892084881145884)) (node (node (lf 792728653582860428) (lf 134702925594656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881943) (lf 7231871355800711905300) (lf 122610110881943) (lf 122610110881943)) (lf 3178841) (lf 125356540198966)))) (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (node (lf 106114751766673) (lf 1103475378334548006) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 828752501456273430) (lf 66526426865689) (lf 66526426865689)) (lf 3457387)) (node (node (lf 1433745) (lf 8855301948771138011194) (lf 1433745) (lf 1433745)) (node (lf 4228341815) (lf 1130517868967493702) (lf 4228341815) (lf 4228341815)) (node (lf 195719848542276) (lf 828753601907441700) (lf 195719848542276) (lf 195719848542276)) (lf 15301927012)) (node (node (lf 102264984453258) (lf 1080990361923141722) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277897) (lf 828759097586614280) (lf 13356277897) (lf 13356277897)) (lf 2056371) (lf 1117009263874179096)) (node (node (lf 1324087979945549858) (lf 1103489670777962516) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15101206735) (lf 882806691430170636) (lf 15101206735) (lf 15101206735)) (lf 3162407) (lf 868392))) (node (node (node (lf 872488965) (lf 14227816532) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 1103503965637296166) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 999900282413105174) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 1812111379) (lf 8486466149786613104704) (lf 1812111379) (lf 1812111379)) (node (lf 106115624272048) (lf 7674476113383164837896) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175128805) (lf 855785095410728998) (lf 16175128805) (lf 16175128805)) (lf 1117009264881107028)) (node (node (lf 120956816408716) (lf 1130488177992351752) (lf 120956816408716) (lf 120956816408716)) (node (lf 972891882010476680) (lf 8191291192222633558024) (lf 972891882010476680) (lf 972891882010476680)) (lf 16712130791) (lf 1008892084880736284)) (node (node (lf 1342104577746755618) (lf 1130507970141470742) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6107619411) (lf 828747003763834900) (lf 6107619411) (lf 6107619411)) (lf 3178821) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 15435874394) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925142) (lf 1130512369932877872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 7231862351899992031258) (lf 778331) (lf 778331)) (lf 1138712)) (node (node (lf 954848892909928580) (lf 8855446073854818779212) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 6124994647185017716744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 8191237171017337569328) (lf 15906676941) (lf 15906676941)) (lf 11543085080)) (node (node (lf 35736342732825) (lf 1130512367248523272) (lf 35736342732825) (lf 35736342732825)) (node (lf 1495237412451287052) (lf 7231799293808627335180) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2056429) (lf 10469851164)) (node (node (lf 26941055082509) (lf 1130514567479771162) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 6272631656766815633428) (lf 121510330671253) (lf 121510330671253)) (lf 3178833) (lf 1035922479141044268))) (node (node (node (lf 1663115) (lf 16107044970) (lf 1663115) (lf 1663115)) (node (lf 105015911211163) (lf 138003206307928) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212113) (lf 882796790993436704) (lf 123710025212113) (lf 123710025212113)) (lf 105562176487464)) (node (node (lf 48930482233367) (lf 1080981565830021206) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295801989) (lf 909801896485847048) (lf 14295801989) (lf 14295801989)) (lf 974947) (lf 15033171992)) (node (node (lf 15235113123) (lf 1103490769752735756) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 855760899175350284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178761) (lf 1080949679992946716)) (node (node (lf 1062946280693858444) (lf 138001997414432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653068439) (lf 8191102047635353419796) (lf 135804653068439) (lf 135804653068439)) (lf 3440987) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (node (lf 864788446912544912) (lf 134702523793446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987498008) (lf 7231871356900223533078) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3408241)) (node (node (lf 1433735) (lf 1035930175722438714) (lf 1433735) (lf 1433735)) (node (lf 105015911309487) (lf 1103500669518282826) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676963) (lf 7305703376888051138596) (lf 15906676963) (lf 15906676963)) (lf 1138794)) (node (node (lf 2214830107) (lf 1026943867457142880) (lf 2214830107) (lf 2214830107)) (node (lf 1777863) (lf 972878683709308936) (lf 1777863) (lf 1777863)) (lf 9224480056518695862450) (lf 1080981565829988376)) (node (node (lf 819750800901554310) (lf 1130488178931875862) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174948557) (lf 7969903243938975268876) (lf 16174948557) (lf 16174948557)) (lf 3162411) (lf 1035930175722176552))) (node (node (node (lf 1409392645) (lf 14227947604) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 1130507971483648042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 8191246163922941165590) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3187075)) (node (node (lf 14161191059) (lf 9150593972437638709312) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 5682263782215928414216) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 936849888703545382) (lf 2040039) (lf 2040039)) (lf 136348502524010)) (node (node (lf 270359) (lf 1130493675550572552) (lf 270359) (lf 270359)) (node (lf 1486246156249423938) (lf 666609712812425228) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 16577781943) (lf 8264916049926136627228)) (node (node (lf 102816082665643) (lf 1103496267982045206) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 7674539170375017906196) (lf 14295916691) (lf 14295916691)) (lf 3162439) (lf 11543461932))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 136902151184567) (lf 1130517867491098672) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212558) (lf 828753601236353050) (lf 15034212558) (lf 15034212558)) (lf 117656804573208)) (node (node (lf 116558702747780) (lf 8265105231896812109908) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 7305586267904576503816) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584178279) (lf 909834889216999492) (lf 7584178279) (lf 7584178279)) (lf 963864884028997656)) (node (node (lf 1335331) (lf 1130522262853320712) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 8191029985643268849676) (lf 114912724082829) (lf 114912724082829)) (lf 1941725) (lf 7896026204447548293148)) (node (node (lf 130304007577771) (lf 134701180551200) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002017000365523092) (lf 7305649324896429572116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375445) (lf 1080958476085968940))) (node (node (node (lf 1207006483456303108) (lf 9150422830154240180278) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1126002723126591642) (lf 1103490773108179006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958095056) (lf 999892582073188384) (lf 123709958095056) (lf 123709958095056)) (lf 126452897726504)) (node (node (lf 48929945329673) (lf 8855446079352376918102) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 828752500516749320) (lf 1630279) (lf 1630279)) (lf 1666396739890462770) (lf 16107044888)) (node (node (lf 55528357437477) (lf 1103464382010146836) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966989007) (lf 936825693675978764) (lf 14966989007) (lf 14966989007)) (lf 3293449) (lf 1035922479140667432)) (node (node (lf 11745452199) (lf 134704670638112) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 7674755343157132083220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375457) (lf 117660227125306)))) (node (node (node (node (lf 1204363) (lf 13690945612) (lf 1204363) (lf 1204363)) (node (lf 1080969475564863632) (lf 1103489671985922086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272279) (lf 8191102048734865047574) (lf 15101272279) (lf 15101272279)) (lf 3359091)) (node (node (lf 9731940489) (lf 1035930175990972474) (lf 9731940489) (lf 9731940489)) (node (lf 105015844192430) (lf 1130525566756962392) (lf 105015844192430) (lf 105015844192430)) (node (lf 9003074083391570215076) (lf 7969876235535350530084) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 963870384875814966)) (node (node (lf 18143888187405) (lf 9150666050922397696102) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027366537) (lf 7453367386077380771848) (lf 14027366537) (lf 14027366537)) (lf 2023543) (lf 1026943867054456856)) (node (node (lf 8486322024707295297670) (lf 1103473178237517846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079633) (lf 6124994653782087483412) (lf 16175079633) (lf 16175079633)) (lf 3178801) (lf 7114276904))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091751) (lf 1130514568553513002) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 738675003700281370) (lf 14832804045) (lf 14832804045)) (lf 3383707)) (node (node (lf 14161240211) (lf 1080969471202246720) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 6272559592575707807752) (lf 13624713411) (lf 13624713411)) (node (lf 2040049) (lf 7969876236634862157862) (lf 2040049) (lf 2040049)) (lf 10469212184)) (node (node (lf 516123) (lf 1103478674856214536) (lf 516123) (lf 516123)) (node (lf 113263389532298) (lf 7010429357724455305228) (lf 113263389532298) (lf 113263389532298)) (lf 206716307161176) (lf 105563585773596)) (node (node (lf 837765199746654346) (lf 1130493676758532122) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972369429) (lf 101165002129428) (lf 48933972369429) (lf 48933972369429)) (lf 3293511) (lf 11543593004))) (node (node (node (lf 1630343) (lf 136354475212896) (lf 1630343) (lf 1630343)) (node (lf 16644513974) (lf 134703329247300) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018385) (lf 792723697592205344) (lf 53332690018385) (lf 53332690018385)) (lf 9060565016)) (node (node (lf 100065692762246) (lf 8412724220483030745172) (lf 100065692762246) (lf 100065692762246)) (node (lf 11953940561512599404548) (lf 6051225685288554807304) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 201218144944230) (lf 972888582535184458) (lf 201218144944230) (lf 201218144944230)) (lf 1116987273641295896)) (node (node (lf 11208532131) (lf 1130488178260787212) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871693) (lf 7010456379322219577356) (lf 130305886871693) (lf 130305886871693)) (lf 3162371) (lf 8265006121918684200988)) (node (node (lf 97318390243469) (lf 134701985955872) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 8191093040436098662420) (lf 52232775720983) (lf 52232775720983)) (lf 3490133) (lf 116560447045686))) (node (node (node (lf 95118293049477) (lf 8486367065097252634678) (lf 95118293049477) (lf 95118293049477)) (node (lf 532525) (lf 1130517868430622782) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 108863999754272) (lf 6913040483) (lf 6913040483)) (lf 12483354682)) (node (node (lf 6107144219) (lf 8855473100950141190230) (lf 6107144219) (lf 6107144219)) (node (lf 179227241136199) (lf 7969732104954111623176) (lf 179227241136199) (lf 179227241136199)) (lf 2007251) (lf 1080969471201902616)) (node (node (lf 94569074278532) (lf 137998641659924) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 7453223273088327909388) (lf 1712209) (lf 1712209)) (lf 3244301) (lf 12885426216)) (node (node (lf 62125695672361) (lf 1130500274499485732) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 747680004065984534) (lf 53332287348821) (lf 53332287348821)) (lf 3514795) (lf 126456320278586))))) (node (node (node (node (node (lf 548883) (lf 116561118134336) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 1103496268921569316) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 999881586956828694) (lf 66526426882073) (lf 66526426882073)) (lf 3506533)) (node (node (lf 7527046280383705464964) (lf 8265105215404137693238) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362592315) (lf 1103496271069052996) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 972888576092618784) (lf 15504007331) (lf 15504007331)) (lf 1106010)) (node (node (lf 85772310036618) (lf 1080987063388209242) (lf 85772310036618) (lf 85772310036618)) (node (lf 14027382981) (lf 7969741112153366380552) (lf 14027382981) (lf 14027382981)) (lf 2023603) (lf 1008922871206674456)) (node (node (lf 125355869642884) (lf 134702523645972) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448525) (lf 7969741114352389636108) (lf 14027448525) (lf 14027448525)) (lf 3277077) (lf 15033172008))) (node (node (node (lf 1597603) (lf 131955086458956) (lf 1597603) (lf 1597603)) (node (lf 12550856883) (lf 1103496269055787046) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 891813891356016662) (lf 16711885013) (lf 16711885013)) (lf 3375481)) (node (node (lf 14027202705) (lf 918839884214009920) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047604256) (lf 6124949611188743929864) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007335) (lf 828759099599880230) (lf 15504007335) (lf 15504007335)) (lf 963886877550231636)) (node (node (lf 121506572181645) (lf 1130484879457419272) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564335753) (lf 7674755336560062316552) (lf 14564335753) (lf 14564335753)) (lf 974935) (lf 1117024657037197336)) (node (node (lf 1333088032240467976) (lf 134702523662358) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728595) (lf 693635708623208468) (lf 1728595) (lf 1728595)) (lf 3350935) (lf 131948912394280))) (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (node (lf 105015642742935) (lf 1130507971886301232) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 891797393312579610) (lf 6510338139) (lf 6510338139)) (lf 3539327)) (node (node (lf 117108525670547) (lf 963882477557563468) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 8191020976244990836744) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 8191291208715307974694) (lf 16175177957) (lf 16175177957)) (lf 327704)) (node (node (lf 4362346525) (lf 1130507969201946632) (lf 4362346525) (lf 4362346525)) (node (lf 44535388921869) (lf 7969660049559096819724) (lf 44535388921869) (lf 44535388921869)) (lf 16711884985) (lf 123155772080156)) (node (node (lf 26941055131661) (lf 138001058578458) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 972858889278324756) (lf 119311307530389) (lf 119311307530389)) (lf 3342667) (lf 8265096202707324796972))) (node (node (node (lf 1155211) (lf 15435907174) (lf 1155211) (lf 1155211)) (node (lf 4228341787) (lf 134704134553680) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401457315872) (lf 972867685371379744) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 918820094950866972)) (node (node (lf 13745439023113) (lf 9150666041026793046100) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369609413) (lf 101164196823048) (lf 15369609413) (lf 15369609413)) (node (lf 16175177905) (lf 8191327257303536304202) (lf 16175177905) (lf 16175177905)) (lf 14227767320)) (node (node (lf 12013854883) (lf 1103478675124649996) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 738667307118886924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3318163) (lf 8486511165991677591580)) (node (node (lf 1062946280693907620) (lf 138001460477984) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441649815) (lf 7305658332095684329492) (lf 119311441649815) (lf 119311441649815)) (lf 3277145) (lf 126456051843126)))) (node (node (node (node (lf 1138821) (lf 125357211287616) (lf 1138821) (lf 1138821)) (node (lf 132504104607917) (lf 1130496976098770982) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 7969732112650693017622) (lf 66526963769369) (lf 66526963769369)) (lf 3506539)) (node (node (lf 1695889) (lf 9150449853951027707962) (lf 1695889) (lf 1695889)) (node (lf 106115691405495) (lf 1103500669249847366) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542244) (lf 7305658340891777351716) (lf 195719848542244) (lf 195719848542244)) (lf 15436144742)) (node (node (lf 1286173) (lf 131948912394330) (lf 1286173) (lf 1286173)) (node (lf 14564335815) (lf 7305703361494888349704) (lf 14564335815) (lf 14564335815)) (lf 1859795) (lf 117653784674328)) (node (node (lf 1324114368224616482) (lf 1103496267847827476) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 16174948559) (lf 909828289194442764) (lf 16174948559) (lf 16174948559)) (lf 3227943) (lf 16107044904))) (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (node (lf 12550824083) (lf 1103478677137915946) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 7453367393773962166294) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473785)) (node (node (lf 10134659219) (lf 8855401031261475225664) (lf 10134659219) (lf 10134659219)) (node (lf 12953567416) (lf 7969624018563054534664) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 882806693175001126) (lf 1892581) (lf 1892581)) (lf 117656804606038)) (node (node (lf 990878240020267148) (lf 134699301470216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 8191327221019652587528) (lf 1663051) (lf 1663051)) (lf 16712130775) (lf 94568469331996)) (node (node (lf 1342130966025822242) (lf 1103489670912180246) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 6107586579) (lf 7010456383720266088468) (lf 6107586579) (lf 6107586579)) (lf 3195205) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 868442) (lf 11074183301) (lf 11074183301)) (node (lf 9076626847213796245654) (lf 1103492971191943216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162959) (lf 7453223280784909303834) (lf 123710025162959) (lf 123710025162959)) (lf 100064618266648)) (node (node (lf 116558702747794) (lf 1080976068272013388) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 6493929528659879837704) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 8191246178216592326704) (lf 15906676909) (lf 15906676909)) (lf 837764092583575576)) (node (node (lf 53328528777241) (lf 1130514566271811592) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082885) (lf 7453160222693544607756) (lf 114912724082885) (lf 114912724082885)) (lf 2056413) (lf 131951865233436)) (node (node (lf 3020201997) (lf 1130517866014703642) (lf 3020201997) (lf 3020201997)) (node (lf 9003002018649834406084) (lf 6493992585651732906004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211601) (lf 94565114265644))) (node (node (node (lf 1155085) (lf 16643981418) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078634) (lf 134705074077790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179345) (lf 909818389160312864) (lf 123710025179345) (lf 123710025179345)) (lf 116557292929064)) (node (node (lf 48929945346057) (lf 1117010363385856086) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377247941) (lf 936823494652723208) (lf 125908377247941) (lf 125908377247941)) (lf 974931) (lf 15301640216)) (node (node (lf 8338730055520019054755) (lf 1103492968776024076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 882782497342226444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211529) (lf 1116978477548781596)) (node (node (lf 11879702699) (lf 138002265882656) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571270) (lf 972878684514615316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473755) (lf 105565599039546)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (node (lf 1080969475564880044) (lf 138001058676774) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709622509781) (lf 7305658333195195957270) (lf 123709622509781) (lf 123709622509781)) (lf 3441009)) (node (node (lf 1695879) (lf 102261695660090) (lf 1695879) (lf 1695879)) (node (lf 105565935583414) (lf 1130525565817438282) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789605) (lf 7969786163542802956324) (lf 15369789605) (lf 15369789605)) (lf 16107233392)) (node (node (lf 15944730714125) (lf 9150666049822886068324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630345) (lf 999900281473581064) (lf 1630345) (lf 1630345)) (lf 2040053) (lf 1117010363385823256)) (node (node (lf 1035923583015338118) (lf 134700240994326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353741) (lf 8191327223218675843084) (lf 132506252353741) (lf 132506252353741)) (lf 3195179) (lf 1008911876090232872))) (node (node (node (lf 2483134469) (lf 131955623329876) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578646) (lf 1103489672254357546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 7674755344256643710998) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 10403111059) (lf 1026926275271098432) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 666607513789169672) (lf 4765294659) (lf 4765294659)) (node (lf 16712081637) (lf 972878685722574886) (lf 16712081637) (lf 16712081637)) (lf 136348770959466)) (node (node (lf 516129) (lf 1103473177297993736) (lf 516129) (lf 516129)) (node (lf 113813212455107) (lf 6051198665889813790732) (lf 113813212455107) (lf 113813212455107)) (lf 16577650871) (lf 8412490002516081475612)) (node (node (lf 102815948431523) (lf 1103500666028621846) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 7969687075554907602964) (lf 14430134467) (lf 14430134467)) (lf 3211591) (lf 123156845821996))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (node (lf 12886417590) (lf 1103500667773452336) (lf 12886417590) (lf 12886417590)) (node (lf 123160269340878) (lf 7231871359099246788634) (lf 123160269340878) (lf 123160269340878)) (lf 125353386082328)) (node (node (lf 1237015) (lf 8855401042256591503444) (lf 1237015) (lf 1237015)) (node (lf 55530505150469) (lf 7969669054559328321544) (lf 55530505150469) (lf 55530505150469)) (node (lf 925803) (lf 936856486981271620) (lf 925803) (lf 925803)) (lf 1008900880973791256)) (node (node (lf 2617548835) (lf 1130525561388253192) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 6051225687487578062860) (lf 121509793849541) (lf 121509793849541)) (lf 137455329968348) (lf 8264961085922410414108)) (node (node (lf 95119232770189) (lf 134701314785312) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 7453223277486374420500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3391829) (lf 102266795671606))) (node (node (node (lf 1207006484530044932) (lf 7822284278442500816950) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 532539) (lf 1130512370872401982) (lf 532539) (lf 532539)) (node (lf 123709958062288) (lf 101166881308704) (lf 123709958062288) (lf 123709958062288)) (lf 131950455947304)) (node (node (lf 48930482233353) (lf 9150593984532266614870) (lf 48930482233353) (lf 48930482233353)) (node (lf 179226167271490) (lf 7231862342004387381256) (lf 179226167271490) (lf 179226167271490)) (lf 2023669) (lf 16643981336)) (node (node (lf 88255274378863047984037892) (lf 1130485979774369812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 972854491231813644) (lf 13893198023) (lf 13893198023)) (lf 3326217) (lf 94565113888808)) (node (node (lf 12819226795) (lf 138003608223776) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061472918) (lf 7969930269934786052116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408225) (lf 12482986042)))) (node (node (node (node (lf 1335435) (lf 123158993305676) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1103490771497566246) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 7305703369191469744150) (lf 136904298930391) (lf 136904298930391)) (lf 3391859)) (node (node (lf 11879456909) (lf 8855473085556978401338) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 5460866824533992112136) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8191237164420267802660) (lf 1892455) (lf 1892455)) (lf 1008906381149601846)) (node (node (lf 2214830101) (lf 1117024657037197418) (lf 2214830101) (lf 2214830101)) (node (lf 1777861) (lf 7674728314962298044424) (lf 1777861) (lf 1777861)) (lf 991351) (lf 1080987063388209176)) (node (node (lf 26940786663461) (lf 1130494776001740822) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206673) (lf 6493929535256949604372) (lf 15101206673) (lf 15101206673)) (lf 3244337) (lf 131948912263208))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091735) (lf 1130517867088445482) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 747682203089240090) (lf 14832803997) (lf 14832803997)) (lf 3408255)) (node (node (lf 1220629) (lf 8412670172889455689804) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 6493920521460625080328) (lf 14161584323) (lf 14161584323)) (node (lf 136355549855972) (lf 8191237165519779430438) (lf 136355549855972) (lf 136355549855972)) (lf 819740897712504856)) (node (node (lf 778267) (lf 1130500272620437512) (lf 778267) (lf 778267)) (node (lf 112163810721930) (lf 7231790286609372577804) (lf 112163810721930) (lf 112163810721930)) (lf 25233924214) (lf 112160655638556)) (node (node (lf 837764100167843978) (lf 1130494776270176282) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972254741) (lf 855765297221861396) (lf 48933972254741) (lf 48933972254741)) (lf 3342663) (lf 131952938975276))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (node (lf 136352328261814) (lf 134703463465030) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 101166075904032) (lf 53332690018337) (lf 53332690018337)) (lf 9329000472)) (node (node (lf 117657878806662) (lf 8855446078252865290324) (lf 117657878806662) (lf 117657878806662)) (node (lf 11953940565910645915652) (lf 7231817306008113594376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 8191246189211708604484) (lf 1974385) (lf 1974385)) (lf 12214255640)) (node (node (lf 11476967587) (lf 137998104789004) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 7231817308207136849932) (lf 114912724033677) (lf 114912724033677)) (lf 3187075) (lf 9150449837458353291292)) (node (node (lf 130304007577765) (lf 138000520839200) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 6494001592850987663380) (lf 48934106488855) (lf 48934106488855)) (lf 3359063) (lf 117659958689846))) (node (node (node (lf 112711552835717) (lf 864791191127326774) (lf 112711552835717) (lf 112711552835717)) (node (lf 532509) (lf 1103500668712976446) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 111063023042592) (lf 7181475939) (lf 7181475939)) (lf 12886007872)) (node (node (lf 50029725442067) (lf 1117010363385987158) (lf 50029725442067) (lf 50029725442067)) (node (lf 14430036163) (lf 828753600028393480) (lf 14430036163) (lf 14430036163)) (lf 2007219) (lf 1116998268757737496)) (node (node (lf 125355869642914) (lf 1103472078591655956) (lf 125355869642914) (lf 125355869642914)) (node (lf 62128917192781) (lf 7674584201973245181964) (lf 62128917192781) (lf 62128917192781)) (lf 3293453) (lf 13690830888)) (node (node (lf 62126769446953) (lf 134702523777060) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 101165136347158) (lf 66526426882133) (lf 66526426882133)) (lf 3375461) (lf 12483117114))))))
set_option maxRecDepth 524288 in
private def p23865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be62a586f88ae315c444dc54b0b3707cc14c457193a236cc4bc878d0a9e13e428589c9113615c44df89b3034202bc4de804f01a2032c1e7810f093605fc0c181c303ba07440aa895d138200b40d780730aff166c2f9857e8ae306240f88db70ae2018407789c70486265244dc9d10a9e152c05389cf137611e4231889b050e22ca2b8c5710c4a17440f8821b09be13a44e7838508c626ea6dbc02d006225744de8d99813e077410a46fb80ce027c0ee8d988df31be414386fa9b6736cc49686f3137603cc19589d09b6b05940fa81c09b671bcc07889ba8bd700440208131021506263f485eb051a06226d8c55913a5356e1d5840d1ab518660f886188c8f17e423345eb8a961ffa0c4c54b0ffe06243f445a58c7e08d631c85ea831306244378235109e14a42a785a50b56191c2ad84430896111c4218859083e11ca11ac2210a521e3411a818b0b4712d443341898a5208843c6854f0a121404427853f0c4e18f42d1863b046a355c0c4818b0886111c433885909560c4423a4d9b88ce17e42a0462b8c5a18aa6bac9c91ade26b26b5cd6f138d175e31c85d6936726fc4e4850d0a02152c4ca8253046626cc4394d198552271a4d9c28d050e21fa4bec5270892156a4adc0eb01ce25f24a5c63d0c76355a3bac7750ee524d64e084c313991dd60fd8d8d0eea285c0d1894303f61424280854d065213ac534831709c212ac6cd477583f61dd44cf47d38162359a3e7c7cf0fa6256c088895c8fa7047408989788f9f25f44dd811712bd1dde02c8d748eeb07ec3ba87771ace00940348d6f0f7a06246bd85090a0215344d084c309ae136c3e1837706820dc425584eb0fa51f0e4f7813513651dde02b8777002235d46d4477780ae36a411f8d6b00c91dd66bd854b0eea1f3c3bb87c3034624d4081844d127624b40ad8d67035e008c0088025015202c42cc81811a32249c312849b129e158c4a582b9007a002a3bac1891af6142428089a109861dd46d48d67004600440be89351b6136a66d48995026626623bacd7b1342130c0c485090a02152c11f8d6f053a02646d9813f026627dc498845907d6068c3ba4db383121424280892d139a068c1bb877589561dd24d0c9db026604d44e08d6f134136c63ba849f0956135c1bb89188b2b18d42ca4daf82b6128c0c8458f8c4a163a49ac19f034624d26d6c6250ae1267e6c6899f1ade26fc6d5c13313b1267e6c6899f026a27626d4c135027626ea545ca2509462a2a2bdc6370af5369e4df89cd09460ddc4e54da58b2a040c0d94d998096020a6bcca93027e2902691c6370b2d2a4e1bd8d9e923328946918da28b23152c26b889c8abf157c2da82f88b1b0dc46bc45678b1a16442af85670ada16f46cc80628b3b18942dc42038a962a4c2708919121a227c0d582030b3a157c2c68da3020626fa549ca29151a368c2c885670b7a0be417e82bb07b22a4c1bc84589b47056c0c74d7980ce35e26b8c54b031a35c40aa8a311b4307dc0e04d9f87d611626ceca5106ee29326b7c0691add366e3e984db0fa922f60218064917722f426d88ba9b1705746c545a18ace16826ccc00305f136360fc854b1b19365e26d87ba934b270c09d89a49b2b270409d89a09b2707e402d823d03291dd63bb84db0ee936462a582a9047a0a5a6c7c231053e34826c6c29d053208f41594d7d9afa16326c5c4af030534861008d210319362631a858c9b0f15342a581e903da01ac0fb8d8582be07026c1c6350b6935a62a58d688213152c03481089adb1434280805900b6093c6b64d81813a01926bfc0af01b935f631a856c8b0718dc2c14d7b8a96061e03581869af30d5419e4d1780da345a6bbc5670b21182631c86089aeb08fc06e4d6f8a9635ba0c3c1f7037905fe0bf8013030d35ce0348d6e9ae3056c0c64d6f816e04326b6c54b012a0a726b5c54b011a0a7230cc15d032915a62b486189ad3023405182b30531359e2a58d6580d204326b1c51f0a7d3586313853e9abf146c172843d079d357628d841b0a9105a60b381690a29356e1e1856b8bba15042b586309ab3053c2334d578a3e156a6aac5310a2e09542a44d538a3e15026a8cd1b0051353e2ec83c29a9b14a42ad4d4b8c7a168a6a4c3ad0861351e1d583c2846f036411b46218c4213d26a2c39b09d5176631685d88b1315ac2c44d438baa17a631e85e89a8317a431e86269a7f17542efc63d0bbd34f6109820b013534ee0118025091134e629584051a6f03641f14d3583ea06ea699c2db001616b431a855c9a6314f4697c4650bf318ac31685f89a5b0ea41e0416182c2057c13a4d2b80ae34a60518064867302cc06542c385860ce21bbc06d06ee0b0c1a04d27815e032a692c0cb0046060a691c2031a43163431a859c84eb152c13a4d1f87d6114268ec093012e00a268dc16102c6145268cc06d12ae345e1bc83409a2b10e41b54d1380ae0192688c0af0199343e21c836e87ef16d431a85cc867301b41bb833887e30fdc28283f09a1b11b42ab4d0980da0af46844d0b86ea1152684c34f06e20ce2683c525081e1502682c4d11a07142c27e8d018882155a67fc53f091e33f631486018c72180267dc50b09fa134467cc4390aad33de198843499eb0e341cf809a99e718f431d4cf1817a041a677c5250a8133b61d983b5005106760b281f5033933ae22283ad085d) (q (ReplayFast.packedGroup 6 0x152c52a85cd040629346ce837304d2370c518426983ee372a101cd8d14261424280854d0a960bd425184ab121622543cd81a1040606a426181ab14a21f342c681e8840728c40fb89fc827f0df42dc81b10a9a13ac101813f09c21e7c0d9c1a3133d04fe0d985b90406363413480fb027e26945498a5884070df42dc854d09d606cc0d885cd0406274409e87a2840717042e6837d0b72153427581b10f2a04f409d820307ed17062e6837d0b72153427581b303621e944e885c10f4729dc51a84e106ee1e8a2e0c9d106fa16e42a684eb036606c43d3837b0b811e9e2a58a3b09c209ac44c47a58b9a0df42dc854d09d606c43ca837b07ed1e56284850109561e922e6c5b9027a291a101cd9f135906ce1be85b903621424280854d05ea13ac0d98d8d09561e943ca8a130946135c48541b386fa16e42a684eb036606c43d389d10b9a0fdc22c845509c21e941ec845b04051e9e1be85b90a9a13ac17a81b10a121404255813d148e1e96270879483670df42dc81b10a9a06cc4e88d8d09d6173409e83f7146a0de427087a394f2130c48745cd8a96346444b84d7113106ce17a837d0b7206c407d85090a02153427584ab027a04fc3ca84e1148e284c52c85cd09460de448584c303651e5648784db1219173604c8a1313fa173425181a10acd1d6e27083828c770264049854b038206f40aa81c31a41173604c854b053a08c40498a1313fa06846b845c18ab2152c5488a4106ee09ac6e28a968b7316440f9854b05320aa409989e28b2304f42c845b58c6e170219ec06d0679165e108809a87ef04f409f8a82836306c46e680fb07ee2a4c6d443f7826627b2134c37d0a9a13ac28485011442293425581a309c209a20d8c13d03620fdc6c685918266279a2bcc06100060bda1fbc1b105ea1424280854b095604cc08189df13b2128c0d18794836304f40d881f101f6152c0998da913ce091c14e42b5883a11e2101c49f040506c609e83f7026606c44f789e703e627ca0d8c1b11b9a0ad407e8103026616d431a857901f6153c2a5832f1ba2377c037802d00ea0cc4096875a856b0bd422c83d91bba0ad415d84a115160bf2250c06d06810fde1fb84a31b550fde0d88dcd08b20f6422a845b05ea140428484ab02061644101c2fd07ee0e120d8c13d1b9a1424280854d06ea0dec0d88a77151a080c52684eb1b1a138451084ab034609a63d284db0f4d080e04c854b027a37341bd8a61036304f46e6837b06ea1424280854d036229f41018a5509d6363451484ab0946068c3d184d70f49080e04c854b027a37341ba81b114fa0a641548a68836304f46e6837906ea15342a58891036213ac1018d8d14f2291c26184e104d22282101cdcd06ea15340d884eb11220de41bd80fb0a1214042a584ab0366130c081889f09b222820d9ca51144a2a2c0d18202836304f46e6837912be06c453c8d9114c906c6519895f027a3734448808f0132025c221854b0576130c0d8889d0942136445084bd032e228c0aa8d570366369431d85990c6a18f431285cd0c4e16e41c2853d08060bda0d8c49f1b9e12cc2db82190c6e070c2cb81b0946709a4448495f827a373444883790132152c081895f14f20a641548a6492bf3734280837b0a1212ac09e80990a96130c44e84a31ba9224609e889112be27446c68a3492bf37341ba854d112213ac1bd85090a0212ac081889f0946375c509489f8a96164444f4891827a22444e88a331469224609e8dcd06f20dec1ba80990126142428084ab020628f4448895f1b6226824afc13312bd22462a7854d00de0d1c1b58890947b152c51e8a8b14f206f42c88299041e227a448c54b1126136c4484a8d86ea0dec5464dd185ea1424280854b095627bc4ec84c31ba1377e4ed8db112bd377622c83d905ed376e0d280629bb30dd422c4dd78a9a152c1be84e109d6136c4504dd1894622726d8c1ef1b61373609f8dd093e737344f94a6194ee0a641548a609bab286c6ea82989b9b01b41b880a71b9a0d026eac2a9142d374e01680769ba304cc4fb4dcf85760be26e5c54b00d6070400c854d0a9601ac0de81c10136057c6e54dcd8036026a6e5c0a103d928ce6c88a329b9324d40c44dc79b5a17426e2c4c3112d370e2618269112d21ce0c584db10e518e601880628c3f18e430f84f49b8313a410d4dbf806601826dec461070936ee27482189b73152c6c2c1f3053927f62a589fd146201ac6c24db780b20f9406f45b18c4a16c26dac15f03d136ce05787768b7f169c2df4db180ce152c0e981bc9a53012c0eb815f02f93466518826b148d27460358570938f0aa412949b3847a0ac24cac53b04b925e6039806112ef36b42be495b875a1114218461980b618623b6c3ab07811c8e6b380b102611be60f781c08ae3152c6da4189828a1bcc6b380b11ade256c4bb80f1133105160c4878d0ae2270c4dd8145125a068c4e389bf047a090c4e482b1132a03ac37c4145937615c44e18db312f2153c2a68057008601946c080a5025a273c27584e10e4605143b645719b6625e42b888b380ae010c6944571925a15c468c88b3132a26ec07586f2916727246d9897900b202bc06f86f3137603dc4e883e51b6115c60c48571113622cc4d9850d0a02092c4dec54704c126ce0c48243138d22ce44d88b3132a03ac4dd495d8ba6169c2c048b39392) (ReplayFast.packedGroup 6 0x277e040813093b714dc1fc49d987620f4a4e9c4490806119a4e8c2eb07ad273e30284c4939b0ec41e849cb85de12724e4c3fb08e110ce22384329387353c2f649c18b5e173a4dfc6290a8126ee167848c890703241ea44818906120401449b988120f0c05f81308b2f08242cb49ad884611c24d2c20f0561268610784ea933f057c0dd49998c56182a4afc1fb0561255e4ad89558bda253e3158540929b11fc2624435875610d24a3c1f704da0a724a1c04d010924fe19e84a1057a343a49dc04f030524d62bd85b685f30be4498c1b300c524b608e8072925714640c14927887604c2491c03305f206cc030491980820212487c4d106d9243601c834b00ed242e24485149187146c2ab48bd80ce04ba45dc43f0aad22c62b88128914b110404342c5858e0b1428a48a388720d92450c0a71b81227e1bd813e913b00b41a5889b80c225dc03a48998992155a44bc299112b0a6c448c22704e918f626581ea86e707cc1b9463788320ec46af463588c60e02316c2b705ed18961a5807489cb13942ab41278142049c1b080848c47145c2ab40c5877e03120f1c1e30aad18860228d128c3b0adc17c461b81420d7c04342c1858200a215fc2c1057e1452309c0431a250a8e068843f025909460e182a28493092428382508c23013c692460d809e05f2301c059117917f631686208bc318b42f045ab8c5a180a2b1c6250ac5161631285848abb18d42ae45a98b5616a22fdc5fd0bf517c62fe85f08bc717f42f145dd8bfa17722e5c5fd0b95181630d860c8b93186c2e445d38c3618122b2c63d0ac9169e2d385d28b67169c2d945f38be6184a2f3c6110bcd158631b85608b5f18dc2d7458b8c6e162a27ac62309e9159630e84f48017159400545638ac6002a2b0c561001515762ae800a911b14bc6ae488180d634d219cc04f0671021e0338086832b016c0ca433b80da0cea19fc06d067d066602d8198832f016c0cb419b80b6066a0e0c06b038106ee03581ba837b01ac0de41bf80d606fa138c54b04e10f4628d83d081bb016406e40e380b2038a042c0670109020e033808281c3016407040df80b2037a24ec51909390f5e28d83d687a7146c1e943cf8a360f3a1eac51b07a9152628b854884e7152c139426f8a9609ba3e9c06919e1041e0348106821701a40854065865e019237cc06b0df1067602d819c821b04344ab47cf821a25523e6c10d129d1f0e086894c8f4f043449f47a5821a24ea3d1c10d12611e7e086892a8f3b0434493479b821a248a31dc10d125917ae02c8d7e860b13440f342a3854608020c4c04100b2360209fc05d06090196081850d0a0201946b7863a80cb040c2f58d6d0f36028c09f806b00ca1be209fc79b020617ac6b6813f0312153c09680a3117a1f3c3a6413f820635b409f4189831204cc26189da8b8f169c2e3479b8f2a17ae08181f30a960aa414c45cd872a0d922c6c1cd006e01ca081c103021a17342c681028b9b251c3e985eb00ae153c6c085cc8df3152c37c4795821a250a2f5c04300d2153c2a585ea8b9b04c408445c18046359a081c10313a2062409e85cd0b811e4e0ae81828b8304f453c810313a228d4261810d128e279c2a7854d14fa0cac1918a8108f20d945398463068a232a2c8c30307e9040e2c881031392270c15889bb05461e4c3ca89c31392143428485010a9a13ac4e784e1117617042558a9304a51e4e081859113920ac44e189bb0546043449683290f251e56086832912591e4e4e989bb021a24b402b89cd028a153c2a689cf08ea11844588331114a04fc1b545cd821a0ca44a345c18a96223414688808ae3010402b8d8087ef0114695410387ee0434081892c87ef04f408689470207040c035854b03de06c40e04373814e0dd404d41b1814606c21a0c3e1118506c600c806580260192081c5090a02152c0c4813d02760fdc53c8a1b146a26b454984c3095629dc0d884a302062272134c32908f1062649a8144827f01046c0410d8a96170408681f9053a091c09f81891b521e4c1bc8268831304346c685c0827f1704086854b03f20a7412389d1031104362a5837300da04fc086802506820de43c9413f86e601b42e685c1027e152c4df89c30f2a27040fb8299053a070414f8231004e15c41a047958b9a04fc4e189bf03460dcc1bb89cb065e369c2b38da286e717042a5837300d204340118da106e635bc0c445878c22161a0c4c13f0312268426187c28f2735bc3c98135028627da3c9c999027226e21b9c5cd0b8204fc2a589bf1386068c1b9806b1af607dc0e081c305320a740aa8d8e8c77226c6dc82a9049d17362e0813f0a1a14042a581f305320a741548d6b049d170609f85c11aea04d44f342038406018a2e0c5c10b1b35bc2c645c1827e04dc4dd45b9873a11e22c6c141026e2662134c54f0a9609a21b9c13f1b9109a60348109021a005c058809b013e04c2101c2f70367360c2b641b19436142428084ab14ee128c485413f8b7206c410185911b1a04fc0d985090a02152c3c9879d09b606ac26184d70f3624641bb84aa827f16e42c88d8d040604fc0d880fb0a1214041b9858d04d2283c0d1879d09b61e6c2558d791b29163609f82030b220dcc1ba8dcc8ae3068c31d4373947e07dc2a5829d04620a6414f8a3f00d615c46bd81c11452070c0aa81a31a41080e09f85b90362))) (q (ReplayFast.packedGroup 6 0xb6c205838093830d2c01c8401080a0b6c4e0838091c31004202840711c11486290847d1baa14fa714c4a3031d2296045800d114a020a713c4410261389621e83d49c4713f427b83f89c4305f424e4b65823a04445b24e1f84fe080270ec1a11929386e08e8074913310e444c4e138a1e0f52705c43d07620f520c6c15703193826291854098b331640898b869c0b252c6b14e038996155a6fec0950116086a593c017001a146c068406580ca1f32556cb2706922ab22b2c53d0aca189a281c50f0a060fd2692cd250342069466284e9195534966488ca1034613a464b4c478a661aca5b0cc2501d631ea58ccb19188e045c5b84b19823a04445b04a9f89a202041b746478c8e150a004c009156e2a7c550c113156900260048aa3022e2b6a004c11d02222a82000c00900020be258bc34305e52b6623e848c8d57083c1594427884e14c625e84b50cc2196c26a865c884f14c421084268ce7016402b8dfc884f109c2988547012e115c00b800d01a201645d08b16884f109c298466f8d5619ba338c93500e919b60c18649899e155a298c4bb0c9619ac3248531001a00640c18e0f0342384a324c531012a022c02d8057001a00645978b071a4a19c457884bd0976086c588818315fa067c33686488ce319ac6aa805b00ae2c1c02c8ad7001a006425d818315fa067c58882a9163208cc33d45318a6219cc32484051c0a14bc338469f80b6016407780f717f914c6298869f0a5e382234fcd551c161a7c25a8ad91c32380a298ce1b0a62192c345840508161a0c35986809c37386c25a8e169c3712ec25e808b012a086c00680190306386a604c3df1811248e15b89229c37095c6fb4ca98ae6179c2094c8f991e06946544e198a5e1aca70bc67b03161a3a70ac19f03422c42709c05900ae38466078afd01d6319a702c6731c0a101435986709c1f016c02c8057160e383660d80eb18e1382e00b800d1c121acc068864b173b016c02c80571c162b3407a8b9c9c17016c02b80ef01d22aea704c6830c9610143454e0781de3022359c05d00b20ec41fa469f896a193c702869f08161aae355818b0d351a7e34f818b0d653816339840b0cdd37ee2d782da95b3193c202869f0d66062c339464f8c9237ec32746b180ba016402b8b2f15b20f7c592469d8ce21a740c584b50d61380e358869d031619c2692c0971a4a115a700cb1501da2b426fecba11bfa2b0402c80571bff03945684dfd80b22e8402b8ae6974337f407580f1174137f65de80e717fd2c5e02b8b1695e7016402b8ad915e60394563466d8ce6054c3364dfb8316196a6fcc6a90c95375e6eb86789bef016c02b8aff194e06946464c93834606846494df59a26004c0ca45798ae616ec2bc45678ace063a6f9c50f0a2605ba6f8c1c10b8f089c13845c387ce037a199c157031d01de21682b906920ccc2e185c71b5a16c42c0806305ba05d403b4def81a2032c6f6c43f079d17ce1a2833305b616c42e145c582d2065226ec33509ba17cc2e24deb859614526f4c0130195379e20e847114d233d26f2c12d124e378e0588d649bc318142f74ddf81be094a6eec6ef0e92030441846a98cca030434046698d5203043344dd78d1a05d43354dd58c5218042464dd38a96155a6e8c5210a7937361d885370a29372e2138d5e9b9311fc2464dc5887611d26e1c5cb0c0d370629b83ee9b73111c2174db189a202040f44dab818235b2618c17509252d462108d24969b30c45a88345169930c61a38349186136a620f8d249b0310e46c04da7872611e26d2c4f51b4317741e04d9f88820daa5d6cbbd175a044c59d4d81899236026cec067001e01ac00f818303d53656033806b03d207942678b6c9b23108c1e74bbf80ce01ac1078bbe9b1f15540f44d7580ce01a46ba45918a6616426c6c437082e273259bcbb902262cda6c0c06d00ce0e5c1b54d7f82ea35e623f848e9aeb10ec0964d71866210ba11bc52b046d35b61d48401078534fe29580d9080203041f18d3f078535ae19884c48547019c00e800f00d20a8c0944d21888610c2621c92b03d52efe26581e896db003c00f818296bb2d746908bbf022e2db25aecb5d1885357622384309a9f00b403089771ba534d62aa812c9a4b14bc2a44b63823a04445b14baf8bfa19025aecbaf023a2d72690c11102262cf268cc11716ed33c60fa8165032d339e0f88a9682d705ac0b68514991314540b68274990f33ac2018445046a17dc2334a9782ba065a549c0a707492a465488ce708c2321a548c45d08c63222546c09f03a6021a545c1ef0375252e4a58626950711fc67f4a81875610c253eccfd0a7d29a602c8a68892311fc2484a79868e0d1459f4a778ad218ba539c5a5086129a602e83f094cb00b41a380748aff071c2bf4a61809e03422bfc0730afe06b252cc1f3042929564bb8072818b00f40624a5180d607dc04d4a4d86c6021c26583a4948f014c24d81829483121429a8514947f02dc0704a3d850628ee0d4826e843b027c0434217843a023410b4a35851e089c1374a338882277a518c2b306e611e2514c18b1959289614182ae944311f42474a1b87520ff41e14a13886e0f3a06ac51f1ab5033e06a8011019d283e0fb829a93fb16ac30549f78b920d324f9c44708cd27be3148d5293db175c300848d09e20f024f3c3a90bae0f024f1c5190aad) (q (ReplayFast.packedGroup 6 0x6c75c4df1876e00a206ac0d50291277e07d812c8c8709844ff45d989ae21c206ace8d03520cbc32180d50fee277c2ec8eb693bf131423f87f989ae218a3fbc4d710a117661d5808108820cbc305860f0bb217c421a80fb025e02fc1e282cf153e0dc476940d58a960204220832f109e20d4311886f0a3e035407d8e9281ab04bc05f80d50de5190e0db81b50a9611040d4832f0c461fe44ef8831105a1a0441c847f0fee1314403860b0c1e18142d585f10c8637c44178397153e0b3c6e44df1888e10cc6ab8e5101f60a0c6f887dc93bf11044ef84410a96188c040832f1d8a273c4dc885508fe131430785f1086a03ec09780bf01aa1bb24e7c865139e2172762c4410a96188c197884b10a6212423f84091d891fe642787f910693b4e250812f1da3009400a80d09d73025c2504e8d8882278e2a589e293730eac2208eab0bda17644dc4e63859e2a7a3fcc54b08820cbc31187f913bf0e5c4e1ca9f063e11c23fcc86f088221644e180bf13bd1fde040844100da083c4d08e89069e3a320a4c1490fee399426b8e568fef1fdc72d8e5703520cbc25c8e631cbe11fc262860f0be210d475c81010ff21cf275cc7ef0ff33aac4d083970ff11fde3fb827b0e8933ee29783ee85d317743034149865e0ba475c8cfb02923b3e75b88348293052426b8ec09d9b1d2c13f88109d5f3abc3a2476f89ae1dba0a4c5190a9621c43a78cf910b6214420484471d5608d42fb814908cd3b2e05b81069d930a2c3f44ec1895e3a2a67dceb905d20ddc1978cfa9d7f1d4413f88169d230a6c1384cfb83523a4421c854b0aae13dc7488cfb1d7e3adc67d84d710a21d3c43183ab08fe1314305860f0bb217c421a842f0232112c1e1884507f60fba75fc86f109e1d3441a851f07563afc29e86290bae08d47604ebf87f60ffc1f7884293873aac1d5840913853a467488eb71d7e3b1e26b885a9d7f135c75f4ec5898a182c761c62b1aa53b0621a811907853afe4288863139f273c7554ebd850603ec1384ebb9cf639c275cc2e91d6b3ad47594eb789ae20da75ac4b506a93ace43685a389b2168a758c0a704353abe13f880a9cf7135c73d4ead9a260cb2745c86d09b2219a1aac4d71cc10ba60d4832f1d160d541748439097a3ab274ec53d07563a72756ce9109723aa47398e991d5a212c6a188649d5b11fc262827f0c1e1d142f88eab875636e2754c80b100e20346a188169d2320d4747c84f10b221bc6a1c3ab1b72147c7484999805208bc1dc851485d30cdc1c5809708ea13ac7458377065e26641744c878756350c21a499983a60dbc2a58623036a06a44f18e73190e0a0c14d89db1cf239744cc827f0e8a3a6c3a84c87859e39cc753822f04e203ec05b8c871d1d3a8e7518434990f0c7c1f88c869d4f213c42c886f075610246dc8d439a860f02174c1d306de06dc03682e893fb11fc4fe848c91e7112c47949db8772036c4ed4ea593da18a2643cc871cf209fc7364ea38a3e2552750c05303050d5603684a10036165c1aa4e9f89b6217a1aac4a1057a0b2c2a583550a3212740eb8e9f06a213aa74fc4e506dd0d560db84a1002a060c0f6835509d53a766a08db8990f39e47398e5d133209fc3a28751190e1d0a74dc4471c093a6613f87469d2f03046ad4e95802a060a747ce8f100d3a4e21a8e919a8214fa747c80b101e10d44e7c47f139e17ba745c1b500da083c74484a100360af47458e8d06a22682746c36f0736026a745c20f1d1201b403d809a9d130e2c2754e87841a07b2742c7f304ee201a741c395153d17e62fc854293fb27f4262494b92961502740c44908cd39fe2ee86311aa539f621484709cf71d3c13f8814932725f4421498b932615644c54e798e8e09fc40642e985d200a273bc80f1ceb09fc3a44e738e8209fc4034e718e9a39be13f88129cdb054c35e4e6b84ba0aba734c3111ccf12ac25f4e65900209ec3a7470588061c123fcc7f904f61d1a731c74104f61fca5fbcbc717ee11845fc4e6189b621a272fc7fb04f61d2272ace5b1ca9397620483fd108d396e13f82770e75396612c8a6a9caf1ffc13d874c9333205c409880f1aa611fc4cc84c49cab1cf413d87ee9ca7102420586f69beb359c2ab4de58876379203bc03100ed310e2a88c428be70ae42f94dcd83e237d26ddc51b1b9929360508a4c9a7f0ea469f4d91814e36ea496c035125925e60168978847310dc6c8416782ce08e270dc0351c352a7e2208a9e8b8702dc2e14e5185163532727c0b701b9359e00b8d6700b2015c3cf813b0c75386620d8e18824f01240934e4b89961324727808f1c95393e264833c9c9b0af41ea400189460002725c087002a0cfa724c37f08c9391e13682b09c8b141c1374e43884611e2720c62b0a7d38fe113824a9c7b10641e74e3b82ea288271cc1f10335164e0ba81a7834e2884300859294ef008c0088182847308e40cc456782ba066217dc4e314ee150a0c8c2b705f50006000856682b7056c0c84e37809e034a68cc2d50921312e14087c096cb2d9468c8c4a923310dc1e84737813a2462399c0431a211cc6398873705aa1cca71ac515057e38ce24380289c3b09d414e488182ca2202647cc8f03463872718c37908a938be394872f02ea1d22716c43b1c0538ae0f881969bab013404149c1869600e415b89c10c5a16dc2ce85af0ba2) (ReplayFast.packedGroup 6 0x22041374e4b9c42141c25581c9110207e41394e2184ea09c40fb81ba9b8710dc6e28e4c9b4307242838a7c9ab710dc23a4d418996374a697c0d51a33132476b4c9f844e36ea478c44b11e1312e6258750967f33f429e4a7d888e17b432084330c1f3af46ab40d581aa183c41a49fd898e38824e7c4db10652686263833d067e0dc44d08e209393132c4d049c39a5e354a44aca7d1b91183e06a84db1db5181e77f87bc8b97368430345c9875223ba08dc5cb1ded035606a811b1cfa0354264833d06e2046c26585c91dda183a2e4c32f01aa132c264833d06e2155408d847107f6131c2e48efb08fe371478482d51dc6312c6e145c990ca212c28f8dc51bba356c377411b897a046a0e7c81104fa1eea08dc0d50992131c197811b10c23a9c0e5c2d51049046e19780d50996392c26384c9067e0af400a8027030a046a0e4c1950955046e08d81cb10ba20a43e08853139e111c16a81c9193d072e23f85c91d123bac40f82d5039e25340e481cb16f517263db8eeb0f69046e741886481ab12f408d80d50b921134307cdc50e99172606a832f1d1d120e2a58d0081ab12f406a44358bd23c4206ac0d5086a14642418e21067e10e46e944838a3211346e9843b08720cf419f80991dba009416582bd134222540e8849c889b0dc459f443581aa10d422680d502360cbc19e833f011e0dc40128015010e120c2e48dc50ea117262e4843b08e203441fd812f1aa603ec6a045c99b861cba241cdc50e89113606a811b09060cbc19e833f01320dc401289a10c1e10ec23883fb089a2194429882907563912226c44d0b91183e44a81a913f911361d58d530c5208d4226842e8b93212c3a2847f08762724307448388720e5c4e184828b57172440640d58972046c06a85ab1a31340e16a89ec8b570cbc681886510a621744e7847f07563aac22381a90bda17c451a86450fda353429482830b5617f2681c377065e3a747548ee51dd61d1c3db8d030882374c27b8eaf07f60ffc1f7883c9dd70eac23f851f1d56111c2f685ef0be217f43028645043e253451e8d569dcb21243da84091d5f11fc6a986290c02182424781c912993aa61978e829d3b147c1978e8308fe3a246a187b70f0e3a460ba8cfe9d13212440e84091dc93a0e4258d4310a9391616a8db19dea176c1e04d1981aa0cbc1a68ea90b92350c4dcc27d0f81172613e87b6869b202c13e87b481ab0d341078edd067a120c06a8db08b57087c137434d865e0d3424180d50b920204432885310ba07ac75581710bda16ac24882cf1d05172628f832f0906035404081eb02e217244dc8a8310a91726541884a869b0ddc197833d067e026416485c910ca20a4429885d0756273c1a681a907f6391472e45c98b92215440f884907560d3420686ec8b93147c20485c908fe3a74307cee510391726204851f1d3a212a1a6c2d50782176c2e985c90c0a34641a6894d02e201bc0d481ea8237183c08d8eec967f0e5c19e460f8236043c241833d06e2268473844b78a0e3a42258cbcb09462f5221ac4391d11046e08784350236120c258411b821e0cf419f8371004a0054069811b134212c208dc10f067a023c19f8015010a0af40128099065e046c73b84b71d7d10d608784350c1e120c1408efa8c1f043c1bb833d067e02641b88027004a0b2c4d081bb020e388451a8275032a141c2558eeb08ee3a7c1fd847f1dca182a21ac10f1e1e3c4c087832f067a0cfc04c808f004a005415e808501a6046e08d81a91129046e087894d0c1e3abc13f85f1086a201408c811b05aa2cfa44ac10711293c4e24185ca9e23136c4268eab10ad3c3e08784b91ced225644a82729e1b1ec414087409b9b028c6e64f0b835225320e7c2d5039d3c2626482810e7d3c1e13e88049e0b0a043a54f0385021d2273ec5551cf9365e2658d969e0305d43c04eff84fa204a77ec27d0f713bee2598d969df3136c4354ef78e5e09f439e4ef58ba63722779c37d09d5370e39f874905aa11fc4fe848d0396370a6f5c2c91bd539f61ce8e7c9c43009c00a8e2089630a0462584db09621eea778c0a704293bae775847f0c160b5414087b708123b8a775c2810f71182e14087ae8b9709fc77541cf8c16183c2d585cb1a32073c1a64eef844e0a3c1384eed85021ef2775c2810f59388616582bd1c4139166e083ef05363912761cec30c813ba626d88109dcf02840424ee585aa3b8e2468ee199fa354a6e1cdc306993b7e39f827f10093b761b884ea8ed712cc3b54edb896620ca751c371067534b625988229a3b0b5469649fd8e7e1d2416a89fc93b7152c1138a40890712e406a8d1d13b60d6c0f481eb041229dc2418895820e2252241c26f04e608b4241818293b7276c744c39708e935066a0843493b703544ed827509fe374a4edc54b0c46035468e837701f6041c012822f094209bc04c829b13b639cc1978e791cba3afc7518eae9a3b152c10781e703d23a241ad81e3094213fc012810704e902f616480bd1a3a12821a7c43d069e0dc41e783b309413b6629984aa9daf10f476ac51b1ba53b4e0368ced079e0f4415e80c700513ae6250837106dd3936036802901963932474c44911d1120e0088106829310f4178848281ab0524220808101aa3ae46b2812f14c203440f680131d8b07bc0e04eb9804600940e0809909413a4e26b88e69d1b)))) (q (q (ReplayFast.packedGroup 6 0x3ec4aa46418a3e252a2fbc44709ae201c40a85db100a11042e685f70c7e119c09b8d568b9b201c1d585d7046a17341e045e19e0e161c124851f059a3b041d68a7312fa19042f0813b07c53b06141827112af03ec4ab4d398f661ea422283ad19de189c2ef8d38886b10d424a827d101211141d6853d0c4e177c760448f9dc2123a783c5870f6a213c375840f1e0b1e140ba8cfc9df312cc4264ec39d8625f24abc40312ad353620c89cc92bb0cc453e45cd859e169626483950b9a0d94221832f085d161e75a886f1d6a135c43884b31df10b66264836e844b111c6ae85a51a99088e4ae8380801710243da87bd0f5a1ea41d5847f0a4a33bc31486310bae187c2fd876d0786088c11282d305b2002c2c380c302a627ca540c27d101525564aa8a8099fb33f42a14eff8a7a33f667e8d789def10341ff87108bff132424144918bfe1242726c1a9098938fe1138e4d1c7d29ce29383ad089629cc2ad4e418046390277ac4bd09a53ad625e8eb49ddb18dc41a4ee58836273207cc0bf01f13b8e21f8c9e9c43135c30348ed888e1124476470f888e11243874c898a9632247104edb82ea1b1a2c9c18b0b2527f64fe8e209daf0de42284c87878a0ba46e44b51842e181677e880e8bb70cc416a876d190e176c07d86051e1609d212bc25716a117fe2f485fe93ef0fcc1fa837b08a917be4fb85ee9da704ac0968ec78092034269ccd390d993b0669c86e292af148c4ab42fb83fe0bea75ec0bb01c13ae61bc833c9d5f0dc419e4eab83fa0bea754c2cf06c9283e13a8a0f04e127f6009802313f9085e25d82168b330de419d4217842e12e442884d9095e213210bc2170972176221ac27d0fb1085e5c184350b32085c25c8e171ac3135c41349cf81f604aa10bc217095e273a2ccc4b91d8110d610b882f10b2207c198851f095e10d46b0456382b2158c2cc81ac9517057c5454ea783de0ac22b5c5250ad53a266a185410c52130430f456b8ad61db273ec3ab19ed385e1988d429abb0eac6ae4df786ee0fba67dc22d04dd27f6068812a93c71ec44c9c27d100d06e600c816f0372026a4a7c069003e38822e6c0d50b99085e175821691d3111c42745ab84fa1ea229ccf070f5d125629285230fbd0b363d9827d1011085e25d821684931124223883a842f10fc69789e3042e092411385d91d3a253c4c942ab866223a2124c9e3170639ac10b85d91d3a264c6a982830c5209c411a80fb1cfa0ac40fd82fb06fe135c412421799f610fc1248513079e089c12d822d0a22278c2ec85ab0a32152c2ab82a30192031c24c8315095e085c3e581cf05560b3470b8df6859b00a416684d513fa213a155c77d04fa1dca124c5190a9610fc4f1855719f6031c24a8e89050609c413780fb11020aac06f8515095e098412485389d3b3a0c37684071079264e2ec8e6b1aa6189c679899309ae25f44224e898bb23a2474185aa9d1339ac2ec8d530c4e33cc4c984d70f971efc13e8814855733ec2898505074e278c0638b831cd6176474187cb1cd617641558e83881e100c37447cb9706278c1d387cb0bb133ee21f812b01f6278c74e843f07ae0f541da85130a0a0e9c1fd8b83055739ac2ec8d530c5218bc74482350ad20a0c73e826f110233ec12e8e8306fe138c0fd82aa9d072094741881c9d3b10fc1eb83d51706278c09580fb0bb20e9c1fd87ca9d1f09bc1588e8d83de027c10c4e898c4e33cc314823513263a0c4be883a9d07256c67b881a9cfb21144ad88508bb3176443747cb8f9627ba735cec710b11f2e11a87cb04fa204c4028cf710151f2e3de87af19ee1ed236ec6dd080a1f2a725c06900d609ca720c1051c4138f604784509bbf08b41178028917b01a445e4dc38132023c10c436d9d720db26d0c3b1087e38f251ec533147934be1d88e3c99f70a3c1138dde8c2f390430b4c9f8762106c1e749e3887e131c4f14b838a32152c2668d00947b152c014822d1c69113615e833e85970ec422641858a8218c42fd844708c901c606a82cb039206140e48d2f067a0dc403889c910b2213c19f8015004e3a3406a89fd9026147c2238e71087e3b4c1fd8e7d0de501c60e48071030b12f44374071839234bc19f89fd10c2009c19e8099037600540c2808f010e1ef442c884f104a0af416480d50a76181c51a851f088e01c42aa83cf07f6276e6a9862719e6156c4a7c2831cd501c628d8dd3087e1d343c6807102ea2e0a474c94f14f91916776874c8be3152c64f44b7888e23a20e4c4bd039112b6145897c889b106c67d41c981aa0724165c437089a11d20e4cd2f067e0b2c1648027067a026425b837701aa146c197885310ba111c26d886b095a276c0e488650fda141c299884719d617bc2f886050c8a253451e8d4c937326e440b4d978a6a121c28a49a18896111c47b44b79a5e0cfc16582c9002a0094013833d06e20264746837701aa146c19784b7134227246e181bb146a392c21f8ed31ba60fec6d084b31d5e365a6d0c85510961f943778d0709b618ac6d0885e9c970cf404c833f004e0dc44e481bb146a0b2c0128377020e392c26d8f050f7512de697833d06e203546ad8d2f067e00540138e8d01aa146c25b843f1da60fec26d84b30a3e204442b884d0de2111c73ec1531b3512de19f82cb05920094013833d01320ddc08384db1d9a276c25b81c89c9b) (q (ReplayFast.packedGroup 6 0x10ec2a588350a3e14f431485d7046a072c27f855709a6213c1d583c3017e0d8a0e5c51f0a7a18a441a884f0722072c4f643918756147c005864d0a790d8e21d812b026203ec69083628373112c21a416d88fe0d340b6821f072206e428f89930f6906e60dc8f04872319643d841b9875611fc28f856482db17341a685ed02da06e43d887b50f52176c005843b0f5e0e5c2f18cee83731964782851f1c7e176c3bf851f001610ec1cb85e882db39040058d75087628d414788810562082c10981bb02fe004c0b681b901a20e440988dc5010e0de426484948cb3147c71f87808bdb17341a685ed1d6e002c3fb86590cbb135c3f546598bb6149426b88270a820eac326c2ab088617de1c98dc48bdb39040058a35051e0ac40f781bb1d1e004c06889268b9b181c4f185cd044e087c1a685f708fe09f43da87a9075617b22fec0d9185517de4f185cd044e087c1a6880b075611fc3ec85ed8a4a15922e6c6070a560d344f185cd0f6a176c3d7800b0f6a10ec1cb851f0bd315042f1c4c9075618a415585d708861db40e48ea88b9b09f41a6852b13c6202c2ed8805001610ec28f85410b9a18a22c3c1f3053514ae71087ca886b0eb469b43c1859e14821a6c3c1043e13fc113834d086a17fc41c882910de1fb442982d508fe0eac2948da4886b0f041a684ff001610ec2a585d5001610ec21a84f5883a369a1b1c43b0aae0d8c6e24435844e087c005883910de211c3f6847f075214ac27a85e30726371437b84431a6d0d3621a834c8783161c1a683c110dd178620e85b88783161c1a685ed07811756269855687830f042c3834d001610ec2a588e51182236c19882b5083a0e741c684d3067a2a542ab45878782002c1c9800b056b10ec15a44c1887611e21e0c4c1069a17842f688ff11a224441d482d508960f042ea85e9086203ec2c345ed9052176c42945e189820d3441c45d99e021ec22d2c4290b710d361a6800a8b0f002c21d89fc8983002c21d84350bb20e5c264847508b20de424ac36500160e5c21d831f08f110d6005843b073310a46d34389811e11621a6c43b0a963bd4311421787560eb446c414b87320e2404d4149887e0f42005c00b0292085c42a4149842e002c430814b0a0e144c0a4800b042e10d424a843f069a0fec20789cd079e1acc32c80c905c2377a1a6c217069a052c11381490016178224ac2170296087c0a4800b092a212c41883ab0b0d10d610b814b043e05240058435109620fc28f8541075a18a411a861f098233aa2c3c51f1d11052e2d2834d0a96161c1478a35029636ec0b68ea70375161e10b81490016161c10b800b02920d342f0c84b1d6a32220a5c2170292002c21a884b107e148c22283ad029510d620184348b4b05240058217092a212c223851f12aa20c22c3c40f0ddd12562048830886b103c389434d80162d420a4c21700163ad4432400b801621642c3800b0292089c3db87e30a4a341a005c149045e08b42898eb500160d3421f843507f60f441e780c9092a103c170865d0cbe377a24ac6b70d6a125221ac00b0292089c75a886f0f7a23a413e8a7310250d360058587069a102441a434d8b0e002c41a884f11d2354c3148627046a33cc6ae813d1aad002e21a8587029208bc11685070a260d34005840f0c9a17b2005c435069a002c2c38149044e08bc11685131d6a29cc21f84470d0e1a2420c85a4869b161c2f08409069a1ec22f0c587029213fc10f85e10f6a1ec477584d706623a422f0c47f0a3e38fc3c289930f010d3628f894a801710d42c3814900160a8c113822f045a141c28985ed069a178428f8e3f04fa1df22f6c43f07f61acc2d2c3d1079e032424ac2e10051002e0a48587044e043c24a800b0f6112560a48587043e2a042fb847f0a3e135c13e8815100e0eac77585fd1b4a0cc42f682cf0b4a14e221ac149086a09241138587092a3ad474189da93270eac2b244358b0e052411384350f6a1ecc2018d38886b161c0a482271502264c21a494f8a661454242c4851c6505260a4885902921edc4a7851f1a0f38d43c345a58882169251ec44b0555253e0a48eb510b91b5620784030da9052e15585408293161c0a4840f0de6161c0a4840f08120fec720894f02963a0a4a5ce350f01052e373864b0a3610fc1d889cd079e032417084db147a1bc20a4cf070b0e05240a586f28c1f0eac155414b888e354c31885fb0296119a155c6290c4e08d4679860f0861052668381491e0e161c75a851f09ae1efc4a58d1905561eba4a5c4470a3e1ec4644894b1ddd3a463df85ff0f5d341e6838f070b0e147c26b8e3f0f1e3464155877e9a0f3c1c68385869c7f05d477f4d07888e147c71a87811a0e150271ac47f1d21341e3148631046a17ec6ae813308cd32262238a738a3e276a0a4c5870292103c36685870292103c13e86e29327100c16645f78812264a0a4c6071e0e161c0a487ad0d9a054c28f84471b3517863d686cd02a61ea467786310bf627ca0a4c5e10bee0ec428d8f070b0e39044a78eb5088e135c13e8815029214dc64480fb14e6355c14182611c7d29ce31f823514e610ca0a4c6e30cfe111c1d8843f0a36152c3ec8d070c6218ac2fd8a7d09b611941978331039e0df440285330992052471a836494e70cc431b88048bef3c1c2c3851f088e17dc13e87b112ab190414182711297) (ReplayFast.packedGroup 6 0x2d0608b8b6895432a8455b4b1996322d02448c06b00d2224276ec3b1082e0fd2761c4cb0c452cfe59f8dc89c8f391c0f44ec183d63aa604f80848bcb14642f24ea794920c2c5254e9185aa3722747c83905aa20a24d7c9b1124626ba72ec5170a3639744154e8984fe1d0a72ece5d107937fe3c3885502ea1eda2f2c1dd02fd0ef66c185e484d30fec2a983bd01e603d46ff840d081e24bc1348e529d0f05d43d84e538a3620ba6ffc0f501e602fc6ff85531ca604c273fc5171c8309844f04dff9c8237fa729c571125d0ef61de85170ded0ef61fd85170a361b9c72986e90dda0ef473f86eb088613fc6b18e050c520aac11a86e104ce10c273fc55309ee13f41f7831108e106ce0d98a689c83145c20680c10ea138ce03d81ec9c43360c2d64e1386b20bca700c35f128519c653483470ce1379e2278de69bff145c28d88388e3f1024206871e932b00f44ca4ce18a6a094a45dc3031db1128628d88ba85930b2425045478a8e33826fbc9ed137d36960db82749b3f10f417783ce9b1b057449d4d7b8a4611146984d718876041a5a8c43f16a1243e020890e8b93172415e81028ad710242b54d398a3e2252622cd8d086e105c620c051079d2f1e1d68d709783149429f4b5b978231045ad43d5887e0f52451c39711452f0e2a9812a978304745ad4b59823a04445ac4bb3887a0f5a5afcb5f022e04445b74b5f96be04746224b4197662d0259ccbab16712d1e5a38bb702262f1a5d8cbb102262f025d9cbc302262eca5d5cbab02262eea5adcb6b02222d6a620c117188134de0ba88648c2f185c2714d278fca05d43d44b5d851a2d72690c03100c1345670080f701d630aa610cd1501ee03ac6104d159a422b3a357cd1501ee1aba690c0ed1621345657e80ed1595341e01180ca992700b40394c899a3624ea642c437118530d61ef8410921300b403046b18d62242455f47678b6616020fac7570e5a062c3b3419582ca07d40ca40bb95e602ec06e4c2d816e037a60ec0431a4d303e02180d0980f0af42cc4bc98996079a5d7c0af01c12e960fd84e2974711142334ba188063b0a4d6c437073a26b25cfc3a907fe39fc1e147c7975e156a369c7c70dae102436947c7881e10343e34b5199da0f3a1dcc3b907e92c9668b8df6961b0ffc4d04b09836a002a579c16903312b061ef862c94d30aec17b4995856e0efc16d46b181e203ac5cf46af81d6303a22bc51d0d16017402d80590d5e0fec53486831c12189c679897d0506115c33d82530a2212ac34784db0d25115e345809708ae1abc534868307f638243138cf30d6229a411889948d63016c22486b112f92a0602c8af315022f240758ba49503039c0788c068d5f1abc34146b1950232e2357c6af012e115c560809708ae1ac4213868b00b2198c2028c3b01d6322a560c68b0806016461d81350d162a562018a738a4e366a339c0d10ce51476345851d0d06025c02e805900ae115c2248a73186a2c9432580eb190929ce345851d0d06112404b845714e6100c54a8d530c6217ec34586830892016c02c809708ae307402b8b090c9603ac2334a9589461a3c29a867b0a76190412e8a8180b208cc6164a738a3a29a634586990d06112421346af8d16112422386ae93fb08c412e451d8a3a025c20c89fc945310246cd451d812e14744fec45514d11476297869907f614cc29b852f0a3a141c345809500b619ec340868f0a8227f414e867d051a19ac12e8a2893fb1a1c4f3c4470c1d1ace20c86b293b7017402d8cb107c232e24e5c42114d126866a989e70c51264e2678e13093917a604085e8873310e41cc4369899a272a1b3c3690aaa0d9a4aac20d040e026a4a5c42308e524fe1d681010861244651a828f03a20ac203cc0791d0d243e04e8086921303c40728ace91df0ed46b247d1826204b40588a608f9726843e589088f4f09dc3d546dd8dba1f423cdcba115ce37fc56047758f4e1dd43cd48db8a961592460c37508ad08560448091042906f60f781bc8f4b026404782148eeb35ec3ba81c70f49189601c8624837f057c0df47238e4604b2447c87f178e2b140758ba29107083c0f6487f90fa2b5c0788c0490fb03940738af090eb09743554853898606ba2e4c4a10205085e10b85c911b51fae76e833c8e2714d438985148c9b19343f5480b805e0182344c68915ea324c6464299811a0a62389c2291015186e026861a8d131c4c344480b845600a23f5c88f051a220a3e5c44911dd1c9e43f84db10f91c6677488128e2706940cf8afe8e1f10fc6768029018e0f4235bc0811b3d1ad6387871908961c42344cca719262c3232fc05101a1196640b827710051936145828710e917b605980b50a2917a6220890e8bc7098412545db816204b22a3c54719ad175614582248b9b0a4404d45658876155a26ec00d0036015c02e82f306591316203870a866f0cdc68a449591ce1c9c2008900866f24fc19b8d16892305b41fd849086a70d4c2ab439181ba0fd20b6c391001605b421d85b882db05b428d800b0876152c2ea83910923002c21ac39309810e460b6842300150d360d4834c86c7124467b434d865e1312169c261049d072e21d847282db072c26f816d00160d3428f8835109e0e746e2844306c6087c1d5853d0c5208d44f6861f085e0b54169847d09b90d8e28f8955109d072e0b6800b069a))) (q (q (ReplayFast.packedGroup 6 0x209454f80d4828b12f41ce83ad08e2213c21d874d086e20d4437851f1d2e1bca084c1ff0f1903561d684c908720e5c08488351cae03541b282cf13410426080851b113104063a6854b021205143ff8101109d0eb61ce84bd10de0eb42cb8835081a1bca2cbc3ad07f617244c68842875b165c25e886f1aa6189c2ef8cf30886113c421884f0a460eb46ab814107c5165e2d284eb0d261a5469e85968b93169421b851b097a21bc22783b1079e358c43784430c4e33cc6ab82830b92155a2cbc5970c0d263625e886f080e1bca2f0c27f0e9916962aa85e1131a1694437498d9086132441284c710c226342118835123f0b5458645e18aaa1782160c2c1106924763de827905021ffc005874c892f058c24b893a9237246c48e84db123d246e26b84d91235310e29983f48c8304e409b8640985f0e7421545f1887a0f3a160c51b0a9614dc1d884170be231141e7816b05812fd61fa80af07212fce0cd81f904dd2f0e6358c1301d62bfa3b3c03905b61d9c03a4bb388063bfa5d6c17f0306132c6da4b99884603425b0c0eb01da2aba58fc8e1091234ec6f447c5850209fc3e24b1d963e0d1c58e4af7969a30ba01bc02d006e00e457b4b5b8e9620cc06086f0877b117c1ed82f7077a10425a2c2c31d460cb25a1c2d5190d2cf605a8df095cb02c4083490780923b9a482c049010923de47b890515ca06846344905834a067c57148f798ba2b840d18c5a91d70b5424642f185e23892440c88119c1238601280150195235641b80c10e9d1c5e4708717081a103c46a471791c21c5c47b48d98726343a38bc8e108162362386c8eb08922412383c8ed120d1c1638287210e1a0ff438b47058e0a3bdc383470588121c124b0cd1512c12cee1728bb2966b133c24e4a3d875a28f258bc27d0f912b7e2a584a0950b134435b49b195be315c0d08c4c885b033c3cd4341885a0d024b5c9b112d62cd458b8a84966700cc0314619832a18640f54b3180622712498c61d006624c2023c0471a2526c64d88b30962f08fc59d4b1384e207024b7c96f07012a1e0d18062950b04dc59e4a7989c239724f8c0f700c127166be8062936304d459a498d8aaa16e24b9c0570146026a164c379059100060d1800092df0d0c161496d9c4e3b2a4b5ce4f166604cc59a48dd881a103c46e496984f209f43f7496596b62eb24b0cc8115ce03bc5ff495981de03d407b8b988f2f1b3439780c10f611cae5b08b128d9729e45f946c98d922fd41a48b448d930d2c1a28b4282bb28244cd8a050e5625fa09ec15d041e1cb4195813d041e1b2428d8c0f0d951e4e28c87928d97154c28b82611e1e29ac2dc885c8d930574107872c82bb145c107826102ba154c2dc813d13c205742a984e90d9611d20aec6c902ba04f428d820f09be27847638f0f01e2217453584e914ce34842bb85a70d9636f453746cb9b6e04d44d346c9841e130c365820f038625e408785170a36098436446cb899605740188517041e070c13084c30d9601cc2be8dad00c6068450a84b30f2d1b2e28b810f0d951b2606786c91e1d1cae1ef82688d9304744f045b580a60bca261c51704c225a219ac04d0a32146c4b74177868a26bc26185cf0b6a0cd20aec6c909d204f428c851b0412083c0e1815d140e2a1c4f88d9903a2014c0bb89710e562c5c6a7415d8d9213a409e851b041e070c4b0864302ba27a44b5817712f2043c08e8e37131905760e8872b0aa6146428b851b041e132c02982f306d6390428c80530306057428d81d10e560bcc1a1813d041e070c26f817712ca38dc6a78959005e01842bb85a71b7a345c4b949658a32146c39582f30686145c10781c3021e25e44b28963136217442c78969061609644b682311b5d26c626f838292df0af470946c98d92258610781dd0c87145c32146c9841e13a473f8033059e04f42a984cb09be0dbc364897112c207440bb872b00c215dc2d38dbd12de25ca4d7c345070525be2cc8383068a25ba364c13d041e070c28b86430066146c0bb806112f215bc087811d0af638dc486898e82ef146c0788a611e1d04f628b820f04c205dc05889c50aa6146c104820f027a033c09681d3112d162e07589e0827b04f452d4177802e0074108820901361b242c5820f0a2e098428c8a7713fe3c2c53584e902ee299a364c58b0a2e083c1308f0f016e27144f08bc302221af22c5cc43041e145c3644177988600c405480250022008c28c851b0412070c26f831500c215b42b785771b12169c1c1834305e612cc0cb81771362267425189ae82ef05dc50e8143068a28b41bc8a2282ef162c01881a102ae05dc7148a8505a2158272cc5171cb13c2e1078f0b07b209a4787c51704c2261a785c4e907f6154c23c8e529cbb0e146e3806090bb21741344e5390ba3972621c0110422083c621485d8a2e146c42e83fd080620e242ec51710ba394a621cd130e5921761ff885c8f2f33c467381ea8e5b145c13089408e57009c00a8c428d97146c06786c984c2278407889868d731ae43648153029e1caa364c797029a1cb235cc6cb0d92054435c435786ae301a784c0511e0f02bc0684d9d89963672782c37f08d13c061d483ff07853bd61d580c107852d1e5b28b469dd7108c2dc4ee985d634ba4e8c4370846274231ec06700d618f2680c4d11a012cde59b8ba89dc32d9c61e81171771) (ReplayFast.packedGroup 6 0x44c5e2476592d604445ba47638eca112c3b1487d9dc204740888b569093092443e8848939f108c21b83d68e0b1c5c38249a187be0f74667498d8a462eca49acb4d15ee24d45a7498b808a344c0468d8b152d24d61a58c36923b13841c248e98096060a3a8c27b0ea1228e0778c708bf3018c2fc802f12d513161ff84c4910718b449a890c90fb112c41e486f91aa1bd2436c2971bbe283a120c2b304820ac21b2c36b1baa0d92293c5270ab5219e1da80ca86d3367c287836890c30dfc27148598812351a427c419019d210e4ac80f3106b03b4559482580ce0792409c025002a034a3ffc3b114251bde37b8751018220e23dec21b03c9080e63d8c7d15ce317c15b803f04051e3619484ea8eeb0a344be4491891612420b6c48b02d91bce21184348d6f074c74646959b0e1dd2349c4c9114517f61078bc88bf300b403145f58996220a2f0c0a11c0106e629381b88bbb2c9c6fa45c581d221f227ac43909e916961148d968a0f05fc0c1815f1b1d120e0278d5088e3071c6494125816204940834425886e1094238446586520c8c54f426785aa10246fb4115881e17e46ac40d581aa2164474850710de035442c8267022a035442c84670a0e17e44374115822a204c06a846510b10a96283886f01aa216415288350812120c1be837f104a150c314891d10c2141c43780d510b20a9441a8409022a27b47318e708907141c43780d510b20a9441a840909050b067528542854b1bcc15288430a0e21bc06a8859022a204c0a9840f0a8618c42fd8f050c6e2092152c50710de035442c81151026100c291853d0c5e18c42b485fb058220941bf8469054a138a160c50710de148c06a885908061714160874c890704542d288128583141c437853d0c6217ec06a8859022a204c24180d506fa0b022e2c1151cdd141e25a8867097a141a241c46908cb054c37942858996128211bc285046d10c600584d1090504562e2886f08ca210c29180d510b2100c4278431104a14f46bd86290c620df411a85fb19d6256c5d1832f01aa247408a84d10d6e1d32218c0d510b210c4436837f01aa21642328843080635ec42745d3891612fa232c0d510b211942e2826710dd141e26c886c88cb171443785070e9a11946a986290bae08d4427844101aa216422383c51dd9119641284650b8a21ba232c0d510b210c4436837f0a8618c42fd88e908c9141e2e2886f0bf2141a2e2c4311d65141e06a88590de6053c47484668863035448e89a5109e141c421843101aa247442c84450b8a11941be89c88b8b141c42180d510b20a0c2fa8cf312f9141e06a8859097a21bc13385068b47132c1078bad1105141e06a891d041e12e44308507097a21bc26584b310ce374423e86290c0228842468171059e07b404088251a06368441a45078972218425e886f01aa2474265820f10b21d3425988670f1a374431486310c0217ec5108171179207b467885071391150614789a48a0f0df41948325072a241c2348d25023e2b121f1c3a90a4610242a08a290c4e177c09a83e28863035442c84050de50eb61ec845285830b9454f891c850f1f4c1fa4267881e1bca0b7c1530816119a080c19302dd035606a886d0202168a11bc221046d093621d8a31055d042612681059d9609c2080c10108861a4c34a8d631c0a18a41418235020a1ffc1438813056209e413387bd12aa0404221844f1086352442741058202110c70282831ac604244098ec90bc2089c08084430d261a5421d827104de04144278a3d0556210c1d582c08213035443681010886358c31785690c5208d42eb8e050506042421d895f09c60df423c83fb075a10ec0808443109e0f161d58d470862046605f89ce821303544368d630e9a0a043de810108861364433862f0ad23814141895f0562138c103837d021220d4427854b0c5208d41d582ab0862144c27f85070a22089c08c85c5173e12ac1818842821310dc72141018f1a040443083c501aa21b42ee83fb131a21bc6a9862f0ad2138c0fd86290212204c75587bd0bfa209421c84d1174a146c4d085d28bfb0fec68183ac8ba71d344c6886f0de6040443083c50bba0fec6a986290212204c34986950a3620d40678d03018220944c789871316174c12e4101931a21bc3798b0d0e9a04042fe4b0d8bba2c342678519087637142ab83270f4604e40864ba583f610e42ab81010102361c4af4b0d81aa21b44c6886f078a17741fd87bd1d561e32084c0d510da263408449a181021f440f6498d885217762ee886f01aa3aca2eec6f303961d3428f85dd08e51fa6181853307620fba2fec51f0a320a043de84cf0aae177629f84370c5220d442785d7081a3bd2084c86f0a3e14fc3178569078a138c06a810910d9174e149814a8b932e9415945a585f61e321e2c37d078a356c41a459789a2374a1e2c6f306fa035443683bb0b2e11c421d84390e9a033c412884f018209ec3ff83c50bba18c473885a517f2112c4218e8b096a0c0c43783f119de3b2c77787e88b4b10342d1c5a310dd0f161d58d47078a103416a886f097621822cbc429083a21bc42186f306fa37143a680c1173d0eb6211883485d3101c2fe414585aa3474174848c81ab12f443780d50ba618bc6a983fb0289035625988670972218423e878d097a21bc1ce8e3b0f7a05141fd8423083a0c7c41a884311d6)) (q (ReplayFast.packedGroup 6 0x11160068998884f00345a84425801a2552210c00d0b99107e006870e829700340a54373801a377a1a0c00d14a10b8e0068372854b003469e409b801a026a12ac00d19e900a60068028848300346764233888a29ca10cc1531e0906062cb849082fb1344311410b85aa099c27684ef0b961232074cd03137d02562068094812f134404081ea812b340c4f74059847a065202bc2e30be1006605780de802f2c74554400d8032003425a8675097a136433b400d801a006425a868e801b003404a8019021603a46d48255031612f426c86a0801b025404b800d0032005c70c80d10216107c02c80570cfe2e7443f40978a62006204ac64b02fa042c0068017012a032c54b81ca812b042c04a843702fa0f5c00c809706361164212409582fa1a04074801904aa005c00680d1012a2e740c08401096a199a0c0c69d00310256006801701a202540bec4210031042e00c84270886272c22b40cd856e0b6a04ac05900ae223a00cc0190cd5022e22181ca8033192c00c851d002e003422b86b301a21a1c345809708aa111c540405d880635ea02dcca3165e0684664401b833e24da00cc0e91ace016c02c8057012a0e7400c820f0996321400d85c90bba155c57b821909fe13dc12e8df904a6371414188f70886198432a401b81d212e4045800d087610e404285a28033025425c8017021602541ce8439086e2d3c20e846b087622946b8800d00360bcc00c8181002e033404b833b00ba01646fc8dd717362f545e98bd917ae2ea44b58bdd06960d02085c0951ace003400c810b04ba05f457b84b909ce375c4ff85568433016c02b861704322aec0cf8abe843306840d28bde8217042c10c800d002e032c00c817d1ace12e42738dd7046637e44bf85568467359c4614219801a005c08580cb003205f41ce80970972375c30b8df90846273422c8d5a82170e74074805b00b2005c0068a3101a219442a884ff09ee0a9412982a909d50256119810b0cc6194c00680950116086407480170cca090432780d109b9193e04b805d00b2108c76e864e8cc710ec33246539ace017402d86530aae13dc27d85191ccd198602d805900ae1ac432d899d034624a232dc0eb01ca2492329c0e90466042c00b800d0ca607540f08a350cca249c09680d111de108c5098657863611e2329c4cf01d208cc0858017097e1994158828f0ca6359476946559c0a198a329c0970846311c327c459039517266b3800d003224ac33642a580b6016427f84f7049d08ce119867a821708cc33d864b0c9e194c2e4800d002e043c065805900ae0a940858b9b157203ac5dc42a5821e1aa42118437139a273c34c86970d1a1a0c1678523112a0a92085c00d002e043c0658d670116016c02b8657021602142688557124a06844c1410b81d2005c087805b00b219540858227051e338425f4655801a005c08780cb12d6016c02b86548caf043c045805b00ae005c0068d710872021432a896a8b93003400b810f0196359c045805b00ae146426789d10aae37e46b88439010a17244b54655967206845504653801a03a400b864f1ace00644958183099e155c6b88eef04f619f2327c2810cf1185e02d805717962ae40d18bce8b932a845d581a10ec9137604a808b0432016c02c8057001a0064325817d09ba1ac447b455b97be2afc0d08bce89bb1a5c0fe8678878707ec30b423393fa08cc21183c3002e003433943c384661074118805b00b219843318655178218a431785690ab60f0c32789da8787175c211841d07f6195432983a90b9211d46e284af087213741e145c98b9203a22adc66301d2110c5128e04846719a432b866104661364559865a846719845e0862719e618bc2b4852500ba016c02c86550cde1a6c6158cb719b208cc1f0855a8cdf03a421b84790b930df42e446698cc6195e02c805712c119466b3808b001a249c716866e89bb1a6c32b8d1d09ba194232bc6690cad1a6e59b865507fe194a337c899010d199e33786a70cce1a6a33fc05b173a2faa333c05b00b2036460d805b00b2015c06c869f159903a634089bd01d1137635186a510fa199a074c67f01d219ac02b86ad15fa2d5c26e8b108d5b1ab433581a309ba2eb2356c0e91c1e192a33fc019001a060c33f868081d3192c340805900ae006449d86ad108603a249dc4dd0c9619ac02d805900ae228647b8c2101ee03b4357819f15991ab649d867f8976098226ec67f012a37f445084b90b7228c421c84dc8cff192c335867f012a017402d80570d16054c578840f081603a45938b0d11ee37f427388a1097a0cb435683cd1be92bc633f864b0d16054c335805900ae2bc44478e0f161a06846334bad8c9619ac02d8bad01de325c0d08caa975b016c02c8c0b174b06846084b0d8d02005c5308b0d04c12e8e6c4856d150d2ace02e80590a062aca5cfc0d9180903a602c805712b22b240748ab696af016c02b81a5033e2c1a5a7c4b909b91a06340864a969b10ac64049db93b6304a340c05900ae005c0068681077603443cd468180b2015c34089610832108c22b4b37881a101c35345498796197a296c52d0a912c3670c845688431084214845695ef016c02b8688958b06945834ab380ba016c76c4a97812e1162518c4371dd528a678187b8944310fc1eb487d81823c022f6c51b0bda0f24241476590fa2cda08bc765022e) (ReplayFast.packedGroup 6 0x18041dd843f11ba13bc11982fb09aa0df411b821918560c7c18a832b184a309c56880330c3a0adc2db8d230b5e0b6c16f83451af205cc0d6894c882f0c840b785250a7a18c42fd86290c12105a22bc5250a7a18a430488d70f11105e34387870f1e1e240a988d71e0a1dfa190c16f09ae205211bc2e5153d080e06480c708ad05be25c816e83733214474823714d905be1018e7704061c641908efd0dde20c4292853d0c4e177c29d825f037220fc0b788f110a905be292853d0c6217ec0a9816f08d209dc221837d0ff601c4542884b104222942b541b98dde06e4425432184061c64292853d0c4e33cc29d825f06422204265841710aa19e4728432184061c64292853d0c4e352c41f86af0ce6220211bc3210f29080e38c853b04be08dc37387ad0a76149429e86290c0235e46e482cf07b2080c13f8e5b1ce6152c074873f083a396444c4203819e05c412f887f19022ef4259832b062a2d6c5738203031606946358e3918ed1eb6292853d0c5218046e482cf0c9e21fc33d46e791021c643d682370a76097c47885250a7a18a430488d70dce09dc458881d103d1b9e37380e90dc9207e41780e9103d2076292853d0c52180430488d71b9218c42fd81531b3611a4221881c91631fcc07487f0903b01c445289f3103922961a28c7e90571e04074877e8f5b08dc292853d0c5218046e482cf1b4108de38c82370f5a149413f882b0e86036435e482b8a76097c452827f1cb639cc415854b01d2226439f48a590fe2d323d6c51b0cfe10dc72d8d41023519fe29d825f0cfe1a0e13f86bc8cff21fc74484ad81b2038c5ff42378e32149429e86271a9618a425686830cfe1eb40b682368f5b14ec12f84cb0f5a30bc4528e2d027a13aa452c32b0f2920ae07189a68cff149429e86290d06182429d842b0cfe1b9c074834d11ae1b92341c683105519fe29d825f05d219fc51f8baf116112b6292853d0c5218046e482cf095a240c1a64237914a08dc3d58e3f0ef5240e26588e8895b1c6421f85250a7a189c679853b04be0d342778919120612b437649198c4e33cc41e82491ca1240e06c89a9050923ce0a7867a91e310743d6ce5914da38b23bec77d02ea1eb2474cc850a1608e238cc4b30e31237e13f8738882f321420b8a6c844308843f748dd8a4a14f43148601087e34bc1678dc90ff1235e77f847f167e230e0b882cf012d1a0e3048eff08fe2cfc6818171059e206c04b816d0d0519fe1748baf0cfd1bae211823907660cfc66e86e506621baa45bc42304720ecc19f8cdd10360cc441d48af812e1f6a357c6ef046e1fea343c6af023517b626485ec821710240854181888206021e4c3c90d0d1c8e2a787228df315340f686f903d501062a78041008604c2222c54b0889086606c8219108913be5d784ee8433206c10c883c914b09dc37048818c0a0d360b686a4812f025c1a685e890ff09fc73687468f8b2a0c06a46cf84fa09dc367475d8f8a1d7243ec4cb190921b600a807f00a20db2421c53306060ec420c83908fff05c477f47e987f611e438247d7860614cc1d88bf513b1176e21d85db124d0936211824c8f53108c1da82e88d3f002c34f47a780161a9a119c85b0dea21140a9823310a11d6640a8277100119f633e880e8e77135c06a46fd8dfa0ba4457421d9cc203520eec1dd04390ed60708baf076a246238ac4190fd1131626288d7081a1c52351c6a30e761cba369c6d305021d0420487468e7709e439d471f88420aba38ec845080e1bd2389c27f0eb11c3e21b86a88bbb152c2ee470d88322762339c51b0996152c46d85dc896f12dc33943f9809e04a2184c3f306120fe2385cb3916b22d0461f47098e1a111c47946e984f21fea359c72905021dca33bc8dd0ced1ac621f86a88d5f002c35246ad8fae09e43d446a98a660c0c20c83b117ea35321dbc025076e0e42353c7fb04f21ee2352c9690f4e1eb2351c28104f61eaa350c42105611a7e3df869d84f22002240c51b09011a6e3df82810e9d1a6604f89048d2f012c02781308d2b1eec13c82810ffa002c3a5468f8e3e237c207870a8d1b209c06a833110a11a2e23c839f0c251a1e05a865e8133023404c83a480cb01940814683901209dc3fa46818a6e0ec41e8467f962a2fbc0788c8087370e6c1c5809a8cfb09dc3fd467b8832320233cc447109519de38e84090e1119d6170841e8ce723c4481466f8ef609e43b9466d811e1152335c227051e3bbc51a8ecb11010f4628d85150a9e0f42032c0650d2919a61c783a101350a5614a809a8ccf15c40f5466583ce23a40f4466381b6032a330cc4107a1061628f81848cab19543738407105519561ff840d0dd1194e170802887c711241f14105820a094a1e1c4d7116d022e21d851f011611e4141837d07860ac2328c2cf0c9f105c3ff464b85663614157424d84ba093230bc081088204b2126cd75049a072a045c08b1c0917b61098d448bbb0a1400545cd880608ca240c3b1090106ae0d5894c8b971abc2e58c6701de2fea2e5c6af15c117262e485cb068e0d145c645cb99aa0d2c5c74017802e2ab41a2834b155517265c88cdb0692335a2d1c25d056514c604f821a8a3b346c75044ef9c9e04aa006c00d0bd9120e006848289bb0034436424d801a0932246c00d167912160068484890300344a7446b801a1c4a22bc00d0901))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd41018992823339f408c8d468bbf097432545ab81aa136c34a45a9897215ae39d81ac8ac71b8413d86bc8a4b1ed414087448a1f035426a878a8a0713cc2068f0c89e71b3414086bc898b0a043db44af8a6e14541fa823f0205070620b8905011a0702256c1cb064a3712252c447022912565f18ac303422f42247c4a50a0512362b8832906cd12160358067011202443de4021803e0084244446b88d61b7223dc71b06621c0a1fecc8f1602067c58741dd9a36242a025c04b03b90ea61d483fd1c8911ae36a86d7080e1f220fcce39033607e4158437786ee234a234cb5f176225aa1b1c2d506c50fce014848d015e0fca1e1c905120e023c1e1445788f626ea0a6c14d08ae054c3b444578dfe05343af429b853609ba227c4c5092905460a886c485130a2426c8708882f3b040f3414d829e053445a41518e42054437f43c3827e0cb21e0c3ab16850dde16a88e6854b04cc09a863b1ade1e7a012c37707220094592428d889e0a92105c28d0d8100261058008875f38440d08e0c874f062c361437d8d921b2c5f8434d9572067c55d432196a62d845bb420b8eca068438541bb84160aa40dd826e85f70bec70a8afd0346325a17dccab158a324216fc1d115150a5e1ba8472851323b447a844b0e0d09f621b8429076235342978c9f06162fd212dc4370b7108de520848508d508ce1a2834b17290876035806703d5086623f8895118635e20e4c3af0ac625320dcc22d036e05ce572827482df03540b781730dbd05be0b9816f081a06e40e4887704fe1d4a0e4c1b902de103c2038173039208cc10c8221043908ce43c887b044310dc77441c9837205bc207840702e6072410c821d0c9e0b3c28f88950e25087613f87568433101c13f8754839321e443d870f0e4d06e60b7840d037205cc3ee41b982de05cc203843f03723ba43ef41b982de10fc0b98407081e06e40e4864f059e34e43f241c9880e1f7a0dcc889110e1aa469783c1111505ce0e481b902e6086410e41738372072410e817304fa136c25786da82e707240dc821d0a4a14fc314860102e609f436c847f11d61b4424886ce843b1b8c0dcc16f081a05ce0b981c913c505ce0dc81c902e61b8a10cc27f04fa1aea0dcc1c902de101c20781b90432087421b8ee902de0724203821904fa1eca10ecb1705d6368413f827d0e6908660dc816f081e101c0e48233051210fc3ae41b98a4a14fc3148601043a08dc0b783fb043a101c10c8e890a76096c37981b8843b0724343421982de103c20381c9101a149429f86290c02202432782cf1b9218120e4c21d0392086210ec1c902de1034739821d02de101c0e4843704420a5c77484af0972210426a8844852f149429f86290c023a2432782cf1b9239da110c21d02de101c1108233886e3ba44044221843a05bc2038525046508760b7840f1cf207260e484d709b61bd425986f0839308740b7840d044209dc3f981c90a3205bc1108297087610346a08eb6839305bc10e82770442103429d825b052e1fcc20685250a7e189c67986290c12152c418847f112a33fc41682cf02e2394426b8097088620dc40c81c91c5a0cc45314297881e1034417422182de101c1fd843f04420a5c21f8ee90d0a0bac4e882390192143c213817916690a5e7748e9c844305bc21f8221080e149429f86290c0214ec12d83fb0de606e411bc64f0e1e0b3c6e48e9e8373149429f8629046a0ed441f881b0372225427982cf04720ecc41d833f066233dc09d8c288443103c292853f0c5218041fd8e9d07620f3c1678dc910a90876371816f081a201c11b816f081e101c29d825b087e088414482970439088611b82210a4a0b7c14b81b9078622e214bc6f30a3638b44d682971d72040a16fc16f054f103c406423782de1034403854b02de103c203853b04b6146c21f8237051238b410ecee9095e087426a88ac85133ba445542378a4a2034119c80f1012194444a41b98a7e18a423f88950c3e0b3c119416f81aa05bc36f81b902de16ac3ec41b9846e06e40b788de837306e40b7865c837312e40b7865d02de06e43f285430c521824300847f091e37243ee8171059e340c45741b98a76097c0b782370996150c31885fb03721f8c0a989f30fc108de0b787d8843b10dc2118ee9076a1bf20b9c27d0d9905be26b817302de06b6257821c82e705cc0b78e7a82e705bc3fc85250a7a18a43008d7902de08dc0ba817309ae14f431486090f7e06b441b41738a4a14f431486011b920b3c0b9853b04be0a9c14486ea854f149429e86290c12235c1a642898a4a14f429d825f02e618a43008dc9059e193c3d488b6846f05cc29d825f0d8e08dc144845706990a26292882a846f149429e86290c023724167864f0f521e0a119c3a7047107fe0f58ec503d905ce0b981ff04331a0c37141ff8a76097c0b781730466086411b80cf0a4a14f431985a910fe2ef443781ff05120a9a11bc0cf101a1cf40a7880701822ef210cc173043214ec12f887f0cf619fa119c6b9190212fc195831f062a127c5738c7b126231f210cc53b04be1cf4406814f19021064256880882e705bc19081730a4a14f431486090d8e1a1c37a86ef0dda235c17d837f0dc905ce20b83210a7605bc12f868702e6135c292853d0c52182441b8863035b03a446b882682e709f413b85250a7a18c42fd86290c12) (q (ReplayFast.packedGroup 6 0xaac21c84d11ba6135c3008d7902e201ec29d82d080f72efc2fa807b13920e2c21089a486cb047c06a84d71cca0aac1ca89c8823f047c32284d70d3506ee28f80d51c6a187a08fcd630c6217ec31485d7055606ec1b286a31a3214942628f0d0da6047c42c43659ac618a430083b283770aac26484391b020e5c2f684eb06ca1a8c0388dd3076a345c27f802703750ed603883790e3d0ece24582d79c5e35e43a6411f898a047c4f941118e9e214441b885b081221646ae811113e50b4612e80cf10de261a155c0d7054f05c428f87c4851f33f406a427f8a2608e20e0c47f01a9035e06b85a91cea01742d4880f01af017406b8ede81f307040ff40d78556017472a8227054e09fc73880d70e86148c48f83b505ae3a6206bc05d054e09fc1d98e99051e147c20c83b104fe39c444a853f0cba0b3c31885910e1a1624168868310fe035c07c42a78556017472a8227054e2024291891f1ce20ed440682d788062cfc29e82d70c4e33cc31486090806112451e897d138617cc1418a3b12990ed648f8e730a36046c72a84371a823aea153c05d076620340858e730a761b8c39e82a704c223ca1d9c05d1ce2147c44a82cf05aa193c73942a7854e1b8a174c64f08ae36ea168c747081e1af2155c05d02dd0a3e3a0810b0e7d09ee211843708f218cc1c68d2f08b10406243810080af0ecc02b4177857205da133c69f0d3509960968de30261096e13d873883fb251c69a41c995be03a651a81d5051d0176074805d039207f413280d504b6358c31486011b920b3c26b885b1b423a0c42284490c822a5212dc25b1ac109960fe805d01d207246b18629046a180421d826704ca03546e484d7059e193c4a5884508862f1c3fb426783fa1cec41342659ac618a430080d51d223b3a0fec05d01d2099406a41859de606120e4cd630c52070c0fe80d504ca358430080d51b9235e401f82d10ca2098c26b885b01aa182411a868d10a207246dc42659ac618a430485fd0352136c4a68d2d06623be212dc4d710b6042c41b41fd849a07f406a8d630c5218046e482cf0c9e135c4228e650472144c13341fd849a358c314860101aa135c4138e91106d03a602e81fd01d2096c2d4882101aa135c43184cb041e17d4142857110961fac19887cc81d316a44108d630c52175c41880e910aa19dc4258d43030a0d143b640e98b520934074425b8b521d2412d827b0ff5096e06a85410ff109361ce89c883fb01742d480e90a7621d2074c73b10c5022e6bc80d480bb03a402e8d630c5218040fe85a9049a022c12d82490efd096e12d8d630c6217ec13287870cde17743c2878f088e1b1c2078e4884cf28f4428425b9ac618a430082490d65022e0fe85a900ba03a412d8267084628c4045878e84cf0934132cd630c521804124425b8b5201740fe80e9049a358c31486010a3e0a043948e2f186233fc16784f10c9e08e43a185130e8a112c15586a2849b1ebc12687b7092610fc366840f04b61eac06a8d630c5218043138cf30c12147c6e482cf1a5e1ecc4be844904ca34c41a2894c84b71edc2ee87b5076a1efa126c24d084628c404587be849b358c31486a30cd63bbc33c82cf15ca273a074c1fd0b5203a46b186290c020ba4124cd7f01a903a628f87af0f6203a420686cc83fb01742d487b9145207f46b18629046a1ba47778821106203ec4258e7d01a907f612487891ac618bc2b481fd104109262d4843f0846022c2dc886280bb099c126825b04921acc3bf87870cde1774358878f0f060dfc02e8784876b0dfc0c242498b52093413382490a3e1abc1da42498f5e096c12682671ac6189c67987b704921a8c35686b10f661dd43d5424984b609341338d630f6e18c42fd853b09261774358846b049239243df44938f6e13cc39784a50f690ed63c488211ac618bc2b487b9145207f642a81fd0dd217744314267849a16a413387890efe1e1c085878084cf16a4126851f076a1abc13341fd83fa2182133c5a91ac618a4300851f0f621ebc13382d51bfe124a1dac7a70d2a1ee2126c24d0b521a14174cd630c5218043c487810efe3a4406a424d84b6140c29d824d05d2147c2d486af14510ba629d824d084613cc29d825d0b521c3c1da82e91932101c3d942e985d2349a281c5a90a0614ec12e867a8a07358c31486010a3e1a543dc867f0c163c3428180e88d2b358c3148601145230c41408f0d05aa1cfa33fce2f0e62124a12dc25b0d2a19fc35946958a3e16a434a86a90d5f38d406a46a9885a1eea34ac85f085b136c06a425b885a096c342c53b049a1aca12dc5a9085a1a1429d84bf07f6096a342c42d0d0a14ec12e86a902ea1a52354c42319311a5629d85a9085a093434286950a7609746b186290a3e19e42798645059e3bfc3278d27175e108c174c2e90f651a566b186290cf20b3c4e746858b5214ec1268a288cff002c33742ad84ba0ab2216c5ab0a760974216867b855e0acc0f982831aea381422182551b8910b629d825d0a0619ec279841d0656038c216467b8b52033c29d825d19322fbc3cb82811c5d19e63008ad9092638bc14087ba852f0a5c23c467384ee20120e0c0490381197673884db1d990d561aa80d48caf35d412a82b48ca3135c732464b887e0324098463b82060aa43ca410184520402147c28f056118ce18f86568c3f135c3c74203887e) (ReplayFast.packedGroup 6 0xc9e3168039069610d2101c637077605e4001831706162bfc6578da1006636fc16189050ade32cc2e485af064d03361dd8003079632bc1018343019a0ef63098afe819b05e40198dbf0ade16bc066850c84070f2c65781c7196a0eec0bc831519620adc1de83e915fe00cc1018dbe87d3000c30943bd879632bc001834b170a24141c3cc6b070b048c2c643139b7e0d1415c82039bf615ba0e3c31b038e32cc1018caf05720eec0bc83d91a5e049c5c2803906920b6c2d685b31b0615dc534890919620c4c57f420382f2114c35a8cb8838f3abc0e38202864f0ae416d430f8f960d3c25b41c7838e32dc1dd817918d60b9465785f1056e0ec41de8cb9070e11420e6c13b18a906ce0d98908838f0d0c1dd83cb195e0c9c57f803302f20c3c0308cb10ade16bc066417982f231aa0dfc1c3038e073465281bf19190bde06780cb016a0f3a111c423019d05e6001817915fe088c60980e50c262f82122c34b0ecd088e0bc8aff00060cac65b80f30c062f820bcc05f01ee32dc0bc812e824325dc486409f8696088c312409d8142304a001c09d0006028404f8c12814304d4635409f848a02e406e409d98d6022609b8cac800702745c28121196e000c57f8c6b01ee028465a8463013e329c53c838505ee32bc635800315fe12740448a15142e00bc0188be1191a04d460983ed07d2120a1c2c38909390bde0908cb700062bfc04e8b8518d603dc0508cb508c6027c6538dbf0aee169c48e409d813a31aa173ca15142e155a04ec00315fe00b40908cb7093a028465a89f10ade15ec04e8caf0cde192a04ec00315fe048465b802d13e215bc2bd80a1196a0d2c3128e1b05cd000e00183171961000e04e8b85024232dc24e80a1196a0e14657866f014232d4635809d170a048465b86350ba2173c2ce857b1c362f84328800305ee19d61ec817b87be05ea328c09d170a192c635438598d602745c280a1196a0d2c01c86350ba2173c2ce85b10af62b04066899500ea304c1dd8be1021e1cca090c32b070a0c54658849d024231aa267c3d90c5904865c28aff014232d426785e902f217440908caf0ca20e04337c343068e19ae6038cb28ca3116c71e464b9c360b9c03a4121824222722f4c3e50a0304d46094385893a0c5404e81790a02027c653809d15fe028465a8cb1006601842b685770b4e13840508cb51b0618b41ec89af070a32cc22d8ed68b1b04cc62a417998d605e457f450d862a32c2280c31f195d133e016805f0b3a36b448489f1178603c465b8be1015e00641ec862d0a9232ba24ec12f18d50b9e5f0810f02262b9462a42a5820e3152101c311196105ee00c8c1282f32f0c07883e500322f82050c0a1028f0c9465b412f827232e2050c0a7014a02845c28c6b15fe00b44f8812f0ade15ec653808d028e3154089847100e632940e1899e828f15bc2bd80a7194e029457f80a1170a31ac09b8cad026a304c7658d73021e11c41368ca4825f15d42d0856f0af6329c3448c8d0b1a07340a38200817b0a943d1406d80da126c2f4817902f628cc30b80b1017a0e546f7406d80da11040408203099e14642ab850b0a02142428686f90b821274011865f025d01b603682e70bd1140e0da81e8893b146424e854d0a290aae53b86970556140c0c142ab855605fa322cddd069e1bda0cfc19f05f518f60098d068ba7174c3c84627819209022e9cd370f8113c60db800a8867358c3148609046a111c1988e051b7210cc14184f101f6393413944df96460f7456a438399820f7460b420b84161afa16ec5810b4e15f42d8859d056e18741c182dd093e137c2e94483815e0afc241461f826204b40588c0e8c171df440744c780a601340ff4001999233946698001165d06fe0bf8519098e182c46d81be8c17002c0df45f7860614cc5fa4541868a0e021fec3fd19a50d4e1a8835287fb268461183db183d067e2a085f70c16067c1fe83df1599182e57c83df159517de64781a5034630222e2c88f12b217dc2e280f3159117de4ac8835156d17b66518cd3033e33222a0c54107be302c5d28ace8bbb0f8459745b991420bea10dc0910112085431e821a874f0e9c35f45ab99362c6c0d08cba8b13065471c81e4899b133467c454187fa325229ec86f09b22d6a292cd13131635a412542ef985a34d208bc1171892045c5b18bb484070bbc101439b9bce026a1b5c39b06d5140e2e08ed289e7139c25f44c58f7e05d43c744a59db61b32249cdeb067d0e5e20c839708d7032417683d488c31d4440144598f8209e4401441782d6105a22bcdc901a9112e225893e886b3884066442189a2077c06b4403836e33ea1dac07d0c950ece0358824872f19d4213436d9abe219c59d434f82de052e168836d05ca01ec1b682d102962a7c2f48395069d0db603d82d1029628cc0408441025a02c42688ed10cbe0db21cac31f064a2a7a0a5c14b01aa0e5c26b8394872f12cc0a585aa872b1a7c03d4365815e3b4a19bc4611bfd052e03d8d7505a211041b2808109a204b42fb8de5066e391c103814a86cb0b4403d836507f610d21b2c07b0a7605b42ef42d1854e0172013c0271d290a3e0b8828e8557078c3e8411f82fe017203dc16f023e0aac1b2807b087a134476a407b8556358c08f80d50c5218046bc817106ca01ec26b86310bf608d42eb81111ac618a406a8365023e))) (q (ReplayFast.packedGroup 6 0x216c05a80c5108a01740b8898d01a90316056885b0dea103c2a186290c023684061c2cf08ad02d6056885b102a02d442286f502a6103c2a186310bf6119c2218da10e2a0b3c2908868816b2054056885b0dea054c2e68850815b02b438e80b510c6193c167851f016f225406a40b584421c74056c8510142147c0d688631aa60d3c056875900ba1ffc06a40ad8c5218042a5822705d228f442240a1814210f428d869b0b2e3992050cd630c521824300851f01aa02b40508862815b1bcc03682668157182430080d5014308643df84910d3902762eb82351ada0f1446a4089809202c409180ca810f2f745f681a1158d01a616283ee80af228c571404b8f0605d43d9403d887210ec06b4035981a2bd40758c5e805b193463c40078ae205bc002c86b000617243cc818b1109000e63581390112027465b8cb9005a32cc02b8be10006001c1ba8005195e00f41df82b9006a2bfc03a856f0b5e0b6c1a48b8500ce04cc09a8c55182635cc05b829501b900d61948006800b001c050805717c200bc65c8003000e0dd41a08ca5013a32dc4f8856f0af600145c2811d00e611c40e18ca703e63642002c56f0b0615b42ca805717c200bc0018375068232940168cb302f2186c2f081c3021e214c00280c2800f027465b802d1966015c5f08179000632d40038463170a00d457f802f00d227c472e8caf0ada15dc270804d0b2a169c6538451010e2a3402581c3194a32340ac8852806b001c5c2809d196e32d465c802d1966015c5f080ab19620c8c6578345006a0d144ca40ab8006019c0168cb306f6026c1a081f3194a329c27081770155027604e8cb8800f015c5f0811d000d027604e85e908a5027618f8caf005a32cc0bc845b08de32d4034832b15fd00b604e802d1709027604e8c6b067a0de409740ab861a32ba04ec35d06b60b9a01ac5b10ba218d2016c05717c201bc635811d000e033462a850106e225b419e4007806a2bfc0038cb5005a31aa01ac323000f32d465786250afa16142ce817900ae2f8401a8007196e030c02b8be1015602b46098c550b8630b42678cb0800f18942be8585077e03140038244805b015c5f0811d005901a66df8dc70a81015e0348cb100ae0c4465a405787d22bfc02b8127195d01d601989f080d3015c0a38069013a01d421b83cf016a041c609813b0549041e04e8075086e015c0a383cf016a193c06f407580ea000c04e814700ae0bd41c98613065901d608380751825041e0348ecb063101d60348147196e015c657809d08b605e41ef862d0b76179c09d841518aa035c0588e3680af015c65a831d15fe01a42f08b85061632c40288179121215cc2f380750776034c05780b1039a304a03ac147196e01a404e845b02f230d460980af020d015e1858cb100d205e400180570ba236b40d98cb300ea2e1448483bc80eb0d644824057861632c402b81bf028e32dc0288069013a116c0bc83e915fe05ec03a8381170a32cc1a1890905e615cc2f3849b01ae10541ed8326837f01a44094075813a116c0bd8075070106ce0a38cb70b3a19d45344057828e01a400181bf057a015c6598943170a0d1c0d9832315fd06fe1dd8cb100d205e4001832315fe06fc2e88dad12122e141728904837f051c65b809d08b605ec1c08b85068610420d9c179121215dc2d3809d08b60e02083c107063105ee03485e1196a000c482809d08b611420a3c09d00d2088a093c069013a116c0bc82031b7e371c1c0406980d20e1c5c240a1863a2bfa034c10f014232bc1f48aff18d601a465a802d805a04ba034c12718aa31ac1f48aff00d2043c0bc8003121215bc2bd8139026e32e4656837506820b8c6528471194d049e037809d0876277a066c13318d502860508c13021e03341a1834b069232d47578cb2819b00e40bc80031136180c57f409d942a285c04e80cd06a605ec087809d019a0dc40bc8003074a049c5c2832909d22bfc65381bf12f1049e04e80cd06e2049a066c09d019a051a093c049149a049c17340cd8006071c3018aff196602740bc8311196203345c281b307b20f6c4608cb8819b0e1c06643198b1a31aa066c049019a34440e3ccb3038e32bc04e8c13064a0c441948cb719622bfc1ef803314d216fc2bb89f118d5071e04e817906320c741838cb715fe32c40e38c1307be342465981b3170a178409181cc838f0334784409d819a071c65780511e0e027203ac347170900b60bc802d121215bc2bd807514ca0d0c33541c7893a31ac16781c7000604d46098603065a0dec68f41c7996a000c1de81c702f5080e0018343069624145c241c782f20c7c6578c6b021e22741c28b8482f7033c066c0cd196e071c65a8203086a32bc1e58cb102f60fb21e5c179062e2bfc6df85770b4e0f2c2a0896f196511461a1838087db033421a8caf196e071c65a83bb02f21144658831715fe36fc1f6857288a310d465780cd196e071c65a83bb02f218b41f685ba886b080c0668cb7038e32d40bc830b196231ac231817b0e2110460bc89090aee169c20883db197231ac31a83470b3232ca208c179121215cc2f381b3082232cc22e83278b3232e2101c0cd196e071c65a83bb02f20f641018cb1064e10d46d04327838e03341018cb10c6e0f6465b8cb5077605e40018905170a0c9c657843586462bfc2bc83ed8bce10441e5c46318d5) (q (ReplayFast.packedGroup 6 0x12ec29780251aaa145c06781171c9e01542b8832306520c5c4b580f302fe04ec0b08981017503ce02a831706520c8c2b88d55022e393c01280cf007603ca0b0c96b030208bc152413b845e38ba02ac51705d23554297811700760094067879d0176393c02a84bb097a059c15481ad0d6e1bec24a8161025e088c09d826b176e2ad407b8ba682c3058409741ad9aaa033c28b852f0f3a02ec0d6812f02c2088e43987fc835b0ba46aa84bb019e059c15485170a5e1e7405d8e4f025e05840d6818b04b505860b08aba835b1d2c5ae87e682cf0ac404e877682c32fac07b8bba822f015401280cf022e095209dcabd03422f3208bc025019e00ec25d852f1aaa15c41918329062e25ac0f780f302fe08bc7178ba902762e6a079c96b0386088c19e81170e96062c39c409d804629dc0cc82c080ab009401d81ad019e015404e8301062e12ec0798e4b084a0ac2079cd5505d203cc06782a9058229dc3bb8294813b355417480f3097614bc28b83b703de027414382a91b2a058416083270ae20c8c19487770722059c16483f0850f14bc6aa85171c960a1a08bcb1908d2220c08b40559aaa0ba407980cf097614bc0bf805505520b042b8832306520c5c4b582a503de08ba152c17f1c5e1b0c5ed8bd517a627045ec422f82fe2c643b28b4708d2045c4e080c482cf25ac1b3837d0ec21c0458c8b4708d2270408b405585d212ec0bf8d5501e6033c25e852f0a2e392c02a827104de393c0b382c1062e0a1a02ace4b05d212ec0bf80cf1aaa03cc25e852f0a2e144c1178055072209cc18b8e4f052b17140974287876e0c9c1c885130fa609c20b0ca770eee152c1c883f10a261f4c0b08e1d148e060c0ec8045065a0dd4686845483df393c143418192d605fc0c08bcb17b62f643b28bd317aa27041d341819c5e349c0c58baa82cf05fc6e181ef12e617140628b9b026a2ee202ac5130a2208bc1168391062e0c2c17f82c1088a1adc02a40f3833a059c5f9403b804a02fc01d89d916b612f4152403b897a009429e8d550a5e0c2c18d8323004a12f425d82f7017e145c1dd83b10c6e3b9417682cb07220fd42a783570152393c579829505f600ec07a812e807700ec75488f701e604ba01dc03b017e0024182818114d20aec18c85b7061a2c120c0caeb03022c0218cca69057619c42db8aa7061b055c2b043059606060457642fb80760bec7548b65060a06845578b23165219c45954305998a33046618671170d0a5614a8c530266319a14ac0bf0a760c1457c8afb14d216ec2f3841301e60a52182c0f50826179c2b9880a85ef02fc53b853d07620c644ec42a589b221ba055c6df01561ce212ac5c50ac5060607983a6810b020c182808482572c1c0798ae2804b12f401240ed8b320fc2012c1ad004a0d0a032c5710c3d00962978d550a2e12d417b84bb10be03b40c087fd04f21eec6808d0508ca0204012806481db12d46aa830d106612ec42f88690d2204bc41182d504aa102c0d9843b025618cc34585eb01da0a9212ac2d51aaa0c3425d84b505ee04bc6818615068a0c743e78347036610ec26086230562095410384d2868f257c430434586460ca4260854706fe06fa1a1c1ad096a23f426b88fa86830aa40988129128e363a0fec1ed03fa079219ecbe912d62f9c4418be4864f008c0088d3b08890c7617482a905f629dc53087770b890c36297830c86330c2c1c8412b9aaa10ec260812b0652393c2e2430d9dc60ec40a4830b05590bde6aa81f885eb29dc53042e98a5a12f41aa42e78e7621a2172c4d910890b8e29d82db89ae0862162c0d509ae3a7429d821914621952160c55b069a06940d18bca855b0ec45fa405780ae2ff2076c0f701da2b4a152cc8315d203bc600429598ce2b8407a8bb885232dbc5ba834516e50a3e6e5873e830b19dc0c2426785ee0f5a11dc961025d088e2b3858884430c8c246411d8172047210cc09510e1080e24384aa839b017c1d741c788321f5a0dfc73b097a216a0dac283055906ce735842d0966215a0d6c4bd093e0d520bdc3b1072d05e6104850282ef29542fc41478872165a097c42d0de2035426b84b30de9049e4e3825c823b08ec070411996f22dc41f08b48822311ec3924105844e0412083c3830342137a06ecd270ef103362e989fe818b129437740c18aae13fc13740b5924a21744a940ad860614cc4218419077102ae06087dc8143243c30f40958ad60252036c0d5015a02ac050868f0a8618a42eb86310bf608d404a826700da0442056c0a10156216c41b88511c2e209a055c0ab08761d3c28f80a1106e214474b86f48157025428c854b099a1a3428f8827014220dc42883ab015614fc31485d7046a10bc08c844307f6072a055c5190c921a6a04ec1b5052209ca04ac0ab012a2114050883707fe382431485d7013a216c4378a1a8157028441b8095108a0ffc4318e090c52175c68e88270a4602aa04ec095108a028441b83ff10c6382431485d71a3a209c21c83930dea36ac3a78dc5088602744284095815a216c43180a1106e1bd404a84f5104d02b605088370812116c431810b0a86209c31486310bae08d430485fb015a02d416780d508fe099c04b8110816b028441b84090582218a056c0a1106e102414788628143028405a80ad10b6209c06a8e650866214205ac0b50ad6218a05ac0a1015a) (ReplayFast.packedGroup 6 0x355428b8009037e04bc07e87cf007200dc43187e510be00344104039825e1f744198819001a20da01bc4bd05ce005c09780ff000203f402a84bd08fa051426c8826801b03640c5837f187202ec6624009802e0f646aa80e30002002453b8a610529002600b83d91aaa015407f84bd01c602640cd8311000200940cf8a9306ea04bc07e85cb039a016c08385dd15ad000625a8001001200346f68a2101920a8c2138d5503f237cc07f84f1000200240068ded1442032415184271aaa07e46f9850b094200dc0ea81db03fa0ac2006cd55024a12d419180010012355400b83d9087e13bc012830b021a067c25084e706a90006004843f0002003424d83ce801b0004004850b09321282000c0091aaa005c1ec843f09de043c1dd80ff00aa145c53b817f004e2db40068ded14420cfc28586271b1a128414281e302aa057c0ef80010c4201dc1948317096a38f4131828907fa012403a803b007201142bf8cca809333a45cb804519c5000602a8009067e37b4285828501fe005c1ec84b500020274188828900120eec012804900e6021c5968cc703463342043c10f008901ce5c48ab103462e2a024cb21197e068c6664045813e091415c8a90800312d40048ded1442189c0aa843f0a160a1425081c31aaa005c1ec84ef021e03fc69a8d6504c6114c022804907fa0004039807598660f7c66f4073807201cc2bf857d18ea2c2c6d68074809303fc00b83d9051101161ec84530232011435a832116c20f6c0244045800200ee5aa83df172500361748b6d004e05fc0048d55002e0f6421f84ef0a2e014c0c181630a8a0c8c185810d001a078c0984009801200ec2b8804507ee12ec283832304cd00ee6aa801707b2002409784bb0c2229dc07085c4801304bc0048117002e0f646aa808707a63af401d4087822e005c1ec8d55175e00ee07f801707b235540d98849080a30ec06c8739029e322a004c0ff05d2045c012801707b23554191803b055203cc1768009019602cc05882710ac606cc424840500b500261918d5505d2015401d80f3004a0bb47548017022e12d407f82a9052a0f6451f8baf023a09c4004812b0b56021c105412b87b211243b1408780b6021c20280f503ea04aa079c4b51c7100ee19182e9022e00ec0998545096a355400b80f30a2e2bcc1e48294826700ec19180250266005a01dc01707b200ea099c30b033d045e00b83d901fe114a055c0ab16b6062c06c8c1b182e30545a589c1183103fe08b8d55002e0f6409980e30ae210dc21d80550276110c2368389008e344c00a8599025e033c0ab837d01fe24d20abc73f103234fc3ed413b82660ca423b4133822e10dc21d80cf002e0f646aa80e30529045e2398479002e0f646ec405781aa200426a87fc80ab0e6400b83d908a6145c02b843100aa15c47138441010a01dc6af4055822e005c09781b3080a015c25d817f088235541ec84ef004a172c6938055024b12d40fc4057802e04bc0d98117004a0f646aa8125175e033c31e860d06d2015c20285cb1c5e349c0a78b9e824b005c09781b3080a0f646aa80e3109203965fc8c3b01ca322a08bc133024a045c220843d019e005c09781130366101425e84b50a7a2fda099c113075a005a092c117088210f4067812f002e0f646aa835101c608842e24117802e04bc08981b3080a0f640be884908a62a72089c4391b4d04363e7879f07be1f0a07fc0d9015503f62008405105d03ce08687cf07ba1e7a04ec4b5113d021603280ce80ef15c4477812c80ab03640e68ad68093300c07b8ad4806f061c0de82b0802f005c012c4bd0f1e12d42874017896a01546aa8025002e12ec01b804902e2017c3ef818b034e20fa02ac017108100de00b8841002e00dc6aa84bb004a038c09780850c7a06643ef818b00ee20fc02580551c0e3242042c0171082005c01b8d55097604bc07185c500be015403bc5f505c9015e067804306d901563ef88410f66164c41f4037804a355425d8037033a06642b3819b1c72004c0468084806f15c400b80251aaa00dc024c61114ee038414a40378ae2005c01280370076015459d804906d9015601280cf052900ee6aa80e2806f005c6aa80e30ae2009401b804d1d5216e409740378ae2005c012829511c20f0a00bc0251aaa14bc01d805504fa02741568301006e35542978055004a00ec04e82ad0616327c0928016806f18f4470852f00ce012422a83f2802f015431b852f1aaa009401d809d055a0c2c4708301067618f40cc8311062e12ec308827d00ae00dc00b807701e63194630834b052103ce07b812e80ef32841198c9c806f009425d80551aaa09f431b852f00760274156831706160c4431e819911c20c0419d80570c220ec41dd807701e600dc14740f396f62a945c08b7d16fe00cc0794037806e044c56e8c5118a626c462780f381ee0c4a03bcc65187a31846318b6700720ae42f980fd0ecd015e1d883bb0a7603cc09781b3051e053c02b8ae915c62b6c5778aa315da00e40ab85f3057203fc69940578342045c6368b69187e31bc02b807707d631ca08bc0f718b103ce00b81a1006203cc08b80f7195227c208bcc6d16d20d2463740f3997a08cc662409d876212ec29782e91aaa145c77289d90a9e0c2c1918af303de0e4453b809d0552125407981371776068455b40f3977204cc5d440558076)))) (q (q (ReplayFast.packedGroup 6 0x13202bcd9516da108410e4055842238ca028ce471ddd013633987f080931cec04a404594d609a44c3403986ea026a016c43b1aea13040e58297051a0e8c350402985aa17bc73e40218102249a00fcde11ad500262148008803b0a040e1848b003a358c314860105ad00760e1800b1ac618a413c860104921dea00ac8390802211a003c98f09c22612002c29301350006000800f096a210c05680b9000a0bb400e8e4f0e1e1ac4170800704be05bc0228020800f001431b800f00021ac438a870f08320ec42fb866d1286210c0568007096a393c17589c914ee035c12e89650ede1dc2000c0150002003c43a8001000a0bac25f40179b6a07b200ac00505d6005c6ce84cb0002003c17682e108320ec400f8029029205ec063865906e606dc00a829b011205e2014c001003e3afa010c4dd141e00b200fc00f02dd005e000800f02de246a000c419001e000412b40079a161c52002c0170e1a001402784191b4218dc00783b111c237bc057801f000e0b0c076400784ae097c3278da1083218dc01081c70ace095c12f8637000d007e6d080050e1a0ec420c804f1bde02bc4708017001e095c12f864f0c6e3a8c00f8961014a188200bc41907b2005c014800f0b4500a638680051b420ce4007841907b207440b98029002e177a014cda10e1a106400283f7009e003c1d8864f0c6e095c12f88e11bde2d14057802192c2007e12f816f0222011463f4005801e00a412b800f038e34bc2aa86370e1a3684010869903d6067432780290832238400282c30b320cec5a2801f07e1001634c80d7000a016c0538612805300846d0863701ae003c0e3841907b2005c107891a804334bc2aa8da10c6e1c34007841907b207b439b85eb0476008400b825d0475008612b825e800b0964002401f811e180a00ac02906e63692007c3b10a6e01342d4800f0c6e106400a82e1003e14241e8833f020614dc010830907ea0dec308830709821152010c0530a6e036c03f823f0a49007e007851b009a16a400a85370762147200acd2f0e1a36842a7804f1b762c7c20c83b10cc61642007c5a9009a14dc1d8851b0072003c00f806700421be428a400f807200546d082e1076211ac02480c7001e014429b851b00520154678816904c21534333879480ab0ec400a8da10832021c0078051009a14dc1698637002a368460383b108d60b8402480c7005200e400784190b52014402685370a3601540b585370bc6015c13a812303d613cc0f240578b362f2425f40558a9601fc08182990c0500e600a8da105c20ec42358049018e0154014819300710156007821b076500560248419076200541e7866100a9005602484190c6e16a402685370762146c2aa854f086e0f346dd80750372015c2448015058e01a4685866d1d59015e20c83b10b220c0c38a8d0b183a0cb2024c4190c6e16a402685370762146c6a680730e1a1a040a485550a9e0bb4024821d090201da007c4190c6e16a402685370762146c00780571b7601e46a680730292155403b40798a36015c29b804d0762003c2d48dbb00422c7c0bd816b0bfa014425f4057883218dc026853707621534284854f043a0f441e78661089a015408180c700f20a4c1cd89f70c0601fa007c4190c6e013429b83b10a361644181871501b6003c28483d11d7212bc08180571ad2180a007c4190762164406d8637009a14dc28d8a410b4a0234007817b046e3b2c3308eef0aaa01d2007c4190762164406d8715001e024404980cb0cae1152046cd4d0e1a1554176821d005101fe02b82bd164901d603a80f880af1e543bb810280a30144175807f1dca106c1d8866100a2013402a80570a12223404680810e4502361d8851b089a0c2c2574057809a0ec428d853700a2106c03f86611dca015415f888d00023b0c6448485083e05ac18583f51b6609bc063823700ae1d6413b84d91021015602a80ca80ff014402685370762146c2aa854f087a10fc6dd82bf096a01de24481dd00eb004c20b40518836013429b83b1193e3b8c2f889d90aaa153c4468dbb0c7a125c07c84bb163e129c2478db302090136028804d045608a411384190e1a368404c80ca80a301341158229044e01fc70580cb00ee185a026c04d045208ac32982eb045208ac02682a3019602346a6404d8452089c03f805100a6013426380990aaa106c098807480ff0ec4268807f05e2013c0ff4099876219842aa843f098e276419c80f8811b15540c1821c810f0c2c6e040778456089c6b2407581ae1182039c2e10e19016e06b8261008a000c63d8c5f15ce31fc5b581a106921e62024c31f0a6e036c024405581b614dc427804986160ee2022c14d02a100ee201800a807314cc1818202806f26cc159400d9b9a00341594025930e26242ab400d84ba002625a801701fe000409780fd1aaa0f6400480e3001a22cc229803701c9003600b80ff07b2114c00b802501fe00246aa8001025e03f40068d130026066431085ed006f11240df400d9aaa0ba400b80ff001200042b883d9011a023c0528e3d0336003401b80390976005c07f8001025e03f46aa83d90012038c2b88055004a009c2da813f01562fdc0df4039811a0ac41a0800b053900de60784bb14ed00366aa808d033603fc00b83d91c7a0094097800101fa21242f6400989760ba42a284bd000203fc02a8025002e) (q (ReplayFast.packedGroup 6 0x5402583110636005c01b80470ada360c6c4805f00220114525861d149101160d28333008a187450e4037802a00dc011804b06220c6c00b805902ca364c4f080f714be248c52e405980b215b4023c04713e200446ed89dc80b300442a881e70636360c02f8059146e187451c405f940a187450140599b0600440ac80591496292415b81910aba0f641ef80a91346091c0704059834a071403185750b42080414f852a8097127c00c40238a3213ec27b85171cd2005449980370022146428b855100960e4c4a08059047a079c0118258809700dc28b8519097e254c27e8e53016a16446d98940808b0ccc50f4037864a006424f8015062201144998a0514120c6c00b8a03056e00dc023c01113f6145c543806113f203bc4ff825d0486266a022c077062200440188045149629d40d280630aea168415889eb04a214aa022c31b00320c4401f804514e204dc4f44045856e0114018849f006e00444f889dc808b0adc018849f034a0be201fc49f0022254c52b8a8f063600c40d28a8900c60adc01bc55f0ad9009674988e48033146428b84be802f00644a4803f1265005618880150022146427d84f70a2e12fc12e8261006e12aa00ac01514ba014c00885190a3615440bf802712560bcc1af8016802b146427d84f70a2e250425f8311064a127c52f8a6b0956154c2a88015004a03d44914023823e174a00cc0330062280a00ac04f0f2500462a9851b002201940088023008a0054499812f010e275200ac0110a2e011428d812f0032005400885170a3200642e98045025e011c28b80450096146c41c8847105207040a2404b8a32145c4324019808a008c28b801904c204bc02e804b00ea011c02f807e80eb145c28d83fb02261c5a02fcd630c5208d42eb85530a361e043b9801d095a110c1e287848097145c01180191ac618a411a85d704c2017428d8045025e154c32a804700be05d40258e8707c606cc2568443078a1ed202fcd630c5208d42eb80450aa6146428d883f10620f8c0d984ad08860f144254047872a28cc4fa895300ea03ac4db4019808a006409740238aa6146c2f287d08023004428d80cf0a2e011c13082a900be1bdc0118077925e04dc4a240238aa61544011405f808a154c28b851b124a0cac19487e91321011e28d80cf0aa6145c2a8802512821bdc011c0a307ee15c4023832906de035a008c011025e146c06785530a2e1544011897b004a03ac12e824312e9008e28c85170a36191407380f100ee2782008c12f00be146c06780450a2e008c008842b0e0a27d40788990804713dc27f85170f36049c13040118aa6023423c83150c66011428b80df0032008c008892b04c2146c067851909f613dc28b8551095612fc09e82130106236402e8078811b146427d84f70a2e13a473440758aa6146c6168364803327842a98551128201d407880190049021e04680f1003225fa039c5190a2e0c3a022c0730606011403984fb1db10116043807309fa12a4097804518860cac03a82a9011e02444cb814113c9024607581371355023e03984fd18860cac4948135125d023628c851b01e203ac4ba82f5133501d603a89a6808b0114123808704860aba044c5190a2e05fc066404587b2154c28b851b01120974042832b0089022628b825d025e25044f085530aa203c407580250bd6269a043c08d010e022409e855100e613ec0f985310c3222ea046c08700e6145c12c8a5b0aa613ec27c855102de193406081951175022628b82590a3205fc4ff860b01ba161c1458a5a810f13dc27f8517010e07cc0f885e2810f022409e87a51de208544b9851902fe154c28b82610e5a190c4f0860b010e0312044c0730a563ac429881c3093e0f6428b851b0606098426189e114ce297c441813505fa29744d385b701b615ec32f892d1e1d01ce28c851700e612fa03ac58b128101ce03a80a300e604f41ec85530a3213dc28b851b09fa13a4191817f06560c5c1fa8603008a062413082d9023e028403cc86b0ba61bdc258407580e601d428b813d0aa614640bf86430e5a09842e980c50c1601e405389e1010f03ac07b8153134e29ac6ff83e508e901e627b84ff14b2092c0b740758a2e146409e817f00e613dc27f807500f204bc2e9893313fe0aa44ea825301ee28241f28139141501e609e851902fe01e44ff82a913aa04dc5004079827a01cc03a851b00f2176409e8519018a08c4039840d010e02340448002811b04f428c80c5081a08c403984f709fe0aa4129808913ae28ac27483e5083a289c19b8a2c8113068401889c5031901e609e8519018a146c418840d00f2021e320892e80f304f428c80c50a3620c4206807300f20aa403f81a1143204dc4eb407f8a321e2203cc51909ee13fc127800314d60f9c0d08a5f09461e8203ac5170a3205fc12e894113fe000c2e981a102961e22039c13d00ea01cc67381f10a32146c0cd81970026008c06880791266250406282431252196c4974079883a0fec03c8087062a01fa043c243048e0f9452d855914dd01fe7118443036604bc32380eb01e225d203cc13d0a32145c2e9812f13fe25fc07880e700ef090c4cb4075836238aa039cce703e204f428c851b0336065c009802300e6090c06885c5018a275409a899a80e70f6428d80d10089007e00f8d5c80d3111c1d587c680b706cc33e8e850216) (ReplayFast.packedGroup 6 0x5c40198d7903b228d44494033801a358c3148601006200240b88d79112628d40eb82df00a100c6012801b001a006428f8031006609dc26b88a8806709dc453403185aa02da012c01b1d9d008606b81710115006e1538009001a035c00c84cb0a76006c01882610f2a15c40208d2b03d9006e00680191ac618ac245805b044e06cc06a801b003b2574009401b9032279c009401985a200361a78d630c521824300800909a20354045847f1b9205c4167809700320034024820f0bfa17d402a81a9129a13ac1978361071600840028102801b006c1a78d630c52180404581710c120354004847f1b920b3c04b853b0366004c72a865d1d3614d414182610019006e6b186290c02022c0b8860901aa002423f8dc9059e025c29d843909ae08640118e54803300242458056801303540048d630c5218046bc81711b920b3c012860900ba1324019801d1afe00f4349801b003100ce77d80258e7606ec6b186290c0213146bc87d480330cbc0d5877a8013046c00489e30d4a358c31486010c0e124474885388013004c6b186290c0200241678ad9039e12cc29540098d0e1a9432782cd04fe28f2003c0bd0a9e152c2b88264800716a421d80030ae2176c493868b00862e62001c019056200e400482b3000e35d413d800300ba00941ba8034800710ec001402580720ad4004843b00320ac413d87e9017a00cc22180070506219410b804506ee009416a84d711a1011601289ed1b6218fc29388fe806b0e7c01a40398032002415882b31aea37141cf838d006b001412e4019800e00642568eb90c750066103820d1aea006426080390395006621d801903c204b42ed81df0012001c20e842305de00d402580451ac900d649385db0a9204bc01a80470e55012e004825c808f05c402e8e8f10c9011621d80e9003500fe22380128007000c15540378006124a019c0031c0500c60018e2c805f000c680402b80061592013c0030bfd008e0018d408043000c272401b8006374a00cc0030aad001e001843b09a2001c0108d010102185c43685c1030607fa00bc4cb010205e4220889106d5004e06a84db0026213200ac2a11d01004e25987f701a900466ec84c0801b089c0844007828e000e00885510aa6000c28d8085002613ac2b8800d002e0fec28c84fb09ee145c27e8317097e0fd4255844f1316001c0ae81ed04d2031420385d2801b000c27d831709ee145c28c80110aa20ca427584bf0956262c00a801707f6154c2b8836f03da14ac006811f0486022200bc003002215443c680170022295c0018517065200dc54c40178656000a00ac3230005004e1948003800600442a884eb073a342c00983250026000c1ce84f709fa005c1f78e53153600542ac8a7e802b13f427b801707de004c001839d002a394c54d8019028626da00cc23f00e5005e1888012802b004c0018a6f13c20e741928a6b08be0c445358a6f09ee13f452f83ef07b620f2009c003002215442754003802e004400c849f0046006c001893d145e28446d18d890ada004428c851b0c72018c4fd802b005e29dc06889848007006c0118019002e005401880270022154428c817f0cca004c0e18a770f1e146c001829f0066018c01780d1000d00ce2ba85a10401000e28b8551002214640bf866502aa004c53b849f006615b46c4818f04c2000a019c51b00c600bc0688f0e804f006c3c78015007d006e0118019002e005400d8033004e254449b8941127214640bf81c3093e145c396825d053e08c40ad858f0b3e138410240278aa2004428c817f0cca055400981e9004e29dc28d81a3144e283402282f5130603c44eb40458386127c28c85170a36011450e8dbf0ada15dc2ca8d830b4e06bc30e8a1f06060c5451584e10eb6247416288e7122e0ea448040458a32146c18583350b6a287c51180811b9e034c2df8047130500ce01185510022146400b801b02fe199400981e9004e29dc00c849f0a3624f45178a11148600cc5248ea7063e0cd42da8a57149e02040228dcf01a616fc4c280478aee202a019c49f0022145c0198047149618742de8d7704ba08c40ad40478a3229dc24f801106060c5452b804500c215b46c4815b046203844d1813513b9011600885190a3603d417a89848047005400885190a2e008c0bf815f1a52070c495802b00a6013c0228a53127a259c5248985121a0d2c16e8d4f149603d418a8a56808b0114011815f1256014c28c817f038634a400b80150096068c5138963008e2872025c015004634a40af892b00a614640bf81c312a224844a48047921a0d2c2c085a70eb501160118d29002a057c4958053009e00ac28c817f03861e3c022803f09c225c403181770aea168470f40458022294c49e8967149204845994023802e006c0114031802e006c3c78015006200fe27089508063005c00d878f002a00c42708a268063006400b801b0f1e00fc018849f17460cca01fc01509c2281a00dc03f003624cc0d189f88037069400d403f802224f44fd81a11421008e00c849f007e005c008878f09c224f44fd8023142100fe00b8015002225445138a53140e068c011cb310665005e00a8023002e145c01bc4e10431008e28b8a6704ba08f41218a7b028226d200bc0111486004428b825d047a090c52281411345005619280150a32145c00b8a09062200fc25f40178046))) (q (q (ReplayFast.packedGroup 5 0x641e0800c806b09b430b8030806707dc0358669099613aa018c01b000b1aac4e4838f074209745df80051349009e003829f003500060008864804b000432c402380021162010c0011895007600089b88037000475f4019800220a200ac001102d003e00087ec801b000441c4009800212445c1886480071cec10c40018e76000425c80948003000c00080091451000e06a853b05b6000c000800c8007000c0008009004600f400789111ced003e126816e800700240018854801b002472f4003800604bc01f811480070b8c000800909b61daa000c0490012003433e800d0012000400186a6801b000421d8023004e002408f86048003003c00a800102de083c009816f0a7606d474d4001801e003400a80271ac6089c009862b0012111c51e8a7d0c1e006400088c5066223e200cc8e3066222fa00ac009122a136c2598912801b003c00684cb0012001c10781b3030a004a007c0090f4d003633e80099ac618a4300800d0042358c3148601011600340b8805d0036003c004843f003a22f41e38171076607ec033834f1122144c00c84cb0a161414006803707620b146b1862f0ad218a4300801501aa372411984e30eb10076007801b02e2002400c84cb069e358c314860900260054245853b01aa11fc6b581a9076a12fc08082408033003c28584a10035003e1a78d630c52180400d800d054e035c00780c31bd9003e00d800d054e035c012800f044e031c2a48d630c56005406a8239003a06ca007c01b001a0a9c06b8025018e1524004800f0032358c31885fb025e08e40d9803104ee035426b87190eb100c63f787f502a6274a012c01b001a0a9c06b8d630c52180406183d4802b1cec00680150062035c6b181710c5218046bc88a700360024012854b001a00c403d80d702e2358c31486011af2233c43e800f1dde004c4638957119500c60128015003600340048031115207240a540318036001c0044025803600240128095000f001c1424025801a035c0b88d630c5218046bc8893002601ec6b18629046a006c004800f001a206c225873e802b005414f8024802b006c004854b002a21f404a4015801a006c0048001058a358c31885fb006623244668015006100ce006801b0012000401a8e050066136c2598708806b003400d8009053e00040b78d630c5208d414185c701f600d426d8559096621046a48012806b231c465895b002500ce4638ba1119500c64648ba11199006e00d834e804b0034026401b801a006c01280310066035426b806d009900ce6b186290c0200ca018c0251ac618a4300803100670b5447584ed016d00c60188d630c521804006800900ba) (ReplayFast.packedGroup 3 0x9cc13780fb044e17540074017800e004c00280150a96132c0158027001a00ec0d980d50972000423f81a91612005c0078529051601a4112821f01f62c4a00bc0070052004c00280150a96132c0158027001a06cc06a84b9000211fc2e3801701f6007c00c40298a96132c0158e3100e1001e0148005000e006a014c005099600cc01881e703d601bc104802f01aa12e40008013112e03ec0068019066200a2018c02f02e2035425c8001002600c407d800d00320eac1b14031800a006c0198275006201f41fc4031897208b40c1402f8a9600bc0184033806a00cc0e980d504da12e40008031025a04a421f80bf0026)) (q (ReplayFast.packedGroup 1 0x1c2a5802b09a6072c01680108013000c004400b8006002a003c01d0007000c0028025000a006c00280150996001c2a5802b0366009c0068013002e) (ReplayFast.packedGroup 0 0xeb50e76001c10c80050972008c010800b0012000c000816d07f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23865 : (runProg 6 (evenMask 217) (s23865,get4 s23865 0) p23865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h15 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s23865 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5337 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1203 u8 8) u23 23),Z6366,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2246,(R Z7194 u80 80),Z2246,Z2246⟩,Z3776⟩,⟨⟨Z293,Z5440,Z293,Z293⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6588,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z609,Z5814,Z609,Z609⟩,⟨(R u100 Z1796 100),Z6811,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2954 121),(R Z4854 u76 76)⟩,⟨⟨(R Z913 u84 84),Z6116,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z6955,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,Z3380,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5367 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),Z6424,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2276 100),Z7244,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3837⟩,⟨⟨(R u71 Z364 71),(R Z5581 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1609 30),Z6715,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u55 Z2630 55),Z7557,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z4358⟩,⟨⟨(R u30 Z666 30),Z5954,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1859 100),Z6860,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3020 57),(R Z4887 u76 76)⟩,⟨⟨Z973,Z6188,Z973,Z973⟩,⟨(R u100 Z2075 100),(R Z7043 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3550,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5385 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1374,Z6484,Z1374,Z1374⟩,⟨(R u126 Z2394 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3883⟩,⟨⟨Z453,Z5715,Z453,Z453⟩,⟨(R u65 Z1695 65),(R Z6738 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2731 55),Z7614,(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R Z4737 u76 76)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5990 u28 28),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6894,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z1075 u117 117),Z6248,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7074 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3663,(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6544 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z7403 u80 80),Z2463,Z2463⟩,(R Z4038 u76 76)⟩,⟨⟨(R Z543 u76 76),Z5772,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u100 Z1740 100),(R Z6779 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u55 Z2888 55),Z7808,(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z845 65),Z6046,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,Z6925,Z1965,Z1965⟩,Z3319,Z5007⟩,⟨⟨Z1118,(R (R Z6310 u28 28) u80 80),Z1118,Z1118⟩,⟨Z2207,(R Z7097 u28 28),Z2207,Z2207⟩,Z3719,(R (R (R Z5319 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5343 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1212,Z6386,Z1212,Z1212⟩,⟨Z2254,Z7202,Z2254,Z2254⟩,Z3803⟩,⟨⟨(R u71 Z318 71),Z5488,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u15 Z1559 15),Z6614,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R Z2556 u117 117),(R Z7476 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5821 u109 109),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u100 Z1846 100),Z6815,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2958 121),(R Z4862 u76 76)⟩,⟨⟨Z917,(R Z6132 u28 28),Z917,Z917⟩,⟨Z2058,Z6968,Z2058,Z2058⟩,Z3437,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5371 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1276 121),Z6432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2285 100),(R Z7251 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3859⟩,⟨⟨Z387,Z5605,Z387,Z387⟩,⟨Z1637,Z6723,Z1637,Z1637⟩,⟨(R u116 Z2649 116),Z7581,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4566⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5962,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6870,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨Z1023,(R Z6196 u28 28),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7054,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3619,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1388,Z6502,Z1388,Z1388⟩,⟨(R u63 Z2407 63),(R Z7302 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z484,Z5722,Z484,Z484⟩,⟨(R u65 Z1703 65),(R Z6749 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),Z7627,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u15 Z762 15),Z5998,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,(R Z6902 u80 80),Z1931,Z1931⟩,(R Z3120 u128 128),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u30 Z1081 30),Z6260,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2171,(R Z7079 u80 80),Z2171,Z2171⟩,Z3675,Z5278⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5409 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1455 30),(R Z6552 u28 28),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7412 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4098⟩,⟨⟨Z550,(R Z5790 u109 109),Z550,Z550⟩,⟨(R u100 Z1751 100),(R Z6785 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2923 116),Z7843,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R (R Z4790 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z6062 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,(R Z6933 u80 80),Z1973,Z1973⟩,Z3335,Z5040⟩,⟨⟨(R Z1126 u94 94),(R Z6318 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2228,Z7102,Z2228,Z2228⟩,Z3733,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5347 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1224,Z6406,Z1224,Z1224⟩,⟨(R Z2264 u36 36),Z7216,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3823⟩,⟨⟨(R u71 Z325 71),Z5537,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1581,Z6644,Z1581,Z1581⟩,⟨(R (R Z2585 u54 54) u58 58),Z7497,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z653,(R (R Z5833 u109 109) u117 117),Z653,Z653⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6835,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u121 Z2962 121),(R Z4869 u76 76)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6154,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2064,(R Z6996 u28 28),Z2064,Z2064⟩,Z3505,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5376 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z6452,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z7267,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3863⟩,⟨⟨(R u65 Z418 65),(R Z5625 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6728,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2697 116),(R Z7590 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4602⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5972 u80 80),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1879,Z6884,Z1879,Z1879⟩,(R u121 Z3048 121),Z4926⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z6206,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u121 Z2112 121),Z7060,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3635,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,Z6512,Z1392,Z1392⟩,⟨(R (R Z2449 u79 79) u109 109),Z7315,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R Z4006 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5748 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1718,(R Z6754 u28 28),Z1718,Z1718⟩,⟨(R u126 Z2818 126),Z7724,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4773 u76 76)⟩,⟨⟨Z774,Z6010,Z774,Z774⟩,⟨Z1952,Z6912,Z1952,Z1952⟩,(R u126 Z3204 126),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z1103,Z6280,Z1103,Z1103⟩,⟨Z2185,Z7086,Z2185,Z2185⟩,Z3691,Z5296⟩⟩,⟨⟨⟨Z267,(R (R Z5415 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1496 u94 94),Z6570,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2501 u128 128),(R Z7419 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,(R Z4154 u84 84)⟩,⟨⟨Z557,Z5796,Z557,Z557⟩,⟨Z1756,(R Z6789 u80 80),Z1756,Z1756⟩,(R u57 Z2945 57),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z864,Z6082,Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z6939 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353,Z5054⟩,⟨⟨(R u71 Z1161 71),(R Z6330 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2237,Z7146,Z2237,Z2237⟩,Z3739,(R (R Z5329 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5363 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1231 u84 84),Z6414,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2270 100),Z7222,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3829⟩,⟨⟨(R u71 Z332 71),(R Z5563 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6674,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u116 Z2599 116),(R Z7527 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u30 Z658 30),(R Z5863 u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1855 100),Z6852,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R Z967 u84 84),(R Z6176 u80 80),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2071,(R Z7038 u80 80),Z2071,Z2071⟩,Z3521,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5380 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,Z6466,Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z7283,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3875⟩,⟨⟨(R u65 Z427 65),Z5640,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z6734,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7594 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5982,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R Z1919 u109 109),Z6888,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z3069 u127 127),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z1060,Z6224,Z1060,Z1060⟩,⟨(R u121 Z2125 121),(R Z7068 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3645,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6524,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7328,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,(R Z4028 u76 76)⟩,⟨⟨Z503,Z5759,Z503,Z503⟩,⟨Z1732,Z6761,Z1732,Z1732⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z7750 u28 28),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u1 Z817 1),Z6030,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z6919,Z1957,Z1957⟩,(R u63 (R u55 Z3231 55) 63),Z4960⟩,⟨⟨Z1109,(R Z6300 u80 80),Z1109,Z1109⟩,⟨Z2189,Z7090,Z2189,Z2189⟩,Z3710,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,Z5434,Z287,Z287⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6580,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z7444 u28 28) u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R Z569 u28 28),(R Z5803 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6799,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u121 Z2950 121),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z897,Z6108,Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z6943 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z1172 71),Z6350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2241,Z7167,Z2241,Z2241⟩,Z3760,(R (R Z5333 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5338 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1205 u8 8) u23 23),Z6370,(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2248,(R Z7195 u80 80),Z2248,Z2248⟩,Z3778⟩,⟨⟨Z294,Z5441,Z294,Z294⟩,⟨Z1553,Z6592,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z7464 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4278 u26 26) u90 90)⟩,⟨⟨(R u15 Z615 15),(R Z5817 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u100 Z1799 100),Z6812,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2955 121),(R Z4857 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6118,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),Z6956,(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,Z3413,(R (R (R Z5079 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5368 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1250 57),Z6426,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2279 100),Z7245,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3840⟩,⟨⟨(R u71 Z366 71),(R Z5582 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1614,(R Z6716 u80 80),Z1614,Z1614⟩,⟨(R u55 Z2632 55),Z7561,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z4514⟩,⟨⟨Z683,Z5956,Z683,Z683⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6865,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u57 Z3021 57),(R (R Z4898 u76 76) u117 117)⟩,⟨⟨Z976,Z6190,Z976,Z976⟩,⟨Z2076,Z7049,Z2076,Z2076⟩,Z3572,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1375,(R Z6494 u28 28),Z1375,Z1375⟩,⟨Z2401,(R Z7298 u80 80),Z2401,Z2401⟩,Z3884⟩,⟨⟨(R Z461 u26 26),(R Z5717 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1698 65),Z6739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2735 55),Z7619,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5992 u28 28),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4943 u26 26) u90 90)⟩,⟨⟨Z1076,Z6252,Z1076,Z1076⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7075 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3665,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R (R Z5405 u26 26) u90 90),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨Z1447,(R Z6546 u28 28),Z1447,Z1447⟩,⟨Z2472,(R Z7405 u80 80),Z2472,Z2472⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5775 u117 117),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1743,(R Z6780 u80 80),Z1743,Z1743⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7812,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6050,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1966,Z6927,Z1966,Z1966⟩,Z3321,Z5022⟩,⟨⟨Z1121,(R (R Z6312 u28 28) u80 80),Z1121,Z1121⟩,⟨Z2212,Z7098,Z2212,Z2212⟩,Z3722,(R (R Z5320 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z5344 u26 26) u90 90) u109 109),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1217,Z6390,Z1217,Z1217⟩,⟨Z2255,Z7204,Z2255,Z2255⟩,Z3805⟩,⟨⟨(R u71 Z319 71),Z5489,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u63 Z1560 63),Z6632,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2560,(R Z7483 u80 80),Z2560,Z2560⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R Z650 u109 109),(R (R Z5828 u109 109) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6826,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2959 121),(R Z4865 u76 76)⟩,⟨⟨Z926,Z6134,Z926,Z926⟩,⟨Z2059,Z6989,Z2059,Z2059⟩,Z3489,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5373 u26 26) u90 90),Z35,Z35⟩,⟨(R u121 Z1277 121),Z6434,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u76 76),(R Z7253 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3860⟩,⟨⟨(R u1 Z389 1),Z5618,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6725,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2665 u119 119),Z7584,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4570⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5964,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6874,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u57 Z3034 57),(R Z4908 u84 84)⟩,⟨⟨Z1032,Z6198,Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z7055,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3620,(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1389,Z6506,Z1389,Z1389⟩,⟨(R u63 Z2413 63),(R Z7303 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5734 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),Z6750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),Z7679,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u15 Z765 15),Z6000,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1937,Z6904,Z1937,Z1937⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u30 Z1084 30),Z6268,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2177,Z7082,Z2177,Z2177⟩,Z3677,Z5283⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5410 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1461,(R Z6554 u28 28),Z1461,Z1461⟩,⟨Z2481,(R (R Z7413 u28 28) u80 80),Z2481,Z2481⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z551,(R Z5791 u109 109),Z551,Z551⟩,⟨(R u100 Z1752 100),(R Z6786 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2928 u119 119) u128 128),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨(R u65 Z854 65),Z6070,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R (R Z6936 u28 28) u80 80),Z1974,Z1974⟩,Z3337,Z5042⟩,⟨⟨(R Z1127 u94 94),(R Z6322 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2233,Z7103,Z2233,Z2233⟩,Z3735,(R (R Z5324 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1228,Z6408,Z1228,Z1228⟩,⟨(R Z2266 u36 36),(R Z7217 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3824⟩,⟨⟨(R u71 Z326 71),(R Z5538 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1584,Z6656,Z1584,Z1584⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7512 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z654,Z5838,Z654,Z654⟩,⟨(R u100 Z1851 100),(R Z6840 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2963 121),(R Z4870 u76 76)⟩,⟨⟨Z958,Z6158,Z958,Z958⟩,⟨(R u100 Z2067 100),Z7019,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3509,(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5377 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,(R Z6456 u28 28),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z7269,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3864⟩,⟨⟨(R u65 Z421 65),(R Z5634 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6731,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z7591 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z4654⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5974,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6885,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z3058 121),Z4927⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z6212,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u121 Z2117 121),Z7061,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3641,(R (R Z5199 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,Z6514,Z1393,Z1393⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7316,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z491 u90 90),Z5750,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1720,Z6756,Z1720,Z1720⟩,⟨(R Z2821 u117 117),Z7727,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4774 u76 76)⟩,⟨⟨Z777,Z6014,Z777,Z777⟩,⟨Z1953,Z6913,Z1953,Z1953⟩,(R u126 Z3205 126),Z4956⟩,⟨⟨Z1105,Z6284,Z1105,Z1105⟩,⟨Z2186,Z7087,Z2186,Z2186⟩,Z3696,Z5304⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5427 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1497 u94 94),Z6572,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7420 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,(R Z4162 u84 84)⟩,⟨⟨Z559,Z5797,Z559,Z559⟩,⟨Z1763,(R Z6790 u80 80),Z1763,Z1763⟩,(R u57 Z2947 57),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z868,Z6090,Z868,Z868⟩,⟨(R u71 Z2010 71),(R Z6940 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3355,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z6332 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2238,Z7147,Z2238,Z2238⟩,Z3756,(R (R Z5330 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5364 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1233 u84 84),Z6416,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2271,Z7223,Z2271,Z2271⟩,Z3830⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5568 u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6690,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2602 116),Z7536,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4330⟩,⟨⟨(R u30 Z660 30),(R Z5864 u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6853,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R Z968 u84 84),Z6178,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2072,Z7039,Z2072,Z2072⟩,Z3524,(R (R Z5167 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5382 u26 26) u90 90) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,Z6468,Z1370,Z1370⟩,⟨(R u126 Z2390 126),Z7287,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3880⟩,⟨⟨(R u65 Z428 65),Z5644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),Z6735,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7602,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5984,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z1920 u117 117),(R Z6891 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3071,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R Z1072 u117 117),(R Z6236 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,(R Z7069 u80 80),Z2136,Z2136⟩,Z3647,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5400 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6534 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2454,(R Z7398 u80 80),Z2454,Z2454⟩,(R Z4030 u76 76)⟩,⟨⟨Z535,(R Z5766 u109 109),Z535,Z535⟩,⟨(R Z1734 u36 36),(R Z6764 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 (R u55 Z2836 55) 63),(R Z7754 u28 28),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4779 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6032,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,(R Z6922 u28 28),Z1959,Z1959⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4975 u117 117)⟩,⟨⟨Z1112,(R Z6304 u80 80),Z1112,Z1112⟩,⟨Z2194,Z7091,Z2194,Z2194⟩,Z3712,(R (R Z5316 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,Z5436,Z289,Z289⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6582,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2507,(R (R Z7445 u28 28) u80 80),Z2507,Z2507⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z599,(R Z5807 u117 117),Z599,Z599⟩,⟨(R (R Z1789 u3 3) u36 36),Z6800,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R u121 Z2951 121),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z909,(R Z6110 u80 80),Z909,Z909⟩,⟨(R u71 Z2021 71),Z6951,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z1182,Z6358,Z1182,Z1182⟩,⟨Z2242,(R Z7188 u80 80),Z2242,Z2242⟩,Z3762,(R (R Z5334 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5341 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1206 u8 8) u23 23),Z6374,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2249,(R Z7198 u80 80),Z2249,Z2249⟩,Z3780⟩,⟨⟨Z295,Z5462,Z295,Z295⟩,⟨Z1554,Z6602,Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z7471 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4280 u26 26) u90 90)⟩,⟨⟨Z631,(R Z5818 u109 109),Z631,Z631⟩,⟨Z1817,Z6813,Z1817,Z1817⟩,(R u121 Z2956 121),(R Z4859 u76 76)⟩,⟨⟨(R Z915 u90 90),Z6126,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z6961 u28 28),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,Z3415,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1251 57),Z6428,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2280,(R Z7249 u28 28),Z2280,Z2280⟩,Z3854⟩,⟨⟨(R u71 Z367 71),Z5601,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1620 30),Z6717,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u116 Z2642 116),(R Z7568 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4518⟩,⟨⟨Z685,Z5958,Z685,Z685⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6866,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u57 Z3022 57),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z982,Z6192,Z982,Z982⟩,⟨Z2080,Z7050,Z2080,Z2080⟩,Z3579,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5387 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1379,Z6498,Z1379,Z1379⟩,⟨Z2402,(R Z7299 u80 80),Z2402,Z2402⟩,Z3885⟩,⟨⟨Z462,Z5719,Z462,Z462⟩,⟨(R u65 Z1700 65),Z6744,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7623,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5994,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1925,Z6896,Z1925,Z1925⟩,(R u116 Z3106 116),(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨Z1077,(R Z6254 u28 28),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7077 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3668,Z5240⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5406 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u30 Z1449 30),(R Z6548 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7406 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨Z547,(R Z5784 u117 117),Z547,Z547⟩,⟨(R u100 Z1749 100),(R Z6782 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2916 116),Z7827,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R (R Z4788 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z849 65),Z6054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,Z6928,Z1971,Z1971⟩,Z3323,(R Z5029 u109 109)⟩,⟨⟨(R Z1123 u94 94),(R Z6314 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2222,Z7099,Z2222,Z2222⟩,Z3725,(R (R Z5321 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5345 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1222,Z6402,Z1222,Z1222⟩,⟨Z2258,(R Z7205 u28 28),Z2258,Z2258⟩,Z3806⟩,⟨⟨(R u71 Z321 71),Z5518,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 Z1566 63),Z6636,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7491 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5829 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u100 Z1848 100),(R Z6829 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2960 121),(R Z4866 u76 76)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z6138,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u100 Z2061 100),(R Z6993 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3498,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),Z6438,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z7254 u28 28),Z2310,Z2310⟩,Z3861⟩,⟨⟨(R u1 Z392 1),Z5620,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6726,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2693 116),(R Z7588 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4582⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5968,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1866 100),Z6875,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z3046 121),(R Z4914 u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z6200,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2095 57),(R Z7058 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3632,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1390,Z6508,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7312,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z488 u76 76),Z5735,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,Z6751,Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z7709,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z770,Z6004,Z770,Z770⟩,⟨(R (R Z1949 u46 46) u54 54),Z6909,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3197 126),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨Z1088,Z6272,Z1088,Z1088⟩,⟨Z2180,Z7083,Z2180,Z2180⟩,Z3689,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1487,(R Z6556 u28 28),Z1487,Z1487⟩,⟨Z2482,(R Z7415 u80 80),Z2482,Z2482⟩,(R Z4138 u84 84)⟩,⟨⟨Z553,(R Z5793 u109 109),Z553,Z553⟩,⟨(R u100 Z1753 100),(R Z6787 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2939 57),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6074,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R Z6937 u80 80),Z1975,Z1975⟩,Z3351,(R Z5051 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z6324 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2234,Z7104,Z2234,Z2234⟩,Z3737,(R (R Z5325 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5349 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1229 u84 84),(R Z6410 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2267 u36 36),Z7219,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3827⟩,⟨⟨(R u71 Z328 71),(R Z5561 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1590,Z6658,Z1590,Z1590⟩,⟨(R u116 Z2587 116),Z7515,(R u116 Z2587 116),(R u116 Z2587 116)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R u30 Z655 30),(R Z5839 u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6844 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2964 121),(R Z4873 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6172,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2068 100),Z7023,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3517,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),Z6460,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7275,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3866⟩,⟨⟨(R u65 Z422 65),Z5636,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z6732,Z1659,Z1659⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z7592 u28 28),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R Z4714 u117 117)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5976,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6886 u80 80),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z3059 121),Z4930⟩,⟨⟨Z1051,Z6214,Z1051,Z1051⟩,⟨(R u121 Z2119 121),Z7063,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3642,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z87,(R (R Z5397 u26 26) u90 90),Z87,Z87⟩,⟨Z1427,Z6516,Z1427,Z1427⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7322 u28 28),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,(R Z4014 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5754,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,Z6757,Z1729,Z1729⟩,⟨(R u55 Z2826 55),(R Z7742 u28 28),(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4775 u76 76)⟩,⟨⟨Z811,Z6016,Z811,Z811⟩,⟨Z1954,Z6914,Z1954,Z1954⟩,(R u126 Z3207 126),Z4957⟩,⟨⟨Z1106,(R Z6294 u80 80),Z1106,Z1106⟩,⟨Z2187,Z7088,Z2187,Z2187⟩,Z3707,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5429,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1498 u94 94),Z6574,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7431 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,(R Z4170 u84 84)⟩,⟨⟨Z561,Z5799,Z561,Z561⟩,⟨Z1765,(R Z6796 u28 28),Z1765,Z1765⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4796 u26 26) u76 76) u90 90)⟩,⟨⟨Z877,Z6102,Z877,Z877⟩,⟨(R u71 Z2012 71),(R Z6941 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3357,(R Z5068 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z6334 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,Z7158,Z2239,Z2239⟩,Z3758,(R (R Z5331 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1234 u84 84),Z6418,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u100 Z2273 100),Z7224,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3833⟩,⟨⟨(R u71 Z361 71),(R Z5577 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6692,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2611,Z7542,Z2611,Z2611⟩,Z4334⟩,⟨⟨Z663,Z5866,Z663,Z663⟩,⟨(R u100 Z1857 100),Z6857,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3018,(R Z4883 u76 76)⟩,⟨⟨Z969,Z6182,Z969,Z969⟩,⟨(R u100 Z2073 100),Z7040,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3545,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5383 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1372,Z6472,Z1372,Z1372⟩,⟨(R u126 Z2391 126),(R Z7293 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3881⟩,⟨⟨(R u65 Z431 65),(R Z5647 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),Z6736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7608,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5986,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6892,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z1073 u117 117),Z6240,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2140,(R (R Z7072 u28 28) u80 80),Z2140,Z2140⟩,Z3649,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5401 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6538 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2459,(R Z7400 u80 80),Z2459,Z2459⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5768,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1735 u36 36),Z6765,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u55 (R (R Z2848 u23 23) u39 39) 55),(R Z7755 u28 28),(R u55 (R (R Z2848 u23 23) u39 39) 55),(R u55 (R (R Z2848 u23 23) u39 39) 55)⟩,(R Z4782 u76 76)⟩,⟨⟨(R u65 Z840 65),Z6040,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1960,Z6923,Z1960,Z1960⟩,Z3317,Z4984⟩,⟨⟨Z1114,(R Z6306 u80 80),Z1114,Z1114⟩,⟨Z2196,Z7092,Z2196,Z2196⟩,Z3713,(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5438,Z290,Z290⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6584,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u15 Z603 15),Z5808,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),Z6802,(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u121 Z2952 121),(R Z4835 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6112 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2030,Z6953,Z2030,Z2030⟩,Z3375,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨Z1195,Z6360,Z1195,Z1195⟩,⟨Z2243,(R Z7189 u80 80),Z2243,Z2243⟩,Z3763,(R (R Z5335 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5342 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1210,Z6382,Z1210,Z1210⟩,⟨Z2252,(R Z7199 u80 80),Z2252,Z2252⟩,Z3782⟩,⟨⟨Z296,Z5474,Z296,Z296⟩,⟨(R u63 Z1557 63),Z6610,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2548 121),(R Z7475 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5820 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u100 Z1845 100),Z6814,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2957 121),(R Z4861 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6130 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z2057 100),Z6967,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3417,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5370 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),Z6430,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2282 100),(R Z7250 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3858⟩,⟨⟨(R u71 Z370 71),(R Z5604 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6718,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2643 116),(R Z7578 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4554⟩,⟨⟨Z696,Z5960,Z696,Z696⟩,⟨(R u100 Z1862 100),Z6869,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4901 u76 76)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z6194 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2083,(R Z7053 u80 80),Z2083,Z2083⟩,Z3613,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5388 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1384,Z6500,Z1384,Z1384⟩,⟨(R u63 Z2404 63),(R Z7300 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3886⟩,⟨⟨Z473,(R Z5721 u117 117),Z473,Z473⟩,⟨(R u65 Z1701 65),Z6745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),Z7624,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u15 Z761 15),Z5996,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1928,Z6897,Z1928,Z1928⟩,(R u116 Z3117 116),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z1079,(R Z6256 u28 28),Z1079,Z1079⟩,⟨Z2166,(R Z7078 u80 80),Z2166,Z2166⟩,Z3670,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1450 30),(R Z6550 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7407 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4078⟩,⟨⟨Z548,Z5786,Z548,Z548⟩,⟨(R u100 Z1750 100),(R (R Z6783 u28 28) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2917 116),Z7837,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),Z6058,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R Z6932 u80 80),Z1972,Z1972⟩,Z3326,Z5037⟩,⟨⟨(R Z1124 u94 94),(R Z6316 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2224,Z7100,Z2224,Z2224⟩,Z3729,(R (R Z5322 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5346 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1223,Z6404,Z1223,Z1223⟩,⟨Z2261,Z7211,Z2261,Z2261⟩,Z3808⟩,⟨⟨(R u71 Z322 71),Z5519,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1580,Z6638,Z1580,Z1580⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7494,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z652,(R (R Z5832 u109 109) u117 117),Z652,Z652⟩,⟨(R u100 Z1849 100),Z6832,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z2961 121),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z6150,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u100 Z2062 100),(R Z6995 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3501,(R (R (R Z5085 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5375 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1280 121),Z6450,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7266,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3862⟩,⟨⟨(R u65 Z415 65),Z5622,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6727,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7589 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R Z4590 u109 109)⟩,⟨⟨(R Z703 u94 94),(R Z5970 u80 80),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,Z6878,Z1871,Z1871⟩,(R u121 Z3047 121),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z6202,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u57 Z2102 57),Z7059,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3633,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1391,Z6510,Z1391,Z1391⟩,⟨Z2432,Z7314,Z2432,Z2432⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5747 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1712,Z6753,Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z7715,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4770 u76 76)⟩,⟨⟨Z771,Z6008,Z771,Z771⟩,⟨Z1951,Z6911,Z1951,Z1951⟩,(R u126 Z3198 126),(R (R Z4949 u26 26) u90 90)⟩,⟨⟨(R u30 Z1093 30),Z6276,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2183,Z7084,Z2183,Z2183⟩,Z3690,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5413 u26 26) u90 90) u117 117),Z247,Z247⟩,⟨(R Z1495 u94 94),(R Z6558 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2485,(R Z7417 u80 80),Z2485,Z2485⟩,(R Z4150 u84 84)⟩,⟨⟨Z555,(R Z5794 u109 109),Z555,Z555⟩,⟨Z1755,(R Z6788 u80 80),Z1755,Z1755⟩,(R u57 Z2940 57),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z859,Z6078,Z859,Z859⟩,⟨Z1976,(R Z6938 u80 80),Z1976,Z1976⟩,Z3352,(R Z5052 u117 117)⟩,⟨⟨(R u71 Z1158 71),(R Z6328 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2236,(R Z7133 u28 28),Z2236,Z2236⟩,Z3738,(R (R Z5327 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5350 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1230 u84 84),(R Z6412 u28 28),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2269,Z7220,Z2269,Z2269⟩,Z3828⟩,⟨⟨(R u71 Z329 71),(R (R Z5562 u109 109) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6664,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u116 Z2590 116),Z7518,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4302 u26 26) u90 90)⟩,⟨⟨Z657,Z5860,Z657,Z657⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6845 u28 28),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4874 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z6174 u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2070,Z7031,Z2070,Z2070⟩,Z3519,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5379 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u28 28),Z6462,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),Z7278,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3868⟩,⟨⟨(R u65 Z424 65),(R Z5639 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z6733 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2703 116),(R Z7593 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4716 u117 117)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5978,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1898,Z6887,Z1898,Z1898⟩,(R u121 Z3060 121),Z4931⟩,⟨⟨Z1054,Z6218,Z1054,Z1054⟩,⟨(R u121 Z2123 121),Z7064,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3644,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5398 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6518,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7324,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,(R Z4026 u76 76)⟩,⟨⟨Z493,Z5758,Z493,Z493⟩,⟨Z1731,Z6760,Z1731,Z1731⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z7743 u28 28),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4777 u76 76)⟩,⟨⟨(R u1 Z814 1),Z6020,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,Z6918,Z1955,Z1955⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4959⟩,⟨⟨Z1108,(R Z6298 u80 80),Z1108,Z1108⟩,⟨Z2188,Z7089,Z2188,Z2188⟩,Z3708,(R (R Z5313 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5433,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6576,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z7434 u28 28) u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,(R Z4178 u84 84)⟩,⟨⟨Z564,Z5800,Z564,Z564⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6798,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u121 Z2949 121),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z887,Z6104,Z887,Z887⟩,⟨(R u71 Z2016 71),(R Z6942 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3359,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z6340 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2240,Z7163,Z2240,Z2240⟩,Z3759,(R (R (R Z5332 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5366 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z6422,Z1235,Z1235⟩,⟨Z2274,Z7241,Z2274,Z2274⟩,Z3835⟩,⟨⟨(R u71 Z363 71),Z5578,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,Z6713,Z1606,Z1606⟩,⟨Z2613,Z7543,Z2613,Z2613⟩,Z4342⟩,⟨⟨(R u30 Z664 30),(R Z5869 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6858,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4886 u76 76)⟩,⟨⟨Z971,Z6184,Z971,Z971⟩,⟨(R u100 Z2074 100),Z7042,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3547,(R (R Z5169 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5384 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1373,Z6476,Z1373,Z1373⟩,⟨(R u126 Z2393 126),(R Z7294 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3882⟩,⟨⟨Z440,Z5711,Z440,Z440⟩,⟨(R u65 Z1694 65),Z6737,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7609,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5988,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6893,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R Z1074 u117 117),Z6244,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2151,(R Z7073 u80 80),Z2151,Z2151⟩,Z3651,(R (R Z5205 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5403 u26 26) u90 90),Z141,Z141⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6542 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2461,(R (R Z7401 u28 28) u80 80),Z2461,Z2461⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5771,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1736 u36 36),Z6771,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2878,Z7800,Z2878,Z2878⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z6044 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z6924,Z1963,Z1963⟩,Z3318,Z4989⟩,⟨⟨Z1115,(R Z6308 u80 80),Z1115,Z1115⟩,⟨Z2198,Z7096,Z2198,Z2198⟩,Z3716,(R (R Z5318 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,(R Z5439 u117 117),Z292,Z292⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6586,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),(R (R Z7447 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z606,(R Z5812 u117 117),Z606,Z606⟩,⟨(R u100 Z1793 100),(R Z6808 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2953 121),(R Z4836 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6114,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2044,Z6954,Z2044,Z2044⟩,Z3378,(R (R (R Z5077 u26 26) u84 84) u90 90)⟩,⟨⟨Z1200,(R Z6362 u28 28),Z1200,Z1200⟩,⟨Z2245,(R (R Z7192 u28 28) u80 80),Z2245,Z2245⟩,Z3775,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23865 ok23865)
