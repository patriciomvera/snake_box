import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23278 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918844286689706028) (lf 155653) (lf 155653)) (node (lf 16040583343) (lf 1026937276695609428) (lf 16040583343) (lf 16040583343)) (node (lf 8120868889) (lf 8191210135125922136086) (lf 8120868889) (lf 8120868889)) (lf 3260743)) (node (node (lf 10403094675) (lf 1008916279774150708) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 9371927890719907987540) (lf 12416622745) (lf 12416622745)) (lf 6913024067) (lf 109963377696822)) (node (node (lf 12550627475) (lf 9371864823832450269238) (lf 12550627475) (lf 12550627475)) (node (lf 5570617411) (lf 1130507969201946632) (lf 5570617411) (lf 5570617411)) (lf 2007251) (lf 8486276976612030644248)) (node (node (lf 125905692565637) (lf 8412724206189379584058) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532354) (lf 137999850012710) (lf 113263389532354) (lf 113263389532354)) (lf 9445881521099733975230) (lf 7896161310237346398232))) (node (node (node (lf 873787397950718084) (lf 9371864818334892130348) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3959840787) (lf 1035951073020133472) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029609626) (lf 891813892429758502) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424615)) (node (node (lf 12147957909) (lf 8412679166894570913844) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 8412697199984778100822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 134155788370084) (lf 1116998269764829248)) (node (node (lf 846764701211852940) (lf 9371927874227233570870) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 117111747289283) (lf 137998105182220) (lf 117111747289283) (lf 117111747289283)) (lf 2007221) (lf 7084369463003828371480)) (node (node (lf 11879637129) (lf 109964048547904) (lf 11879637129) (lf 11879637129)) (node (lf 16040714439) (lf 138002266783818) (lf 16040714439) (lf 16040714439)) (lf 3449251) (lf 8486484142194890063896))) (node (node (node (lf 1630343) (lf 8265123224305089069100) (lf 1630343) (lf 1630343)) (node (lf 101716973625493) (lf 8412670172889455689804) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 8191246185913173721150) (lf 69825364451415) (lf 69825364451415)) (lf 3449251)) (node (node (lf 118209782145171) (lf 900822192269770806) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956091) (lf 1026940568922259546) (lf 69823350956091) (lf 69823350956091)) (lf 197920146923620) (lf 963886877550231636)) (node (node (lf 2885984291) (lf 8412580091001303466042) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 137998776270870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114783927) (lf 8264979098121896673304)) (node (node (lf 1342130966025822242) (lf 9150539929242110165056) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14698569875) (lf 1130525565817438282) (lf 14698569875) (lf 14698569875)) (lf 3244315) (lf 6715425585324827770924))) (node (node (node (lf 106505) (lf 8264961099116549947444) (lf 106505) (lf 106505)) (node (lf 9076653869361651925158) (lf 1026932872340865100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338129) (lf 954846692946640920)) (node (node (lf 2214797321) (lf 864791191127326774) (lf 2214797321) (lf 2214797321)) (node (lf 175926223028272) (lf 1117018059967381604) (lf 175926223028272) (lf 175926223028272)) (lf 17114718415) (lf 1144037459715145824)) (node (node (lf 55528894275589) (lf 9371864826031473524794) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490503876) (lf 138001058627616) (lf 13490503876) (lf 13490503876)) (lf 2105589) (lf 954873082366558232)) (node (node (lf 3288703013) (lf 1026926275271098432) (lf 3288703013) (lf 3288703013)) (node (lf 122609976631495) (lf 8191246156226359771144) (lf 122609976631495) (lf 122609976631495)) (lf 3522871) (lf 7822257251347178405932)))) (node (node (node (node (lf 548899) (lf 1026930677746794540) (lf 548899) (lf 548899)) (node (lf 11879702701) (lf 1144030867007455316) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248956272664) (lf 7010510433512864399392) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3375445)) (node (node (lf 7748434236364146507923) (lf 7822338320538517733428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184537) (lf 9150593983432754987092) (lf 136902151184537) (lf 136902151184537)) (lf 15369789603) (lf 1026920779659116598)) (node (node (lf 10805797013) (lf 8412670160794827784246) (lf 10805797013) (lf 10805797013)) (node (lf 15235326147) (lf 137997836746760) (lf 15235326147) (lf 15235326147)) (lf 2023635) (lf 7084360455804573614104)) (node (node (lf 161631833481250) (lf 1026922976736215098) (lf 161631833481250) (lf 161631833481250)) (node (lf 1679437) (lf 1130507971483648042) (lf 1679437) (lf 1679437)) (lf 17249067233) (lf 8486457120597125791768))) (node (node (node (lf 9463472261) (lf 8412670155297269645356) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 1035953272043389028) (lf 12148170899) (lf 12148170899)) (node (lf 14832853197) (lf 101166210678822) (lf 14832853197) (lf 14832853197)) (lf 3441003)) (node (node (lf 14295408773) (lf 8412697181293080428596) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 1008923971389489238) (lf 12953559227) (lf 12953559227)) (lf 61029942616103) (lf 117661167050838)) (node (node (lf 990895282450497676) (lf 1026920777712959542) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125907840344261) (lf 1130493676355878932) (lf 125907840344261) (lf 125907840344261)) (lf 8121147447) (lf 7896026202248525037592)) (node (node (lf 12416491657) (lf 7896125303430559924288) (lf 12416491657) (lf 12416491657)) (node (lf 5839167571) (lf 16845832296) (lf 5839167571) (lf 5839167571)) (lf 3293453) (lf 8486511163792654336024))) (node (node (node (lf 900803497552822404) (lf 8412724198492798189612) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857884217955877012) (lf 8265105227498765598796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 140202833862875) (lf 3416479)) (node (node (lf 963870386017198214) (lf 8043618185729653817398) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 140200686117051) (lf 1144034160576118874) (lf 140200686117051) (lf 140200686117051)) (lf 13355938164155175485482) (lf 1117009264881107028)) (node (node (lf 11476967587) (lf 963880283903017018) (lf 11476967587) (lf 11476967587)) (node (lf 179227241136199) (lf 1130494776270176282) (lf 179227241136199) (lf 179227241136199)) (lf 2039929) (lf 9371783742546483036184)) (node (node (lf 102815948431523) (lf 8412679173491640680512) (lf 102815948431523) (lf 102815948431523)) (node (lf 117112149942421) (lf 134706147213392) (lf 117112149942421) (lf 117112149942421)) (lf 3260711) (lf 8043591158634331406380))) (node (node (node (lf 401417) (lf 7822257255745224917044) (lf 401417) (lf 401417)) (node (lf 9076653868811560468630) (lf 1117004865827848268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457250336) (lf 1143997877296545816)) (node (node (lf 88520954912905) (lf 963880283634581558) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691389089) (lf 1144050653250650218) (lf 106115691389089) (lf 106115691389089)) (lf 2097390) (lf 139647037456490)) (node (node (lf 15369281699) (lf 8412670162993851039802) (lf 15369281699) (lf 15369281699)) (node (lf 13490503816) (lf 1130525562998865952) (lf 13490503816) (lf 13490503816)) (lf 1153058959936684220) (lf 1035937875659374616)) (node (node (lf 846773498580123788) (lf 1116998268758081600) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1108007568553951382) (lf 828753600833699860) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3506491) (lf 837764095804915756)))) (node (node (node (node (lf 1335429) (lf 1144024268058640428) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 1035945575461994582) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275530) (lf 8191210140623480274976) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440987)) (node (node (lf 10182836929063844724740) (lf 918833287144243252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576050203) (lf 9150611997831264501844) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 954865384644313146)) (node (node (lf 14832328853) (lf 8043744286519220420662) (lf 14832328853) (lf 14832328853)) (node (lf 14161633475) (lf 1103512759717183496) (lf 14161633475) (lf 14161633475)) (lf 2056371) (lf 7896017195049270280216)) (node (node (lf 12282355879) (lf 9150620990736868098106) (lf 12282355879) (lf 12282355879)) (node (lf 120960038027460) (lf 1130525563669954602) (lf 120960038027460) (lf 120960038027460)) (lf 17249018049) (lf 8265105198911463276568))) (node (node (node (lf 11074117765) (lf 9371900847131911159852) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 126457259835494) (lf 12550824099) (lf 12550824099)) (node (lf 1843421) (lf 855785095679164458) (lf 1843421) (lf 1843421)) (lf 3482023)) (node (node (lf 1237015) (lf 8412724202890844700724) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1026938369899003990) (lf 12953559221) (lf 12953559221)) (lf 1108016365720846534) (lf 13422878826)) (node (node (lf 6510092321) (lf 1144014369366818870) (lf 6510092321) (lf 6510092321)) (node (lf 125907571875973) (lf 1130488178931875862) (lf 125907571875973) (lf 125907571875973)) (lf 7986798647) (lf 9150404799263056248856)) (node (node (lf 96768164659336) (lf 8486421113790339317824) (lf 96768164659336) (lf 96768164659336)) (node (lf 5839151171) (lf 138001460625470) (lf 5839151171) (lf 5839151171)) (lf 3162391) (lf 8486529178191163850776))) (node (node (node (lf 13758472325) (lf 1026915280154820652) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503578662) (lf 8412697194487219961932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140202699612375) (lf 3441023)) (node (node (lf 13745439023113) (lf 9150422830154240180278) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 9150612004428334268512) (lf 140200551833775) (lf 140200551833775)) (lf 827469) (lf 1026938371845161046)) (node (node (lf 12013854883) (lf 109963645894714) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 1130507970409906202) (lf 127007486189767) (lf 127007486189767)) (lf 1153058410315284664) (lf 8043645190834743672856)) (node (node (lf 102266259726498) (lf 8265123235300205346880) (lf 102266259726498) (lf 102266259726498)) (node (lf 9003002017000365523092) (lf 7010438362724686807048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244331) (lf 6863008545114027376684))) (node (node (node (lf 663601) (lf 7896071253637961613364) (lf 663601) (lf 663601)) (node (lf 136901614297269) (lf 8412679184486756958292) (lf 136901614297269) (lf 136901614297269)) (lf 1153045214564941984) (lf 109963243479092)) (node (node (lf 828750302635278484) (lf 1117002670965456950) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 141300197630113) (lf 1130491476527284232) (lf 141300197630113) (lf 141300197630113)) (lf 2097328) (lf 7084324427007554584600)) (node (node (lf 12148121765) (lf 8265105217603160948794) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 1130507971080994852) (lf 58829979607107) (lf 58829979607107)) (lf 1720444884563640382) (lf 7822338305145354944536)) (node (node (lf 11879702695) (lf 963882483865796684) (lf 11879702695) (lf 11879702695)) (node (lf 6510272597) (lf 828753600967917590) (lf 6510272597) (lf 6510272597)) (lf 3408193) (lf 7822284272944942678060)))) (node (node (node (node (lf 1597575) (lf 8412634126500250615852) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1008926176720978010) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 828755801064947750) (lf 122610245066955) (lf 122610245066955)) (lf 3342687)) (node (node (lf 12147925139) (lf 8412670159695316156468) (lf 12147925139) (lf 12147925139)) (node (lf 1414162721943142426) (lf 1117009263874359380) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7047258149) (lf 1116994971229945914)) (node (node (lf 12684894349) (lf 9150548930943806783542) (lf 12684894349) (lf 12684894349)) (node (lf 11953940565911115702276) (lf 1130500272888872972) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9224480056518695862450) (lf 810731502924365848)) (node (node (lf 11879637157) (lf 954873085050912832) (lf 11879637157) (lf 11879637157)) (node (lf 13893198023) (lf 138000521101360) (lf 13893198023) (lf 13893198023)) (lf 3195139) (lf 9150548914451132366872))) (node (node (node (lf 13221798021) (lf 8486466138791496826924) (lf 13221798021) (lf 13221798021)) (node (lf 169328347856932) (lf 139651399532650) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 1071961177267748926) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 1252047977019793426) (lf 9371972909123995729972) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1548469) (lf 1117010363385987158) (lf 1548469) (lf 1548469)) (lf 1108016365720617126) (lf 963882479503720524)) (node (node (lf 123708011454617) (lf 7822284280641524072506) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182341) (lf 1130500273559961622) (lf 125908377182341) (lf 125908377182341)) (lf 16712130775) (lf 7527109335172172431384)) (node (node (lf 1400875) (lf 7896161332227578953792) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 134703462613062) (lf 14295916691) (lf 14295916691)) (lf 3293463) (lf 9371981900930087698456))) (node (node (node (lf 1433735) (lf 9150620983040286703660) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 8412724216084984234060) (lf 101717107859607) (lf 101717107859607)) (lf 1144037465621479630) (lf 810731504870522904)) (node (node (lf 1677910025) (lf 7896071254737473241142) (lf 1677910025) (lf 1677910025)) (node (lf 1144019871287656622) (lf 1144037459111002208) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 69826438324327) (lf 1144031962157006934)) (node (node (lf 8338730055520019054755) (lf 8265060181606887161914) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1130525562596212762) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056379) (lf 864774698452910104)) (node (node (lf 3288703019) (lf 8412724209487914467392) (lf 3288703019) (lf 3288703019)) (node (lf 6376054807) (lf 8191075019440519381000) (lf 6376054807) (lf 6376054807)) (lf 3506485) (lf 8043600165833586163756))) (node (node (node (lf 5570207763) (lf 864790091615698996) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 9371909876321398472788) (lf 16711622839) (lf 16711622839)) (lf 1859683) (lf 1008905281637974068)) (node (node (lf 1269787) (lf 8265060179407863906358) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 1130496974085505032) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1666396739890462770) (lf 7895981166252251250712)) (node (node (lf 15369412773) (lf 8412697184591615311930) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 138001058676774) (lf 120410416455883) (lf 120410416455883)) (lf 141304358756543) (lf 8412634115505134338072)) (node (node (lf 12819226795) (lf 1144026468960944204) (lf 12819226795) (lf 12819226795)) (node (lf 6510272537) (lf 855785094336987158) (lf 6510272537) (lf 6510272537)) (lf 3227973) (lf 8412580083304722071596))))) (node (node (node (node (node (lf 548869) (lf 954873083708735532) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 1035944475950366804) (lf 1450033) (lf 1450033)) (node (lf 8120967193) (lf 855766399552307222) (lf 8120967193) (lf 8120967193)) (lf 3195211)) (node (node (lf 14161191059) (lf 1026930678283665460) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 8412724220483030745172) (lf 16711622837) (lf 16711622837)) (lf 7181459523) (lf 918834388602028086)) (node (node (lf 14698111123) (lf 7896161326730020814902) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1103490769484300296) (lf 13356277955) (lf 13356277955)) (lf 2007219) (lf 774702705905336344)) (node (node (lf 125906229436549) (lf 1008908578226700346) (lf 125906229436549) (lf 125906229436549)) (node (lf 119860593524939) (lf 1130525563401519142) (lf 119860593524939) (lf 119860593524939)) (lf 9445881521099197104318) (lf 8043735262827291246616))) (node (node (node (lf 1409392645) (lf 7896161321232462676012) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 123158724952160) (lf 12282405043) (lf 12282405043)) (node (lf 9224362949183415074970) (lf 909828290939273254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3228009)) (node (node (lf 14295441557) (lf 963869283418030132) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029082) (lf 9371927891819419615318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099004218327990436) (lf 1144019867529101376)) (node (node (lf 990879889287708812) (lf 8412724203990356328502) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125907840311491) (lf 1130525561656688652) (lf 125907840311491) (lf 125907840311491)) (lf 2023543) (lf 900819991233216536)) (node (node (lf 12416508041) (lf 1117002671636545600) (lf 12416508041) (lf 12416508041)) (node (lf 16040845519) (lf 16443179088) (lf 16040845519) (lf 16040845519)) (lf 3547567) (lf 981868288764755992))) (node (node (node (lf 1122313) (lf 981879283881033772) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 954875278302806092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1576312652513886294) (lf 999903577189777470) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3539321)) (node (node (lf 819738705199775878) (lf 7527109351664846848054) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823350956087) (lf 9150612001129799385178) (lf 69823350956087) (lf 69823350956087)) (lf 7449960523) (lf 1008922873824018516)) (node (node (lf 2886000675) (lf 864793390150582330) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1130525562327777302) (lf 1630279) (lf 1630279)) (lf 16577781975) (lf 8412553050711841521688)) (node (node (lf 1342130966965354539) (lf 9371900858127027437632) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5704933397) (lf 138003608223824) (lf 5704933397) (lf 5704933397)) (lf 3227941) (lf 900818893063749676))) (node (node (node (lf 401421) (lf 819754095341912116) (lf 401421) (lf 401421)) (node (lf 9076653869361651925142) (lf 9150611993433217990732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510338081) (lf 963853892201398296)) (node (node (lf 88520954929301) (lf 9150449851752004452406) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028256) (lf 1144039658134257764) (lf 175926223028256) (lf 175926223028256)) (lf 17114718383) (lf 1035953267681312868)) (node (node (lf 10773348923200854310916) (lf 7896161328929044070458) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514207752328) (lf 1130507970812559392) (lf 110514207752328) (lf 110514207752328)) (lf 2105565) (lf 963880281621315608)) (node (node (lf 97318390292621) (lf 9150611986836148224064) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976533143) (lf 828753600296828940) (lf 122609976533143) (lf 122609976533143)) (lf 3359035) (lf 8043618180232095678508)))) (node (node (node (node (lf 1161964990027153412) (lf 1035937877001551916) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12953460911) (lf 981902379933450326) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248956256280) (lf 855785095008075808) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 3391829)) (node (node (lf 1220629) (lf 7896125296833490157620) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 9371954912317672259668) (lf 16711622809) (lf 16711622809)) (lf 15504007363) (lf 1116992772206690358)) (node (node (lf 10805797005) (lf 954863183674900534) (lf 10805797005) (lf 10805797005)) (node (lf 13624729795) (lf 1130525561388253192) (lf 13624729795) (lf 13624729795)) (lf 2023603) (lf 900818891721572376)) (node (node (lf 161635054706722) (lf 9150611983537613340730) (lf 161635054706722) (lf 161635054706722)) (node (lf 44535388921925) (lf 1130512369530224682) (lf 44535388921925) (lf 44535388921925)) (lf 17249067201) (lf 954846691000483864))) (node (node (node (lf 10000343173) (lf 8486457131592242069548) (lf 10000343173) (lf 10000343173)) (node (lf 12550856883) (lf 125357748207716) (lf 12550856883) (lf 12550856883)) (node (lf 1810651) (lf 1071957877524906022) (lf 1810651) (lf 1810651)) (lf 3457387)) (node (node (lf 14295670933) (lf 981883681927544884) (lf 14295670933) (lf 14295670933)) (node (lf 12685107381) (lf 9150593984532266614870) (lf 12685107381) (lf 12685107381)) (lf 57731273252903) (lf 123158725189728)) (node (node (lf 990895282853150860) (lf 9150611981338590085174) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 112713432342661) (lf 1130500273425743892) (lf 112713432342661) (lf 112713432342661)) (lf 8523800679) (lf 8264961083723387158552)) (node (node (lf 12416589961) (lf 8043699256020504772672) (lf 12416589961) (lf 12416589961)) (node (lf 6107603027) (lf 134706147819630) (lf 6107603027) (lf 6107603027)) (lf 3178773) (lf 1008889886529028120))) (node (node (node (lf 1155085) (lf 1008900881645305900) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 8412679180088710447180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123710025162959) (lf 3359103)) (node (node (lf 963870385950048390) (lf 8264979114614571089974) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691372719) (lf 9372063002007264231514) (lf 106115691372719) (lf 106115691372719)) (lf 876645) (lf 1144030862645379156)) (node (node (lf 12013838499) (lf 1008916280176803898) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 1130496975293464602) (lf 118210990497987) (lf 118210990497987)) (lf 206716307161192) (lf 900825488791437336)) (node (node (lf 95669055742114) (lf 963875880487796800) (lf 95669055742114) (lf 95669055742114)) (node (lf 1098999269653364932) (lf 138004682096720) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3309863) (lf 8264952087519248678956))) (node (node (node (lf 663561) (lf 837768493851426868) (lf 663561) (lf 663561)) (node (lf 106115288719541) (lf 1144026463994724428) (lf 106115288719541) (lf 106115288719541)) (lf 141302345490593) (lf 109962706608172)) (node (node (lf 101715631349909) (lf 1008916279908368438) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691323553) (lf 1130480481410842632) (lf 106115691323553) (lf 106115691323553)) (lf 17181819056) (lf 1144050653854679160)) (node (node (lf 99517413499043) (lf 954865382698156090) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490487432) (lf 1130496975964553252) (lf 13490487432) (lf 13490487432)) (lf 2089087) (lf 109961364193304)) (node (node (lf 846771849111306380) (lf 1144019866924957760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1108003719927611542) (lf 828750302432985110) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522875) (lf 9150422824656682041388)))) (node (node (node (node (lf 1597573) (lf 7822338316140471222316) (lf 1597573) (lf 1597573)) (node (lf 1450157) (lf 117661166813270) (lf 1450157) (lf 1450157)) (node (lf 1558297154224275482) (lf 855771897110446112) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490139)) (node (node (lf 10182981044251920580612) (lf 9150503893848021368884) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1414164371814629418) (lf 9371972926716181774420) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 57731139264549) (lf 963872583899070522)) (node (node (lf 12684845197) (lf 8265105215404137693238) (lf 12684845197) (lf 12684845197)) (node (lf 15235375299) (lf 1130488178260787212) (lf 15235375299) (lf 15235375299)) (lf 1859795) (lf 8264952076524132401176)) (node (node (lf 15503646887) (lf 1116994970223198266) (lf 15503646887) (lf 15503646887)) (node (lf 120960038027404) (lf 138001058758704) (lf 120960038027404) (lf 120960038027404)) (lf 2105569) (lf 8412679151501408124952))) (node (node (node (lf 13221601413) (lf 8043744281021662281772) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 1117019164847833190) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 855785096081817648) (lf 14832804045) (lf 14832804045)) (lf 3359091)) (node (node (lf 30238247673875) (lf 1008905279691817012) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 9150611998930776129622) (lf 12953559213) (lf 12953559213)) (lf 1108016365720846502) (lf 136352864723064)) (node (node (lf 12953329817) (lf 9372062982216054931510) (lf 12953329817) (lf 12953329817)) (node (lf 125908377247941) (lf 1130491477466808342) (lf 125908377247941) (lf 125908377247941)) (lf 7986667575) (lf 9371765728147973521432)) (node (node (lf 101166211170440) (lf 918839884214009920) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430150867) (lf 1130525565012131902) (lf 14430150867) (lf 14430150867)) (lf 3211543) (lf 1026904285038542872))) (node (node (node (lf 112711552835717) (lf 9150611975841031946284) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 981896876067078220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140202699579599) (lf 3473791)) (node (node (lf 1677910037) (lf 900825490804703286) (lf 1677910037) (lf 1677910037)) (node (lf 864796144299327662) (lf 9371972933313251541088) (lf 864796144299327662) (lf 864796144299327662)) (lf 827437) (lf 1035945571099918422)) (node (node (lf 15235080355) (lf 1144024268998164538) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 1130512368456482842) (lf 127008023060679) (lf 127008023060679)) (lf 140754200461496) (lf 8265006119719660945432)) (node (node (lf 1417261) (lf 8412697187890150195264) (lf 1417261) (lf 1417261)) (node (lf 1098999269653250196) (lf 8191029983444245594120) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375413) (lf 900819992575393836))) (node (node (node (lf 1204243) (lf 8043645206227906461748) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 8486466160781729382484) (lf 12953526455) (lf 12953526455)) (lf 1153045214564941984) (lf 918833289090400308)) (node (node (lf 828746454143238280) (lf 1144024268729729078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9445602264933595545776) (lf 1130493675550572552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 974931) (lf 900814493674995736)) (node (node (lf 11611185285) (lf 8412679170193105797178) (lf 11611185285) (lf 11611185285)) (node (lf 1486237360156401730) (lf 1130496976098770982) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1720444884563509310) (lf 7896125281440327368728)) (node (node (lf 12819243183) (lf 1026932878649098316) (lf 12819243183) (lf 12819243183)) (node (lf 8120885333) (lf 7010510428015306260502) (lf 8120885333) (lf 8120885333)) (lf 3440961) (lf 7896071249239915102252)))) (node (node (node (node (lf 1335443) (lf 8486421102795223040044) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 1026940575230492762) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 828759099599880230) (lf 122610245001371) (lf 122610245001371)) (lf 3490145)) (node (node (lf 14295408787) (lf 954862084163272756) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 1144030862041235540) (lf 105015911276715) (lf 105015911276715)) (lf 13134550210374361710628) (lf 109964048785472)) (node (node (lf 14832377997) (lf 9371909859828724056118) (lf 14832377997) (lf 14832377997)) (node (lf 112713432342723) (lf 138001058463756) (lf 112713432342723) (lf 112713432342723)) (lf 2040053) (lf 9150395792063801491480)) (node (node (lf 12416508069) (lf 963880284305670208) (lf 12416508069) (lf 12416508069)) (node (lf 14966972619) (lf 134702926594110) (lf 14966972619) (lf 14966972619)) (lf 3227907) (lf 9371909843336049639448))) (node (node (node (lf 1122439) (lf 963864885371519020) (lf 1122439) (lf 1122439)) (node (lf 169328347856916) (lf 1144050658216755320) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 999907981276201030) (lf 53332690034775) (lf 53332690034775)) (lf 3375481)) (node (node (lf 100615582834835) (lf 1116991671688314932) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548461) (lf 8412724223781565628506) (lf 1548461) (lf 1548461)) (lf 9076870067985174806694) (lf 1026932874287022156)) (node (node (lf 123158188531864) (lf 7896071256936496496698) (lf 123158188531864) (lf 123158188531864)) (node (lf 7822338331541218279556) (lf 138001058545686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712130743) (lf 7822257240352062128152)) (node (node (lf 58826892337187) (lf 8265096213702441074752) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698602707) (lf 138001997496390) (lf 14698602707) (lf 14698602707)) (lf 3326231) (lf 1116976278525526040))) (node (node (node (lf 1695879) (lf 1116987273641803820) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 8486511192379956658252) (lf 100617327796375) (lf 100617327796375)) (lf 1144037465621446862) (lf 819738704125280280)) (node (node (lf 18143619751945) (lf 8043645207327418089526) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019321196298414) (lf 9372063005305799114848) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 17114718439) (lf 1144034161180262490)) (node (node (lf 1351717) (lf 8412634134196832010298) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1130493677161185312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2105595) (lf 9150449835259330035736)) (node (node (lf 24741897609229) (lf 8486511185782886891584) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839052823) (lf 828753600028393480) (lf 5839052823) (lf 5839052823)) (lf 3359031) (lf 8412535047308448284716))) (node (node (node (lf 1812127763) (lf 918844287226576948) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297241) (lf 8412697198885266473044) (lf 136901614297241) (lf 136901614297241)) (lf 6913040483) (lf 1026919680147488820)) (node (node (lf 155035032051730) (lf 8412634131997808754742) (lf 155035032051730) (lf 155035032051730)) (node (lf 4765294659) (lf 1130500272620437512) (lf 4765294659) (lf 4765294659)) (lf 2023669) (lf 8043555118842196099096)) (node (node (lf 15369281669) (lf 8486484160886587736122) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 1130507971215212582) (lf 120410282221763) (lf 120410282221763)) (lf 140203773386943) (lf 8486421091800106762264)) (node (node (lf 16040452267) (lf 963886881912307796) (lf 16040452267) (lf 16040452267)) (node (lf 8120885273) (lf 999900282413105174) (lf 8120885273) (lf 8120885273)) (lf 3260741) (lf 8486367059599694495788))))) (node (node (node (node (node (lf 286739) (lf 963880282963492908) (lf 286739) (lf 286739)) (node (lf 4362477613) (lf 116561655185492) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248956272724) (lf 828753601236353050) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3244363)) (node (node (lf 10403111059) (lf 1117002670831239220) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 8486511196778003169364) (lf 12953526425) (lf 12953526425)) (lf 15504023779) (lf 954863185621057590)) (node (node (lf 14698373275) (lf 8043735279319965663286) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 1130512367248523272) (lf 13624713411) (lf 13624713411)) (lf 2056439) (lf 9150359763266782461976)) (node (node (lf 8412526040113556504708) (lf 9150593969139103825978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119860459299010) (lf 1130500274902138922) (lf 119860459299010) (lf 119860459299010)) (lf 17249067257) (lf 8265096191712208519192))) (node (node (node (lf 2483200005) (lf 8043735273822407524396) (lf 2483200005) (lf 2483200005)) (node (lf 12550840499) (lf 1117015866312949856) (lf 12550840499) (lf 12550840499)) (node (lf 15101305051) (lf 101166210482214) (lf 15101305051) (lf 15101305051)) (lf 3342697)) (node (node (lf 117110136316053) (lf 9150548929844295155764) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150619963546) (lf 8412724221582542372950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 134155788124324) (lf 112163608911948)) (node (node (lf 990895282853200020) (lf 1008906379203444790) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 125908377182403) (lf 1130488178797658132) (lf 125908377182403) (lf 125908377182403)) (lf 8523817079) (lf 7527091320773662916632)) (node (node (lf 12416589989) (lf 1144024269400817728) (lf 12416589989) (lf 12416589989)) (node (lf 184724396580940) (lf 16845832272) (lf 184724396580940) (lf 184724396580940)) (lf 3383707) (lf 9371927857734559154200))) (node (node (node (lf 13490004101) (lf 9150566939844758159404) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 9150539935839179931724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195735) (lf 8781650082664010203198) (lf 123710025195735) (lf 123710025195735)) (lf 3187075)) (node (node (lf 963853893275631750) (lf 7822257256844736544822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 9371972930014716657754) (lf 69823216705591) (lf 69823216705591)) (lf 7181262891) (lf 1026937272333533268)) (node (node (lf 3422871587) (lf 9150449853951027707962) (lf 3422871587) (lf 3422871587)) (node (lf 179226167271490) (lf 1130491477735243802) (lf 179226167271490) (lf 179226167271490)) (lf 16577781943) (lf 837753100688637976)) (node (node (lf 1342130966965346338) (lf 8043744292016778559552) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5704818709) (lf 16442523728) (lf 5704818709) (lf 5704818709)) (lf 3211559) (lf 7527082324569524437036))) (node (node (node (lf 663565) (lf 7084387492795500675124) (lf 663565) (lf 663565)) (node (lf 9076626847213796245654) (lf 9371972922318135263308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332689952801) (lf 1008889888475185176)) (node (node (lf 88520954929289) (lf 918844287360794678) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926222913568) (lf 9372063007504822370404) (lf 175926222913568) (lf 175926222913568)) (lf 1144045712428351662) (lf 1117018060974129252)) (node (node (lf 11611185315) (lf 8043735281518988918842) (lf 11611185315) (lf 11611185315)) (node (lf 110514207752328) (lf 1130514567882424352) (lf 110514207752328) (lf 110514207752328)) (lf 2105533) (lf 1008916277895102488)) (node (node (lf 97318390243469) (lf 9371972915721065496640) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951430) (lf 828744804740546580) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391803) (lf 8264979109117012951084)))) (node (node (node (node (lf 1106053) (lf 109962706370604) (lf 1106053) (lf 1106053)) (node (lf 1450159) (lf 1008923977697722454) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 7305766425083811184672) (lf 1794139) (lf 1794139)) (lf 3277145)) (node (node (lf 46732801122323) (lf 8043699249423435006004) (lf 46732801122323) (lf 46732801122323)) (node (lf 9150449853405433594008) (lf 8486529211176512684116) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15504007331) (lf 1144014369970962486)) (node (node (lf 10403094669) (lf 9150539923744552026166) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 134699302060040) (lf 14161600707) (lf 14161600707)) (lf 2056419) (lf 7527082313574408159256)) (node (node (lf 12282290339) (lf 9371972912422530613306) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 1130514568553513002) (lf 44535388921869) (lf 44535388921869)) (lf 2105593) (lf 9150539907251877609496))) (node (node (node (lf 11074084997) (lf 954857686116761644) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 1117018065336205412) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 8191210143922015158310) (lf 15101305045) (lf 15101305045)) (lf 3506539)) (node (node (lf 117110136283269) (lf 9150566944242804670516) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107373) (lf 9371954913417183887446) (lf 12685107373) (lf 12685107373)) (lf 61029808136231) (lf 125357748445284)) (node (node (lf 1318945) (lf 9371972910223507357750) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 1130507970007253012) (lf 125908377215173) (lf 125908377215173)) (lf 8523800663) (lf 8412535036313332006936)) (node (node (lf 828759099600830600) (lf 8265060184905422045248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5704933443) (lf 1130512370872401982) (lf 5704933443) (lf 5704933443)) (lf 3195157) (lf 9150593950447406153752))) (node (node (node (lf 1207006484530044932) (lf 9150593961442522431532) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1499191) (lf 8486466156383682871372) (lf 1499191) (lf 1499191)) (lf 140202833862871) (lf 3383707)) (node (node (lf 1253401) (lf 8412553067204515938358) (lf 1253401) (lf 1253401)) (node (lf 105015911309487) (lf 8486529217773582450784) (lf 105015911309487) (lf 105015911309487)) (lf 876621) (lf 981902375571374166)) (node (node (lf 15235063971) (lf 1026930678686318650) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 1130500273828397082) (lf 127007083520195) (lf 127007083520195)) (lf 140754200477940) (lf 7822284261949826400280)) (node (node (lf 102266259734699) (lf 9150548936441364922432) (lf 102266259734699) (lf 102266259734699)) (node (lf 1098999269653364884) (lf 828743704423596040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326247) (lf 810742498040643628))) (node (node (node (lf 401441) (lf 900825490670485556) (lf 401441) (lf 401441)) (node (lf 12416639157) (lf 9372062994310682837068) (lf 12416639157) (lf 12416639157)) (lf 140752589668572) (lf 1008900883591462956)) (node (node (lf 6789122479188201341064) (lf 1026930678417883190) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557105825) (lf 1130485978969063432) (lf 106115557105825) (lf 106115557105825)) (lf 1949872) (lf 6641602569237720039448)) (node (node (lf 125905692565667) (lf 9371900854828492554298) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1130500274499485732) (lf 1663051) (lf 1663051)) (lf 69826438225983) (lf 1117002668952191000)) (node (node (lf 846773498580074636) (lf 9372062987713613070400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108007568553853078) (lf 7010483406417541988374) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935) (lf 900825490133614636)))) (node (node (node (node (lf 1204359) (lf 8043699245025388494892) (lf 1204359) (lf 1204359)) (node (lf 12953460909) (lf 1117010368754810966) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224209946) (lf 828753601907441700) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211615)) (node (node (lf 10268876947) (lf 7896161325630509187124) (lf 10268876947) (lf 10268876947)) (node (lf 1414164371814629402) (lf 1035944469642133588) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6778806309) (lf 981886982408585274)) (node (node (lf 10805747853) (lf 8412679167994082541622) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (lf 1859763) (lf 8412526029114077249560)) (node (node (lf 127005875364007) (lf 1144016568390074426) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 1130507971886301232) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105537) (lf 8486466127796380549144))) (node (node (node (lf 11074183301) (lf 8265105209906579554348) (lf 11074183301) (lf 11074183301)) (node (lf 6863008549520194945170) (lf 1144040762612105318) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810645) (lf 104465953325118) (lf 1810645) (lf 1810645)) (lf 3391859)) (node (node (lf 47832447000599) (lf 8486529193584326639668) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581245) (lf 9371972927815693402198) (lf 1581245) (lf 1581245)) (lf 1071983720075411622) (lf 139651399606398)) (node (node (lf 15100813465) (lf 900825491073138746) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289221) (lf 1130493676490096662) (lf 117111747289221) (lf 117111747289221)) (lf 17114800375) (lf 7084387477402337886232)) (node (node (lf 101166882275464) (lf 9150503900445091135552) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698586323) (lf 138001460822078) (lf 14698586323) (lf 14698586323)) (lf 3227927) (lf 9150611964845915668504))) (node (node (node (lf 13758734477) (lf 9371972904725949218860) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091751) (lf 9150566957436944203852) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708973774) (lf 3506559)) (node (node (lf 18143619768329) (lf 7527136373262611120182) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019871287689398) (lf 9371981940512506298464) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 630829) (lf 117656804737110)) (node (node (lf 12013887651) (lf 7822338323837052616762) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1130514567479771162) (lf 127008023044291) (lf 127008023044291)) (lf 2089211) (lf 8412580072309605793816)) (node (node (lf 26941055131685) (lf 981890278997311552) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 828750301493461000) (lf 1761367) (lf 1761367)) (lf 3391797) (lf 7527091331768779194412))) (node (node (node (lf 1543675923) (lf 8265006135112823734324) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 963886875604074580) (lf 136902151184567) (lf 136902151184567)) (lf 140752589668512) (lf 954862086109429812)) (node (node (lf 828750302635278472) (lf 7822338321638029361206) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9445602264933595545760) (lf 1103473177297993736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 811059) (lf 7527046284777389129752)) (node (node (lf 15369347237) (lf 9371909862027747311674) (lf 15369347237) (lf 15369347237)) (node (lf 1486246156249423938) (lf 1130500274633703462) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 14093884494345342271550) (lf 8043699234030272217112)) (node (node (lf 16040468655) (lf 112163608674380) (lf 16040468655) (lf 16040468655)) (node (lf 5839167513) (lf 8191102048734865047574) (lf 5839167513) (lf 5839167513)) (lf 3522881) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597587) (lf 918828889097732140) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 1144034165542338650) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 855785095410728998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 117110136283283) (lf 8043744285419708792884) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 9372062998708729348180) (lf 105015911211163) (lf 105015911211163)) (lf 125909316706469) (lf 954868683179196480)) (node (node (lf 12684796045) (lf 8265123229802647207990) (lf 12684796045) (lf 12684796045)) (node (lf 117111478853827) (lf 1130507969470382092) (lf 117111478853827) (lf 117111478853827)) (lf 2007269) (lf 9371756720948718764056)) (node (node (lf 11208532105) (lf 1008916280579457088) (lf 11208532105) (lf 11208532105)) (node (lf 16040714443) (lf 138001461477438) (lf 16040714443) (lf 16040714443)) (lf 3260675) (lf 8265123213309972791320))) (node (node (node (lf 1237127) (lf 9150548925446248644652) (lf 1237127) (lf 1237127)) (node (lf 169328347742228) (lf 7896161338824648720460) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701915) (lf 1071965575314260038) (lf 69825498701915) (lf 69825498701915)) (lf 3408249)) (node (node (lf 118207768879251) (lf 1144013269855191092) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1008926170412744794) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 1035940073541779532)) (node (node (lf 1335331) (lf 8043645209526441345082) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1130507970141470742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114783975) (lf 7896044216647034552344)) (node (node (lf 58827831877675) (lf 8412670166292385923136) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130525565549002822) (lf 14430134467) (lf 14430134467)) (lf 3162395) (lf 1143997876692402200))) (node (node (node (lf 1695919) (lf 1144008871808679980) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 1008918473831350348) (lf 135801968320663) (lf 135801968320663)) (lf 1144036915530088654) (lf 864774700399067160)) (node (node (lf 2214797333) (lf 8265006136212335362102) (lf 2214797333) (lf 2214797333)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 123154362876000)) (node (node (lf 55528894275619) (lf 918836585679126586) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 1130494776672829472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056413) (lf 9371810764144247308312)) (node (node (lf 3020251173) (lf 1008911876761583680) (lf 3020251173) (lf 3020251173)) (node (lf 47834326425623) (lf 8191102041038283653128) (lf 47834326425623) (lf 47834326425623)) (lf 3408183) (lf 8486322023603420708908))) (node (node (node (lf 5570224147) (lf 954873084245606452) (lf 5570224147) (lf 5570224147)) (node (lf 12953526453) (lf 981901274113589332) (lf 12953526453) (lf 12953526453)) (lf 7181475939) (lf 98965107064884)) (node (node (lf 155037179535378) (lf 918834386655871030) (lf 155037179535378) (lf 155037179535378)) (node (lf 5033730115) (lf 134702523547656) (lf 5033730115) (lf 5033730115)) (lf 2056437) (lf 8264916047727113371672)) (node (node (lf 99517413499013) (lf 981886980462428218) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439491) (lf 1130514568285077542) (lf 120410416439491) (lf 120410416439491)) (lf 9445881521099734106334) (lf 918817893981454360)) (node (node (lf 12819226791) (lf 981901280421822548) (lf 12819226791) (lf 12819226791)) (node (lf 8120967253) (lf 101165136936982) (lf 8120967253) (lf 8120967253)) (lf 3342661) (lf 864785693569187884))))) (node (node (node (node (node (lf 548883) (lf 1008916279237279788) (lf 548883) (lf 548883)) (node (lf 11879702701) (lf 1117009269243183188) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248285167640) (lf 828753601639006240) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3244369)) (node (node (lf 14161207443) (lf 1144024268595511348) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1008922871877861460) (lf 16711688377) (lf 16711688377)) (lf 15369789635) (lf 963870384875814966)) (node (node (lf 119859250946194) (lf 8265096208204882935862) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161584323) (lf 1130514566271811592) (lf 14161584323) (lf 14161584323)) (lf 2023651) (lf 9371720692151699734552)) (node (node (lf 1368103) (lf 9371954898024021098554) (lf 1368103) (lf 1368103)) (node (lf 119860593516738) (lf 138001058709546) (lf 119860593516738) (lf 119860593516738)) (lf 2105599) (lf 8412670144302153367576))) (node (node (node (lf 4630683653) (lf 8265096202707324796972) (lf 4630683653) (lf 4630683653)) (node (lf 12148170915) (lf 1144037464077221984) (lf 12148170915) (lf 12148170915)) (node (lf 14832853205) (lf 999900283486847014) (lf 14832853205) (lf 14832853205)) (lf 3391851)) (node (node (lf 12147925125) (lf 9371909858729212428340) (lf 12147925125) (lf 12147925125)) (node (lf 9224218816401005428890) (lf 8486511197877514797142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 61029942616135) (lf 116561655423060)) (node (node (lf 990895282853200012) (lf 9371954895824997842998) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 117111747322053) (lf 1130491477332590612) (lf 117111747322053) (lf 117111747322053)) (lf 8121147495) (lf 7822239225953552613400)) (node (node (lf 11879620745) (lf 7822338327135587500096) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 16443179112) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 8412724187497681911832))) (node (node (node (lf 13490135177) (lf 9371927868729675431980) (lf 13490135177) (lf 13490135177)) (node (lf 9002839869819446395028) (lf 8043744298613848326220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123710025195727) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 7896044233139708969014) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115691405495) (lf 1117012562409242714) (lf 106115691405495) (lf 106115691405495)) (lf 61030076604459) (lf 116557293109332)) (node (node (lf 11208532131) (lf 954873084648259642) (lf 11208532131) (lf 11208532131)) (node (lf 179227241013314) (lf 1130493676758532122) (lf 179227241013314) (lf 179227241013314)) (lf 16577650871) (lf 9150422813661565763608)) (node (node (lf 102816082665643) (lf 8265105220901695832128) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531270608053633044) (lf 16845176912) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227943) (lf 7822230229749414133804))) (node (node (node (lf 270345) (lf 900822192135553076) (lf 270345) (lf 270345)) (node (lf 9076653869361651826838) (lf 9150621000632472748108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510223393) (lf 1116976279532273688)) (node (node (lf 101715631349911) (lf 954873084379824182) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691389105) (lf 1117019159479009382) (lf 106115691389105) (lf 106115691389105)) (lf 17248936113) (lf 136348502524010)) (node (node (lf 12148056227) (lf 8265096210403906191418) (lf 12148056227) (lf 12148056227)) (node (lf 110514207752328) (lf 137999447359520) (lf 110514207752328) (lf 110514207752328)) (lf 1810621) (lf 1026930676404617240)) (node (node (lf 846773498580123812) (lf 1035933474525855808) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 999917328870719638) (lf 828750302298767380) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440955) (lf 8412553061706957799468)))) (node (node (node (node (lf 1204357) (lf 1117002670294368300) (lf 1204357) (lf 1204357)) (node (lf 12953460911) (lf 1026938376207237206) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 855771895499833376) (lf 52232909840411) (lf 52232909840411)) (lf 3391835)) (node (node (lf 46732801155093) (lf 8265060178308352278580) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1026937270387376212) (lf 1531963) (lf 1531963)) (lf 1035953273856082082) (lf 109963646132282)) (node (node (lf 12684845205) (lf 9371900852629469298742) (lf 12684845205) (lf 12684845205)) (node (lf 15235342531) (lf 137997836943368) (lf 15235342531) (lf 15235342531)) (lf 2056403) (lf 7822230218754297856024)) (node (node (lf 15503515811) (lf 1035930175990972474) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 138000118448170) (lf 112713566560397) (lf 112713566560397)) (lf 17249018081) (lf 9371900836136794882072))) (node (node (node (lf 13221568645) (lf 9150539918246993887276) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1144039663100477540) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 8191246172719034187814) (lf 15101305037) (lf 15101305037)) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 9371927873127721943092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548475) (lf 8486529212276024311894) (lf 1548475) (lf 1548475)) (lf 108203214782563847118798918) (lf 126457260073062)) (node (node (lf 53330676293657) (lf 1116992771199942710) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 137998642053140) (lf 117111478853765) (lf 117111478853765)) (lf 8523800631) (lf 819738702179123224)) (node (node (lf 101166882275492) (lf 8412634137495366893632) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107619411) (lf 1130514569895690302) (lf 6107619411) (lf 6107619411)) (lf 3326229) (lf 9371954879332323426328))) (node (node (node (lf 11610988677) (lf 9371954890327439704108) (lf 11610988677) (lf 11610988677)) (node (lf 34638307581975) (lf 963882477557563468) (lf 34638307581975) (lf 34638307581975)) (lf 140202833862863) (lf 3408255)) (node (node (lf 18143619768341) (lf 837769593363054646) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866543) (lf 1026943867457142880) (lf 140200551866543) (lf 140200551866543)) (lf 876589) (lf 1008923973335646294)) (node (node (lf 11476983971) (lf 1035937877941076026) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 138001058578458) (lf 118211393167559) (lf 118211393167559)) (lf 1153058410315284664) (lf 7896071238244798824472)) (node (node (lf 102266125508770) (lf 9371909865326282195008) (lf 102266125508770) (lf 102266125508770)) (node (lf 1098995421161226388) (lf 828744803935240200) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195179) (lf 9150395803058917769260))) (node (node (node (lf 663585) (lf 7822284277342989189172) (lf 663585) (lf 663585)) (node (lf 101717107974297) (lf 8265105231896812109908) (lf 101717107974297) (lf 101717107974297)) (lf 123709958095008) (lf 1026915282100977708)) (node (node (lf 720660063086346376) (lf 109963377459254) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288670369) (lf 1130488177992351752) (lf 106115288670369) (lf 106115288670369)) (lf 17181819056) (lf 6862963498122637312024)) (node (node (lf 125906229436579) (lf 8043744288718243676218) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 138001058660388) (lf 58829979623499) (lf 58829979623499)) (lf 1720444884563640414) (lf 1144024266716463128)) (node (node (lf 11879702699) (lf 954875284611039308) (lf 11879702699) (lf 11879702699)) (node (lf 9076798001593970114710) (lf 8191075027137100775446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375425) (lf 7527136367765052981292)))) (node (node (node (node (lf 1335431) (lf 8265060173910305767468) (lf 1335431) (lf 1335431)) (node (lf 1581233) (lf 1144031966519083094) (lf 1581233) (lf 1581233)) (node (lf 1558295504352788506) (lf 855785095276511268) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 99516071190675) (lf 8265096207105371308084) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414164371814563866) (lf 9371981933915436531796) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 7047258181) (lf 1008908580172857402)) (node (node (lf 12684894357) (lf 963870382929657910) (lf 12684894357) (lf 12684894357)) (node (lf 11953868503918561476612) (lf 1130496974353940492) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1728691) (lf 8486313005409049673752)) (node (node (lf 8486322024707295297670) (lf 9372062984415078187066) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960037978252) (lf 1130514568956166192) (lf 120960037978252) (lf 120960037978252)) (lf 17248821441) (lf 963853890255241240))) (node (node (node (lf 13221666949) (lf 8412679162496524402732) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 136352864600170) (lf 1482805) (lf 1482805)) (node (lf 1810637) (lf 999903583229689918) (lf 1810637) (lf 1810637)) (lf 3424627)) (node (node (lf 1252030384833749010) (lf 9150611980239078457396) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12685058221) (lf 1035945569153761366) (lf 12685058221) (lf 12685058221)) (lf 1108012517094375590) (lf 954875280248963148)) (node (node (lf 15101075617) (lf 7527136375461634375738) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 1130496975025029142) (lf 125907840311429) (lf 125907840311429)) (lf 16712130791) (lf 900822190256504856)) (node (node (lf 101166882259080) (lf 9371864829330008408128) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295916739) (lf 1130514570432561222) (lf 14295916739) (lf 14295916739)) (lf 3277079) (lf 9371972893730832941080))) (node (node (node (lf 112161729912964) (lf 1035922479409578028) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015777091735) (lf 9371927886321861476428) (lf 105015777091735) (lf 105015777091735)) (lf 1144037465621479638) (lf 3539327)) (node (node (lf 2214797335) (lf 7822284278442500816950) (lf 2214797335) (lf 2214797335)) (node (lf 1144019871287689390) (lf 1117015860944126048) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1957999) (lf 1117010364392734806)) (node (node (lf 15235113123) (lf 8043699252721969889338) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 137999044706330) (lf 127008023109831) (lf 127008023109831)) (lf 2056411) (lf 8486367048604578218008)) (node (node (lf 26941055131661) (lf 9371927879724791709760) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376054855) (lf 7010483398720960593928) (lf 6376054855) (lf 6376054855)) (lf 3424565) (lf 7822239236948668891180))) (node (node (node (lf 1812111379) (lf 8412580087702768582708) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 9150548947436481200212) (lf 12416639129) (lf 12416639129)) (lf 140752589652128) (lf 963869285364187188)) (node (node (lf 828750302635262088) (lf 7896125297933001785398) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9445602264933595480224) (lf 1130494775062216712) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 679987) (lf 7822194189957278826520)) (node (node (lf 12148056197) (lf 8265123232001670463546) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 134702523793446) (lf 113813212455107) (lf 113813212455107)) (lf 141304358953183) (lf 8265060162915189489688)) (node (node (lf 11745452199) (lf 1117004871196672076) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 828759098526138390) (lf 8120967255) (lf 8120967255)) (lf 3547567) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597603) (lf 9150503889449974857772) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1026943873765376096) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 882806693175001126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391845)) (node (node (lf 10268876933) (lf 8265105214304626065460) (lf 10268876933) (lf 10268876933)) (node (lf 102816351084699) (lf 8265123247394833252438) (lf 102816351084699) (lf 102816351084699)) (lf 134155788370116) (lf 963875882433953856)) (node (node (lf 14832279693) (lf 8412697182392592056374) (lf 14832279693) (lf 14832279693)) (node (lf 125907571876035) (lf 1130514566540247052) (lf 125907571876035) (lf 125907571876035)) (lf 2007253) (lf 6863008534118911098904)) (node (node (lf 12416589991) (lf 1026930679088971840) (lf 12416589991) (lf 12416589991)) (node (lf 14966972615) (lf 134703463465030) (lf 14966972615) (lf 14966972615)) (lf 3293443) (lf 8412697165899917639704))) (node (node (node (lf 1368199) (lf 9371909854331165917228) (lf 1368199) (lf 1368199)) (node (lf 99517816152213) (lf 8265096220299510841420) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 122058139566174) (lf 69825498701911) (lf 69825498701911)) (lf 3424633)) (node (node (lf 118209782161559) (lf 9372062981116543303732) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356244535) (lf 9371954915616207143002) (lf 35738356244535) (lf 35738356244535)) (lf 197919140266084) (lf 1117004866834595916)) (node (node (lf 2617548835) (lf 8265006138411358617658) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1130514567211335702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114783959) (lf 8043618169236979400728)) (node (node (lf 1342104577746755618) (lf 954868681233039424) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14430134419) (lf 138002265931850) (lf 14430134419) (lf 14430134419)) (lf 3195163) (lf 9372062965723380514840))) (node (node (node (lf 13825851526) (lf 9372062976718496792620) (lf 13825851526) (lf 13825851526)) (node (lf 7010591510958326464662) (lf 9150593979034708475980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 109961364430872)) (node (node (lf 1677893641) (lf 8412580088802280210486) (lf 1677893641) (lf 1677893641)) (node (lf 35738356162593) (lf 9371981942711529554020) (lf 35738356162593) (lf 35738356162593)) (lf 16040911023) (lf 1117015861950873696)) (node (node (lf 55528894341157) (lf 9150503897146556252218) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 1130500274231050272) (lf 110514274869385) (lf 110514274869385)) (lf 2056381) (lf 918844285347528728)) (node (node (lf 26941055082509) (lf 9371954901322555981888) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 8191210127429340741640) (lf 52232641372183) (lf 52232641372183)) (lf 3424567) (lf 819749697295401004))) (node (node (node (lf 10134659219) (lf 963880283500363828) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 9150566961834990714964) (lf 136902151184565) (lf 136902151184565)) (lf 7181492323) (lf 1116991672695062580)) (node (node (lf 1270064576834265106) (lf 9150503894947532996662) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (lf 2007267) (lf 8412490000317058220056)) (node (node (lf 125906229502117) (lf 9371927876426256826426) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982156300482) (lf 134701315129382) (lf 981897982156300482) (lf 981897982156300482)) (lf 9445881521099734106302) (lf 9150503878454858579992)) (node (node (lf 16040452263) (lf 1008922878186094676) (lf 16040452263) (lf 16040452263)) (node (lf 6510256153) (lf 7305766419586253045782) (lf 6510256153) (lf 6510256153)) (lf 3211591) (lf 9150449846254446313516))))))
set_option maxRecDepth 524288 in
private def p23278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe413488e090c733fc2af84fd0aae1444282855904c6218c1228081020d16c628885050b620be4643826310c516c62af84fd0a2221e4470826d048509f60e9855b0ab22d2c0e681ef03f613ba0efc1df04fa2c941608b7b169e16c40d28aef00d22d325bdcb47169e2dbe27e850d09422ca4470892902be0be2594c27304da21e40af89e0964b13f4286855512622c945a38b6f04da2ca25b7c55f09fa1444286855504862ca2592cb4f093f156c0d284f084fb077c15e81d30abe13f428685550ab6093416282bf0dd227ac5b78b4f0336069413e828516922d3417b88bd0f7a093c0eb8b311626030c01881150036015c5928185011e127c1998a9a96df13f4288850d0aaa2d1c6438b29917a16de0af84a115c5077e15e85550b6e0b1415f89eb166a2dbc2aa82850f7a144464388bd19fe13f42ab850d0ab2041c04081df09422b8c0af8b2916b5077e0dc82ef0216077c58c81db16d92dbe2af855b05ea042c58d81db16dd2cd62af855b0b92157c2aa855b034a0a1c14282f715d21ef409b840315b116de67f82bd0abe1444282855b04420b042db8b350336069413488e1050e0a1417b892f0e5e04dc2018924966b33fc2af85110a0a156c59a45b799fe157c28885050ab616dc59ac26311c2172610b82f28b6f14442db826d190e23822dbccff09fa14342db886311c20a1c142892f0e5e1724579c15f094224a22e4c55d09fa14142878b3507f6245c20080d907d6242c57988ef06be0f2a2dbc4fd0a1a09cc25084d313c1088627e85110a1a14142aa893104c609a40cd84a109a62b8a048c295052e088410f821d009734a4048804b15de2d3c2d8c1ab03522d340ea8b4681232d445808cff167a34c458e810d02162cb45b180cf19fe2cf40868b2d016e16c42db86450c5e16ac2e480911a0200945bd819d16e134c60ed81d716e2069c5ca4d299a522d440338b630216018458e4091821a02445964d298aaa156469f804b05ae2d3c17cc27304fa218a025cd3f0abe15742aa85591a6234cc69482d705f2012c09582eb172534fe10081f31a1d0be610b855f0ab6343c58c8201021634a417c4cf199e20b5a69ec21f058a0a52325c64d0c96338a632cc6515dd34ee2ad84f09a7312dc2724d37840606d269ac3a308b134ce1018d0f19e233ca698c08119f12ca659480cf16692c5e01e8b169a5315542ac8d289a5b080c6874b1784ae030a58ac21d1a59077e0ef8b15162d171e31c85c69a5f01a40318aea83bf077c0eb8b6a9a5b08e465d82949a5719342f14d2985ae09cc16d4d278aae32245dd4d2580da01a45784d2399be152a58ac1d516293486670854a9a1715642aa85110a0a342c13282da8b4f191c2d345a58b4a192c2b94d11977634445e145c58286345c0e085c50c8e173a68fc13705f134461cf8d109a3b00cc02b4d1b88b20f9268cc39b08b9345e0a1818a9a23155c2aa8d109a2b09cc0d74d1380360742688c3e308b916d631c85b49a1f156c2754d0d8c8e16fa175c5590aaa07cc17582d69a1715642aa82e905ad342603f80c29a0f0624682c5b70c5e17222d6c6470b59340e10b82f88c4f19243134cff8ab2155c67f4d018286062267fc085020d33f62ae850f09fa0cb41e54cfb82f2321a67cc5590aae041a67bc39f08b9314e2928c5299eb156c2744cf38ab2155410082d699e3156c677c21709e133b62c384db0afd178628f832708660f2a2d1c5a30bc132ee65d85e299d714d46544ce9842e339e2ca84f099cb02fc1324ce38a4a15ca653cca70bc5338611d8cdf8c7a175632485d499bb148466e45a18c7e16842f982e099bb088c1224cdb8b1a14ec6524cd98a76146c2c882750aa1153e28d858d0a9d335e28d858d0a99335627b823a99a7052c0104cd18b4a17ba664c51b07663322667c3ab082533362978572999704bc1714cc981560f32663c5a50bde0b8a662c2e304a6330e2f785db8c9a176a660c0a3024932fe28f83b3086a028c1e645d78bae0b8c2d085f2997b192c65dc64d0ba532e621a8568996f0ff44144cb5843608ea659c04706d132c64248caf87ee20da656c0b504a532ae29c8ca98b22146c14385508c6f18dc27c45e98c2618742f44ca78c9a18ea652c51b0a99328e09b8476994316842ef8252993f13e430886410c6d32762ac82a3054a08c40e54c9b8c82175a107c20f00bd316e28684ff18b5326615a8568992f07dc0e54c9588660ccc1c84c938a3a127a648c52f05860942647c00f003a0cea646c2a300060524645c1f903950fb618583ec99130e641858386990f148413e82b10485154e2c78552854f156415682a6800715641534001800600041ed834501721804642c62f0b6d320e15582250485320602d80208297052c0a6851898ff0e6c1c34c7d89d213c463dc1f518f30e8c02f4c77885e0e4a63ac5070a260fa2639c5910aa531c656d853f155511a621e846898df10bc1cb4c6d8a36154a635c51b0a6a1542634c5550ab226521f6c39906fd0f9e1f6850907cd319e2ad855d08ed3196583840f1615318e2908179094931860c1816f0041317e287850118bb10dc15d856898b70ad462cc4370ad1315e0fd81cc8c3f192430f4c55885e15a2629c54b0ae218ec628c64d0c95313e1db83b90041313610f82bf0525312e0a781f7032d312621d83af0821311e4cd83f71339) (q (ReplayFast.packedGroup 6 0x1407f8aee800b0e841d184ad000e141428781c5000a03fc58541c5800e14142878b0701ff0f9425d4005895a03fc20780050c8e17fc30a81c501ca12ec1ea844308be085c09d44bb81ca00f42888505019206ac13041c5881e0e841d180070aba155c2aa855b0ab22c04582829105fe25fc0e2846d12ed071621f8344800b103c1d083a30aba156c30181c501ca00145d88bad05fe0dcc1c4838d163a00a402b821108da04ea002c3a30b9e16fc20785570ab20a4400284cf12f907162e7800715ee2c040a18291098a0712256c4ad16ae01bc5a244ad895a07d449e44ad81fe0e8c1d084ad0ada12ec34acb6900de253a2b6cbbf00de2d9225dc2910ab6157423985050a1e103c1f28648895b2ec40378b62837f001c578806f161103fe0038af903562e1a002c1bf000a050c07f8b7d081e2e0a173c3a3068d01865a584c50095001e003806700c201ac5b38b2102162d5a034cd13020d001e034806b1732001c03382e6800f001c034806100d612b425d44c7841a017a25dc5570a1a14142aa855917322ec45e58b6b052215b44be897f1786131c26c8bbf12f632241cd89d7097512b6035806100d2001c2ab855917322ec45b581f505221a5402f84ad033e2e92256c3a1131e155c28685050ab22e0425684b712f5236e49088da96c309dc1304b418522093c46449d7976a2efa2b6c5570aaa1564148856d12fd263e1d08bba929f0e8c5e146498aae15542ac897f12ee10fc4b741df8ab207cc0ef42e78aaa07cc2ac82d705ce0bac5b044ad89562f1a1b1c6470c050d0e58e8b291711001e00389d68087155c1c340078c9201a4030806b17322dac1488007008607c46938043057a10e428885050ab22eec5df8d1116822e040208269049e2dbc46784c71795010e1cf8bba800f01840358b2100d22e645b582910086155c28685050ab20d0c00381f1068e263c5e584bb07062e041c784ad06c6253a0f8c03f03e1001e324839b000d263e1a18347177e2f2c263898e96d72c845948b8e868f1434282855516f5001e035806100d219245b88bbf17322c8417f8b29171e001c32385ff16d60d1a003c5bf0b9e180c003498f868614342828559131e2e025dac557070e00640f8c1f100bd2dbe28685050aaa07d42728b6f096d2d066888b40800f0a440034b7b83ea34e25b8c3a317952dbe1cf805e931f12ec256898e965307bc5944b6b894e2f1a4ebc06700d201ac5d88b9905d62d9a324ccf513ae19240fa806b00d22e62324c55716d6103c3244b6b873a2cfe1c3801900bd275e0358bc2927b00f402f464980d62efa004c1fb03a1001e26380070011070e5a1840f167d00260e184d506e9001e1488007001203fc1b881c48c6b192431a84f89243155c2aa855912420afc161897e91b7155c2aa855911b6275c162893c9243155c2aa855912420b044644b4f972a093c59c4b4d83e60b6a5a3c5b50b812cd60fa84e48bf318e42fc4b2d829207a2594c55903c60732592c1f509d12bce18f8c6093d733e4040812a92870b0417049318c9e179632485e491c318fc2f941f7829e07dc0e848bd8c2e167a43cc35307dd21ae292854a90c7193c307c6490c1d178e66385e28c7f190431f460b8c92182a27ec0cf0475075e10e823a809734ec10b804b03ae088669f85550ab20b5a0ebc21304422d440eb855510ba0b0410b87fc8443075c28885050aaa33fc110819f04d213f4431821110ba0b143ef48638aaa218c15f82c513d5218e2aa89310582238227ec50d09fa08840d284a119fe1444282819f04d22dc45da886b10c61264494486383ae080c10f8863052921ae10b82130ff9218e17085b199a2178a110ccff03ae1444282855504c60884108885d0b621f7a110c5110a0a098c0eb8555044223844f585b1858a2e72110c5110a0a098c0eb8555173a0b0415f893083af156410987e8809715542ac8d3b009634fc0eb404b9a76012c63484fd0a2214342ac822116a22d3c0d28b47094226240af886b190e09b44a182c3119d088663485110a0a156467f85b104c6233c10b8221128516c667f8c690a2214142ac819f04d2233c2d88217128516c616185b084430b0c5ce404b8aaa15640258d3f19e1077e2aa81d7842e0b5a048c52d087e15ca025c22103be02442f1864d0bde012c5ca81d7034a2dc41708b6e83af077c5ce404b8442077c5a88cff167a074c13e8b890122178c32685d303aa075c58e810d165a01d402585b7843a08e2110c1df044216c6126820b03a609f45c48b9d0b6207540ed8b95163a06ac580810b00ce2d8a13ec55904f916c65ce8b7103520694580806917290be60a481ce841715542ac820a844309340ef85550ab22d44105cd3f05b5077e0e9855f0aaa156c2ac82bd03be082c12682c5057e1ba44f582211696073c0e6801b029e07bc5a482f3049e0a140618b308443155415e81d30a22156459a8c87117a088413ec1cf003633e2110c4fd0a1a15542db8b6a8417077c15e80910bc619342e981d30abe1444282855b0ab216c411082c105f209f467f826311c20bcc10581cd170d08860ef82bd044233fc13e42f989fa143417c827304da21e411c815b09422ca217cc4fd0a1a238417c823902b62bca2d8c1df057a144428285b0812314442828091057a077c14c821f0b63087413e8cff04420b042d888630336) (ReplayFast.packedGroup 6 0x2be610a84ee8533087414c42f384220bca57bc2af15e310ac2b44aef81560f32576c3ab082d159e2b3839095d710a421149d787060e1c1828c6e88eb10c4095446f88ea158c237498f8a32052c0108487030925fe1dd8425088a10724bdc0f7018525de08c856892df123c28c494f8a4215a2187c54109890c36187830d0a3124f615c8242924310bc1c842f186120cea176c2f105da15a247bc3b30795236e22785891191233e63e846c9193138426248bd8a0e12b239fc22304851a561cf80b68c9b14fc2c4844d0975191e16b82d9055e191a324c4330ad10a4614880fa8c8f08ac00145c3857607aa0b1c1410382170c0b146458766178217dc2fb0689190603f80ca8c73080463c4637843a0a4a319c2390baa17c4170400b81723214005463186060cea317c01f0679024e1e280928c5702e45a380fc8c4318841694625860602da311c57b05ad188610084c48c3b0ca462d8c928c37173c171430986120c1c28c46198b0a31aa30bc46b0ad1184e2ed85d28c1b1634636460386520e422e1c5c30ba117f606282678a8e098212fc25f0a16099a2fbc559191903fe28d80fe8beb190431b45ed8c8218822efc6410bbd166631c85988bd718e431145c38c72170a2e7c5f70be9172e2fb85ea8b7f187430d45bd8c3a184a2dcc6310c5513e632684f88b5317b4312459f8bda18622cec5ed0bf9166e317860c8b07191c2c144f98c6613e2005c59d001516662cd800a8b07166400545818a6e32922bfc435199115f62aa8cec8aa7146c2a9456d8a3631ca250c51d0941091e2908246849314841244197807e065a2a8c5550b0515362aa857e8547156415144c58aaa15f225dc5550b010f3628f83cc883f155c20f44218aae1082211c557084510762ab841c86b701041ad40c9807a0322065c03d0195012601d8048818f00f406340c5807a0312252c51d0949128e28e84a287a7147c1e943cf8a3e0f3a1e5c51f07950f4628f83d0848b1484122424b8a42092a121c521048512b628d8550854b156415242a18ab20a821acc04106b101861b6806087bf14dc66b43718a42320a1aec03f1895001e0038b0a868f001c58342ef800e2bea13ec0071601077e0038b0e83b716242b441c5807a038c684418980fe030e01e80c28287164c278413987c6048e2c9846c8243048c2b3812081ff14e42a640b780820d72039c43f106501860ef8004809719142de400580e60014085804b00c2018c58d406180c2012c5c9407380c203fa025c061000a012c5cb80730216018c58f4073800a01840258b9700da2d92025c0f9009633fc2af8139034606a4039810b03da042413e80b700e2018c59040b78abe07b4288850504d2155c5ba8b2b16322db45c28b4f004a076c09f81890fb2172c1b786170b520132039c07316c601b45ca40738ab6157c17b8cff0a22141413480f90096236c1b881430aae15640838073010202dc5ae8b5b164e093c09f80250312002c45e85ca816f155c2ac8107010233fc0368b7516562db45a7813f1a0e02da0a1ccff166601b459c4139800e2bec692810b000e34bc57d40ff82722e640368b66816f01d406780b680c3001c030819f03422bfa030c00519fe001c288850504d2050c030810b01f2012c67f80ff068e085c0e240ff85de06ac07f41c581f2012c2ae8393038a0f7c46d4347868e2cea0dfc00715fd03fe46d80070aba2bdc5838aed049e0dbc1c980fe8287001c0308005037e06ac0d3821304fa157c2ad82f5000a33fc288850504d22e84286851102b2236c01d8cff01f2012c2ae837106de2e1c59d834701fe0e4c1c8810d00522de40a18d010b96185c2cf84ad019a012418d802100e6002c25d8b27004a2d6a25dc06f174912b62dc80b700ea2c9c0378b2e87bf0dbc07f4347849e2de207fc0ff11a9001669d80050342001c0cf8afe868702ec04442e786a60faa0e1c1fb09c903fe2aa80ff05822402002c0051a7504e6038806f16bd03fe2ab8559119e23241b788c2800b33d42ac800503de074459480070aba1444282850f0726070c1d183a101fe2d645a98b5116aa2bbc5a48b57162604e41c6826916620fbc12783df11ed03fe00281c307420e8c2ae8b29072615640f781d10372001c2ab85050a1e03fc5808baf17620d0c5d98bad02720e342078b3d07de0f7c52341c38ab207bc0e8801700bd03fe00281ef0ab2074459482e701fe04e40e181c5977e019458f41c385ce14142888269165215640f781cd0386103c10888da83872f0c0328b228273006c00b85110a0a143c0d5826107ca032a07fc007161201945754005800a33d2030c1c316010016002806116a9001600280ff027201041d081f500bd04e6288850504d20b9c0e28139038706ac5ce41398a1e141417383ef068e156414884ad0272070c2628b7d176e2f0412783df118d04e62ab855911b623244b784bb05de04e439f80b516751316287850507de15640e1840f17062ef412783db118d12b6287850507de15742ad8473097612b42b644bb8aae156446486491706093c5a144ad881e1a520e2c5110a0a09a400385570ab22bdc5768b0118ca2d0207fc1f50a221414134800715f22e245c68b73166e00ec12780ff0742017a07fcb370aae141428782e717160fbc5c883df081e2442002ccf5007a07d402f84ad000e141428783a30742))) (q (ReplayFast.packedGroup 6 0x10ac5d9434780b200f401d80190aae016c1c38347007e00146858d249abf08946af4d778b1e2f0a137c0a104dd33b62c38cec965735cc02b41cf87060e0400f83111656073a6bac1ab09d935ce00880131ae3072c02e83809adf04142104d6d820a35ae20f8517000535a61d181fb00bd359e28582a09acb04146784d63845609826b0c5371951357e15582a09abb145c1324d5b874615ec22c4d59885a0f3267bc3e119ed33c61da841e992f1234010430f8b2a13ba0a7c14f192d0b4e16b830f05a5106e1cd841b08b12a2621882bb1661032e25a84b104ba150c06546cf87ea0fe41fd8a888d871b3c36183f70d811b3e1fe83f30d9d1996678854a85d31994020803d07e20ff4331866705d20f9a6abc43307a1355628084fb07dd2f9e01e804107ce016c5aa8be708b1354e5aa833a9aa310a41c94d4f975e1b5a6a6c4351675352e6498d498a260f422ddc041007e150c25b44738b2611ca2cfc4430b3e16ea6a0c1bd189934b6020803d0a26141c1f742ef9a5a0bba325c64b10d50d1e01d834705dd34ee6918cb4868f016c01d8019008601841a34cf189f218ea62cc485094130fe289850707d530ee2908c5884f7150c13d4c2f8b2a33c225cc5d5047912d625c850709692c3e2c38b0e985b14942b74c018b2a32625fac055072d2fbe1608ce286e70bfc1b94be78a7e09ea5f0c5d504710346066813b01a12f7e30c8d4897bb0abc6a040d1807a00ec0684bd9856a32e25e9c28b0c192ec6020803b06d12e6629d82711a7518ce10d86328da71aac1f886a8800f001c174c0671732016c020803d08b6353422c427b808200f413ac3b307d5019e02d853917cd001e13a86d3000e0ba4145827b007a04ec0338bee85d30a1c36940078da60a1c13a83db04f6036436982e90cca0fc43308279008210d401f8c2f0076001c28d80590cb6093c62082d905a616145d842e985161b4a13dc041007a00ec5e983db17c109d601e804107ce1b4c02c86cf17f62f745fa82750d3e0ba4331827b05b22f7c34342e980760334097813b17b109d601e803b17a60a2413a86630d0e035c5ef82e917b12fd63698287007a01041f38bfb0db21b3c36980590d3e2fd4616866304f60b6434382c3180130b601e80cd025e04ec5f74bf5807a01041f386d3051603643314bdd807a01041f386d900b200fc01d8bdd17ea0364331828904f61a7c16c8687058630b25fdc53517311b4e6a5803d00820f9c01f8c3b17f6309c1ed854f0a6e1b4c2558c3e9a97016c020803d1a96161422d84590a7235361dd83ea9a97016c2568bc317cf14d422d40db81ae2f3a068c0d101b62f3401e803b019e2f3a06dc03d01a200ec5ea40d181a2035406d8be481a32f9c0688bea97bf00f401d8bd3049e2f7a6a4c059007e00f412f853b04ca2efc11582d69a8f0b0c6668d4585c2350e2e78656970f0aec5c34d41885604140924d3f82b6080c0d84c598572316269dc03f007a088c1324d39890a12da699c5130a2e0562698c22b1a5f0ab4151418b827e062a302c029009117e61c58373062e17e43024d2999020d6a693c3a106b523262c388c89a270e3c1bfc30506fd34462a0854c9a130abc62c4d07877a340e189851881c7038c062462b80f6033c3154d01806a128a67fc39d06260e0267ac44d0b1211b2678c559055215a2676c4db0a7a1312668c3b30a8e1462664c54707d109be1378b8c998f12146494b598942324c01c8b58998b151c1f24cad845202741244ca18042313c04d83cc993710f42084c8d857601540f44331863e0cc40104c8785860b8a642cc9b047115f629e857c99070dbc6244c79886e0e4a639c53f08a90b9e2a182e698df18f42ea85b698d70dbc20845338a6632b2634c58d1785319665086508b47094c2d18642989710f42094bcb8a52087c11d861304a52f1e294821f057e33125e1c53909592f062fa8650977f16442564bbd82aa055c28c4bbb8aca15842ad82310a32055c0014bb78a5615c25dac02d0091192e325863a975f00f45d74bb387762caa577c43107662bba5d8c2af0ad1218e4318412975f01041f34bad806a02ba5d2c58f0ad12e662c28ca48127009c0494b4783f2017a4bbc11b12ed03ee07d8b4701712e5e2c484c4972b14e45c9c58f19492e4624585450a312e3e04280ca96c70e645b14b8d84460ae41224b8b853a07e41694b89993617ca5c3c43700aa04aa5c2c64f08fe18d25c1c43108e12e06143856c96fb02841224b7b82e2090a5bac42d0ad12dce21683ca96e30eec20f4b6f8652324a5b6c32d16d70f2c5b4c51319252d9e1da85e096cb07e416c4b5d8a362d725b1c30b06b52d7e02a81ec96bb16342b44b5b80660e3c5acc30506752d5e652850709412d5621383b507992d4e0bf824896a310a402a810502512d3e2a3826296970cb45a4c3b3079d2d1619683d29687164c23b4b4184360b0c12943078a2612846498039060e0cea59ec42d16770ecc1e64b398666128a59bc5e71936075a599c547017e098a598c5930ad10bd609b82f4965f10ac595c105083d2ca61968c92964f12240104b238aca13a2590c43d08292c7e023836a963b16546814b1b8b2a15a258cc0a907a12c4e244848700412c3e28e85689617082402f4b09855a15a2583c4e300bd2c1647082e2960302ac1244aff81460f3257dc1790485) (q (ReplayFast.packedGroup 6 0x10cc1da837b06f2107c2ec82bb00aa040c6d48433066a2c622ecc3791b020ed42f084331af611ce19983ca88d31b5421f86e885a70cd41cb429980ba0e1a10cc0f9053101a65a882191ba6015415d8c8903720db41698c5f08e601a42ec85e71bae11a44b48ddb0996363c5498a830582149421e8637126215ca234ca9b08d229f22f3cdd715f237bc54c45d99bae35f2034cb510576015410c847305a6374c64480690bce17646eb81b906da37b431f83ab07fa132c4c085e91be517666eb836d05760154239806905a6317c2ec84cb19122be45688de915c917a610e8da28bb3375c57c85d88bcf0aec02a847300d2179c1fe84cb1bae22c22f3c2bb00aa11cc03484cb1bae2be445b4473886e275c239805d026a0744008801b020e02bc094406980d2317c1698c89037217a46428ad90a4a0ff420089831b561eac1f9821d0c6e2aa41f385e7016202fc2ef8253124932161fe89dc957b0ff455e45e998be0b4c6db82bb00aa317c64281b906da370457c899315ae0b046e285e90c6d370657c8ae89b6f2be44f44c85837225f44ea8ac9043a0b0414985e71bce3212034c055057610dc57c8dc11176275c6f0805d00d1317e02a82bb086e08542ca830f03da0e1c62f801d05ee04cc5d684f7820e04a220bc055057610dc5c38127011603e411d84f7082d2e9600c8dd8915704b417146c58a362e92308c3bd004116fe10182e484332d440e482bb086e32240dc8d6f1b6e16fc30888ab1be20864265832b02462a0a195c6c508060fdc5008787065629c210ccdcb19120db410c83fd099637ce21b8123159a0fcc552854301970f941f38513077e032a6f8cded09962a4a6f6c43709960ff40918ad291570aec21b855916ba22ac6f68def89962a426f6c62d1b96156426582bb086e2d74644836d1bd2377c5684de993c610f46e285bd0caa342c49583ff07e21ed45768ab29157132c57246119b9607246b786111156376e2658a7a9157376c31fc4cb07fa2aea316cdcb1b41184615d84370ab22d742ecc4cb158516fe5a88dcb086e0aec02a8db7039235bc2ac8b5d115632241b68de90c5a2a6c54c8da108d32a3c21b8d8f08d2048c5434469887a18445908c9b01f213dc0948127011604b411d85d90baa16fc2f8846900e20b92308c6110b7a18fc32a886b1a1612f44858dcd152918b66e584371912048c6f683fd0dba194c1f9840115521eac195cbf507ce0c14195862c95b30ff456c4ded87560aec21b855916ba0db456b8ae9087a326c6d085bd13d237ae32a8d0b125e0ffc1f887bb15da2ae26f4cdcb086e0aec2ac8b5d14fa2b1c1fe8ddb1579379e0ad8de5842607b26f1c52f058615c26f0c127026a100438c4dcd832612d26dbc5591b6e36c46e648ab839235bc4554ddd811603e40944d6f886e0aec2ac851d0ad2015458d859317ea0c8c6b78dd980b60e1a6e0cdc1113535be21b8323066e00840808129024e025409d48ab8ab2015415d84371afa22ac6ec84cb1ade22e45ae88b70a4a37741fe88b11bbf164c2744ddd86da135c1ce89d71162371421e85bd0caa15ba6ecc5591bb2156415d843716ba37046edc5931b91376602a82bb086e0e745ae89d71b8135be6b78dcb0ab20aec21b85871b622c2c2774dcb873a0e1c1828bf49157372c455466588fe149c3324cbb997618da6d1c47f0a56368a66fc42f0245329e160886b194e18da57cc58d1ba613a22a8c1d719be21aa169cdd30b0e15440fc8af905a5374e1ce81fb1ba5375e0ab81d100ba0e1c6eac313060a324a0abc157029212826e9c1d1003e0e1a697c3bf00412bb605f83e68ca70ff4511462d817a0082314c5130a0e0f922dcccbd0ae1086629584d9099208642dc82bd0ca508661d5847f0a561324314862d0bea16f410c8d2f15d937461948cc6993f11fc64f4dcf8c7a152a6e6c38700322d1a697c0f91a5d372e26588a89b93084c2774dc787ee27ea6e2c3ab1935370e1df85189b8322cc1fe88ba9b6323242c38db09b7736ec56b4dbf996a2e241724dbd8caa342a6ddc43d158d36e626589d89b6f161c25d8db189f615a26c2c4cb11610c3e1ce830e98bf2d1c00b805903a12d461bc837b1b0a2d424b4c4cb12d12d465a88055057610a42ab8129024e107c041850118be2c6c2c98db11b6b027c09d4db1857636a66d88da89b0b0dec1bc8b5100aa0aec0818db103a236a40f78d849b670a6465d85b68aa3161c2a84db1802e052458581ec96a3015415d84290aae071c0828b511766049c20f808301c61404284851718be2c6c69785870b262d1c09d803f05b203ac1324da39b46132623f84d9099136be160898a9b5b05242514dab93060b0456c4da983a2369e02c802096370acc58d46538ca615c26d2c3370302128a6d1c5f50c51368610a830e9b3f0cdc1cb4d9d82b608f26cdc2c1162936660ba84a49b2f0ff45164d9587fa28da6c9c3fd07e2353a6c8c1750941363e4de8d8d899626fa6c5c4cb1425362602380ee9b0f0ff41f88a148f030fdc3c04d8582e607b26c1ca8309962a1a6c0c1c700bd35fe49885709afb2264265889a9af71ac426586ac9af30ff44424d6f8cf6132c33e45f985fa17e2668c51f19a12e0e09a8b8281f701ec07d4b51855e2d426b2c42b1add34962138d6496fb0ae45be4be7967a2f9a5fac43717e9342e1618ccc9767) (ReplayFast.packedGroup 6 0x2a9255ec4330245290601b833c91f7022c65a48919a4a01a2414c48902d21282412c33310330ed421383ca8f8f150c28c46278996278a2d0c39d09d914c626688fa86271334525430f807200d41e8406991222af40348531061e392c54c430f912214c46ea8387061e2af40348891062614c43138a951baa0e1c1ce805d14fa32244df8e310b26161c5438a9b087a168448582d90586192c62084a71889168620183f70f162bb453a4531957a01a45478e3709a620b2189c891157a01a45218385060a0c4c2688c93151d01a644880691c96168429880690b1a146c21b8b088a6301a44488e46850f0a1c10b81ae80d3224403485311baa0e1c187c217061d18b66d681ca8a6301a429888910c5a168655e8e048a6301a44488383073a368440c406980d2161c4488e3100d22af444885311bd63812298c5871bfd13262d0854a80d3224403484c90b2638c2264c89100d214c431384c88c67133c4174627991212140aa8c93073a0c8c1c344c98c662af44488c8906da35bc6ea8e31070e159402e84cf104e20ac412843d1c82193c30786271892326c2648823074e06e46b34633957a35bc71345319baa0e12034c4cb00d1105e26b820309dd01a60348593157a13342988a4080d3132c034432b858618ca0a3c05d06ee008416c8233054101a64488abd0f8e37ec6448a7b15262a444de8a83087a105c54684cf10520cac00f8387073a2af44488c89055a01a4195805503d6051c25a4417957a224453d836d1c82133c32786571052175430785cf1c7a105c6d8c2031bb11f1e55e8db11bda35bc26787c69b632d4455ec891157a161c7188de9086e224455e8de9174a38342ac82af1b6137a66f48891157a161c70d881c9bd337a44488abd0b0e38c26f4c891157a37a471d8ba51c1b2c1c2c38e0d098938ee2c388c91c1b13ec6844deb91222e942ac82ad086e38f46d88b0a9bd3224455e85870706376c1098818957b22447248abc9b8b39345604abd91222af42c98e311bd22af46e285930a6220726e2ce3b15792b66218846c957b37a44488e371ca214746ea83851a1232247288dd5070a0db456c8abd1c862b5c7068dc5087a16f46f54dad891236b2721ce430ca52af655e8ac695b32b645744e519c660ff46fe4dff9bfe0e0a71bc8911c6e393e1c1839d0dd139362688a529bd337a44488e489c97375470083869c93163428d8e471a1315646844e479c020e0a6f4c8911bd2164c7188de91c8e164c29888189c8f37a471dc593112238ec6e4839d00aa275a722c213028538ee2c98e1b8706084c6ed4de9912238ec6f48c891baa0e1c1ce81551c360db472288451c8e133c4264e479b8a10f42de86551c82133c42c4e4599120ff426784010dfa32cc4034e1b9baa0e1470d8c8907fa289c721c32906c1390626c852b0add37a671d8891174a35bc1c2801f1bd135be15688911ade01a402a816d03d538ee71d8e2d07fa132c7034845899e211271fc4cd111938f60348c8c9c7738dc6f783fd14b138e62668a509c6f01a471ac213191938ce42d84d315c138c66ea8dff070d38be1fe89229c5b132c7054531885e11b223fc47f043614c427c4e2b899e2a6a714c9bf0fe3133c3f84b27894a128419b8b269c4f133c41845bf8b7e13ba712c20309e1388e7118e0509a62a3a711c8291c43132c4164b25964a13c259acb3509e1387e28a85f69c3b2ba470dc4cf10bd3866115854504c9385e23c815b0941385629c8cd69c2714546494d6b8a3a0ca41cb8c93094a144c2838031131d22464488d6b1c2138262ac8e089c230de421481051a06107c28b82af054607e40e58e0f802e2d1a704c2af020a3822706c5950b1a27a2705c4cf10a5381e26788489bb304b41724d738a4e3762448c8911a0535c60af8d6d843608e2654c50b1951340e21582af1ad92cae1888d028f8b158c274437d899a133c40f41cf8b1a13a20aacc59096a0664276414f87e60ff455240eb899e13343e240e39ae235cc595814f039e0abc0828bb3024e01741be8c81083e04a464e81550a1202bc07180eb0266381a704c41f0a0215a2703c26505b1381626584cf105122466b58d711122298640c881d94c2134c268881c94c3214426a8a609c07216c26a8a689c0316346ffc39d09d1206626684cb099e20626fecacf1b53134c4254d71803600746b848919ae637541c0815719011f363e684d5112135ae6d48d6a934f13344d34dfb899a132c5204df98426079a6fbc20303cd359e6628d669beb13344d64d6787ca0b646b34da38426368a6f9ca59159e134452e4a59899a132c52c4df19b962b826f7c4cd0996298a6f4c01d062637a45ac4ded899a22226f4c3311926129418981810041379e6ea83809bc313642b84ddb873a13ba6ecc4bd0a95335666a83c69baf13445214dd3842613c26e5c4d114d137062a184b09b6f2aa46dac4cb154936ae1b0802f06d135ae15685590856041420f8d6b0a020f0418881c916362c241c085931902013c0948db5024d36a6156842900d235b230dc61b0cad368e0ba81e69b030eac3324d7d89962b4262fc3f315512d462658898961315645844b19989e0f2a2ecc5d90daa2e9421981c915f3313c1e583cd060a25a604d802088e710cc23946e9842613b236ac433066a014c1cb463f89e615ca2f4c43f1541179e18283ca8bb3)))) (q (q (ReplayFast.packedGroup 6 0xcc0944b85970a2fec0344e5d87e2293a5c2c069055e15645c2842b16b9396e1988c92970b01a41ef8559055e01a45ae84371cb6395c1c28cdb1c5a367c6fe8dff099a133c21e83ab043614bc3f7881b170a342a72dce571cb601a2234c469000d396e1c282af0ab22d7421b8cdb1c5a367c6fe8e011bfe0eac21e821b0a5e342c32785d50c6a385c6b64b6580062d941514e598a562842654cca91ca1395e40b80691cab0abc2ac82c9886e2d720fdc2c903f510861cd83808397000c15181f90395038e082842b01c610826e0c4851b8108c67288c95046208cc1984e1389c213a2034c0691c260df2727c35306d1063e0c784b69c9309dc6724e1380d2384c1fe88169b830d4c6e04e318a8a0d4c25b4e13870a37f26ffcdff09aa13343ef4dff91fa133c3ea4dfd9bfa1354266882c9bfb290c26788128f9b03ac3e6462d80ae04a20e5c62d0396004400f833a9b3f37f426684cf1029312e1d58c4a902f205c6ff4d7982f612926b2c489090e38c2034c0690ab20abc696c437161d340619184a28aef15dc3b6484587fa10043b247c399120f92034c4370a3a30bc0344579886e01446cf457787fe289219bca8b08061e3a152c845158d0a6e08081050912121c6408e491c6101a62bb82af00d20c8c19b8579054a1f0c25085f70a2e142c19b832305351f0e28a848915f10a9615782a3054a08c4721429b8a3a156428c829b1a4a016432345798aee01a419b83290646041408085790f8605a43588e308f872c9c69684a08c6718cc54c457988b2016c7098c80883722046bc887c80d30abc64a8437070a01a420d839080d3040421b851d0ab201a41ca80511926129428985150a0e34b44c74577903a10dc15787c3020a359472785790546145c28a8233084615dc02883371a0204a2727c4370f863594157810508b6384419b837915d60f0402d83230042145c7274e1186f20e426b2ce111ac9389e1cd845a8d631ac4267866a8f871f0c1c283291b8f389c6c38dc7140d394e0ab8e429c8f34941504e2793fe389c5124e439c8638c2713c3f31419384e0b48b268f8710dc1578559161e10dc1c2845700d20e421c2c559055e10d45ae8e1306720cb41928435055e0e1411280ab049205bc71886ab0d662cec1fb86a88cf319e47184385870a384c19683331c8e1f0c71388929ca32be4727c15700051f0e26a87c29c970fdc43f48af82f20922453c70b07f221fa44ec89d115e10ec453489d887e10f444e4e4988b234b2723c88f099a22ca721c059039538f671e871307f6227a71ec40307ee1c4271dc2af15f204a400880569c6f34941514e358e0a0fe441e4e3388060fdc3b14e31855e3494010810115f1369e3b283fb14190e162ac82af086a2c3c1c24c0f981e310c2338c10981f118c2308c0e9a4b08c4119802083f70a8c28581fa993b07bc0e541fb8b160b2464e82a503f615322bbc105055e20741bd85770af22eec6d38c9c870b10d41c283b51a4a0414211839b07960ccc18283809c5b38b426684cf104138b642e84d514d50e161c28435055e15647098333065a38b45ae837c9c5b380c2668e2787ee100c4f88cbf0ebd380e2018deb197e1daa1bec37d1c05386e21a8e1a9c3f15140c984850965384e21a8b6a9bfb210c26a8a529a8b35142b84d9d891212146944c959926387c2524891811636721c2c891192a0e1440bc4cf099a205a6eac4b709660e841ac4385846e1b7442583850666384c21a82af0a3a1564199839500a2324c25285130a0e17dc080898e91232244681c39b08b1224611b8146903b147468446d5865a331a071c42b1a063844071438589aa297214cc3050709051e0348123028e0a644488e4e853322440a383850532375440e45e7949e134455841478daa051c14c80691122179c7198e27086637f420183cd0bc2028c3b54e278bce38cc1d98dfd07ee2ac4269883a9c37028c1e94147912238c42c3889100d20ccc5fa83331ad6051a706c4d1159d381626a880c9c0326cc26a87fc9bff297426a884a9bdb0ccc6494deb87ee284a6f4c4d30ff935ae2448c92904b10b42364299904a01a414c85e71c8d17a621e85e88bcf10cc70083870622179a412c069084e0a641da85e7104a38041c0482580d2109c14c83b50b1a147c2f08b09104a132c6d04abd85860242091c42d024517660d084b48533224414c85d9070a37546f742999122176403482990a3e161c2198b091c6238b214cc2990dab01a444886d508662e9455e429980d217644488299099601a41dc851700d222442ec8433174a15647058d6b1bb3133c40742999c5a051c11882989b5b1514246851885330abc219833305320f441cb810d0005359e220843d15550b4e21982d2991701240db42d380a20b4a57cc00319160a8a0a3c2af15f210cc5d283331baa0a646b38397070e08ac02881469acf0abc21983331baa0a641cb8387000601440808c8095f3147c2198c2e8bb322442ec8069070a10d400f8ba500262be22ecc4cb0bb12af657c81c91c6917660348abd0bb1352e2c38d08988b028c6a545d980d231142ec8e34988b22440348d67188a0c9c6d0c4cf101135be65f8a0e988b10cc6448c451c0d359e157843306660e5c1e585130a2e2ce42fb810d07a53126219833316d50a666ea82990c5931161fb83cb06c20ecc5074c418882) (q (ReplayFast.packedGroup 6 0x1b2c1f886d8889f113c3ad4e618d961bac1fe86e09c9310d46504b3188622cc2504ca3b1c922822672c54719c9397602a8c789caf02fc12f4e558142092a729c51704c1231e16082c3118d23161fe88c49ca3268c4cc83fd133939261fe8a269c8704d42374e4185820a4a3a4c2bf0e91235e49c82c511ad234616182c111a138ee2ef86509c4f10dc1ca4e21820e0482707c42b083931be2db82c1197513ce637886a882313cc2084d9f807a0b5c12f4af98782107a084c2af0212090a3adc75b1381113e6cf83f31b3e10043a7400380d210c400184478b2e328a001c06908620abc001822b088e164c23b846d089e042c57c801718f938261cf83689bb337641f984010f2d111e11584469b3f26e41fd874c967f367c50249d7940e1db41fa8a148eb727341fa875a800701a421882af0b26342423b846d0a06111c0018b650216113e1c989d706ee31fa001c0690b263424281844709f60abc167844f167e000c0858c769c0f200c20086f29c0b2814200876a9bff37fc1f984010df137fe41183fb0ded376653a83fb0f15361e5b38d8680070a8c57c8e0f0005367e6cf876a9b53150c2594d9f87ea284a41ec82f107a0fd43824d9581860faa6c3c431064e17841e983b7072e0e4408a8c7f08dd3596082842283b710c415781da9abf06d45da81ae83b715640ed494f80d2164c15784310ab2253a696cba5048533ee16182e0996f19446f14b47888a2eca223c0690b260abc0828447002e2be2223c431055e041470482a30006111c5a3461b8586186c6f14b938a6e2e4a167c2cf09c61532362c069055e10c42ac86c4995310d41e647038f4e19e61fd8aa480d31c0c034889d0e0619e40348ca915c20ff41fb8403151e2ac465f87b2995f0fdc67d4ca9995e32a43818069196e32fc26784030dfd32de654870300d2133c65b4caf99521c0c03484cf195d33ee201879299d7053c66cc3f714e132a603487030cf2382a446c4d1111920862688820992f150c28c8afb8916325a431c3270721063e246818e8e071c0c431483b87f61eba381cafb07ee100c1fe84cb09a620ec3818cbf1059327e38c8cbf1135172613985950b9132561fb83fd10453186157810516c92efe09780b517d52e960b38177004117de2a2819309160d3425b41098bee04241224afb8cf201a457d8b7c8beb086c29785f497330a1458e4b8986a60d825c2c5471c911f1e1de848b0f8d278626789e096fb214c2678ae09643161c26d84e895e7134c5794afb89a619e4579c4cb10b528ce2698e208f2310041f98790915f06a4124489d9c0e2b3a431c4cb1b51207629683af0882218c2b946e7923a0b0c55f46dd8882342a363c21b011e08ea35bc0f9024919e60348e5514c119b621a88f68cab0a2c2a74073887a01ca2ffcd0b197a35b2234c21b06dd0e16713842286df332c14dcb89047509fe1938e1a84630a0c30c40eb89e2069c1b240e387d20fac1cf845880d3156415780e3085601a40718105055e0894728406996ba01a2071c2af0ab203ac696823101c61f32118c559055e03ac58782251ca2044445741fb825e1bea0e5c087018d03ae0e580eb0a9201a4118881701d6152403481cb03f608c621b8329053507ee075854900d2072c1c281fb04620ff436341fb870a0abc075854900d208940c181cb0462394400b801901f2390c6af82bd1b3e07ec1fe86ca83f710f41fe8ce30d6e193c1b7860f164105be1408b7c81d7072c07180eb02de22cc36e823082df03ac0e580e303f60ca440e857902de1b9c03441fb81d60df40e5838501c6163407f84690462226c1f888a282df16440b740eb8396038c075827f0af207ec03486df0ca907ee40e83290b22324c244848703f619e213fc81701d717fc075881d0b2209fa075c5ff01d609fe034822519f503ae2ff80e301d60abc2ac822504fe090c12285f702222d722ffc1cb01c617fc21b83290af205bc034829b87222e94118416f855e325464984a50202121c14d8d6502de227400345ff86fa038c07582af044a19b2118c2af044a060c6b28231192617fc250481b87360e0a336c28315f517fe0808af284e30ef428c41cb8bfe09c40e580690cda1b7432a466d8bfe09c40e580690caa133c33645ff8bfe09c40e58069070a1a9c32a45ff84e2072c03485ff07fa1b9e37386548bff09c42ff4655855e089472881010306359464984a1064631822ffc3fd1bb1072e0e588168b5b16b42ff41cb870a37f41388d951b3e0abc1c2827100d208940c181cb020203e42ac8e2d087a312c2de86551c8228cc40d8d8694670ff4519481b890a14742a185bb0a320ef440d4271855e1564164880083f7394c1578225000604040b78371164e09c400b81fa82df05bc5cc8c6090032e1440084cf13e92e665cc81fa970b1334702481b8676318425141fb8042390c02c82d91abd060e05381830491038e1c282af046e01a45c28591103a206c082842b03f6038c5df8af91c76004400d8c9f015d2efe2158105055e145c285823308462efc1cd82890702004c057862c9037206c1c2823700d22e142c8881d1cae32a407f84d51bfa0fc441d4ca9899a206e1c2823700d22e1472b8ceb0b22207440d8a4301fe397264fc2890ad9206e2c8881d055e32a407c83df19b238b46cf8dfd1bfe133c62583ab0a5e086c64f881a9cbf) (ReplayFast.packedGroup 6 0x11746ea850906560f3222ec565086a0cac59e41ef83de37542a28eb51c9107be2dd8e4882f7043c62c81a7034a06fc0b48cc700260ce419284350a3a15a45d680411c91043e75c81ef02f6043c2448169031a08b40ac410f9d72085c106817b12d2347400984350e3e164c19c83250a3a2bfc04d83c9190234a46f38b3f022e043c2388423004200f422e854707d52cfe59889eb05d70bac0024aff9d72085c106817b12d21c7c0098d590a12144c28b84a10332069436d4969894a324c0cc81a51d591c7e0bd8eb903de0834009832506722bfc673896901361ac44c8871f00412bfe19c832500b6264438f805b05c925a619c832503de085c21a8b5904ee32b44c882e50e3f12240b4818d02b10b9621a8339064a32820bdc013086a2dac57f81a7034a06fc28e8969166205ec00984350b2605a40ad8217064a0b9404d811708e210e438f86b500411c7e01086710d3617fc34042e580260c9457f896902f6164c0b4815b041a085c1018d5907721c7c0968c81167e0b942f885d5004219c46b68680967f1a6c02f496995fe05a40bd815b042e004c21a8eb5167e324c289848712d20f42673c4e516452d6602b8b4f827604aa59fc013064a2bfc0ad82171d6a05a40bd8e4895ff083410b8013094a128419c85130912065c04080f7851a01240d94081886a2bfa009c0f70286004c6bc8cc701ee015c2528c93090e2cfc6738c6f09e2158c2b280811b8e02fc61f4b3f99ce31bc0ad8143141223ac2978cee81ef004c64985070a2a129475c8217041a06640d286db01ed0cae08b847681ef004c649850d0a3a331c252815b0406085c1958b31086203dc1068b4f167e275c2678e06969f164c591846d0896139207bc013094a06940cc820d042e324c28385151d721b6c0098d79094a06940d3820d042e080c649848702b635ac663832b0b2603dc04a8c8109ca13a207bc13501ed281e21c847080272d3c5038012969f003400c833a940f164c21888ce8e3f10c423b46318b2610c4183c13508ed07fe160871e81cf151c05f83ea8027039c31881ff09e215940098ce7060e34745a7817b0102371c13b833b0032281c27686390746395c0c884e4969f13c42b2855b0a3a339c25085150a0e0bc40178037036e04ac13b813a83ff039c31880131d7234740ff463198b212140c98ebb02f618c20ffc20d042e0c1c0ff817b06760c0c6e38a070a8e0fac75280bf0aca020609d808083ff083410b8c8f060e1474250850d0a2a141c178803703fe09dc6e380bf05ae2d3a0ffc1ff09ce33fc7528e0f1d5107fe09d8e8309d1039e64783071d7214740738ce705aa07fc0ad817b093a05a419d8b59046a0c0c00285190a4633be20d8e51141223ac2ff8613087202c41f341ff8a3a3164250850d0a2a141c24482f1005e06c40cb81ff09d9039e10182171cfe3ae468e8217041a080c64783070a3a3164250850d0a2a141c243848905e2065c017803703660a342838dc71ca228244758e6d1a8e10e47078c7501ce3882009c56309e2004c2b18307041a33bc0bd849d03320cec1818ebb1d4a349a75dc545096d349e5038dc699df08340098563060e316425084871d4a1f146938cc51b8d004e2b184f119de080c009833b090e128473fc15b0657106c7288a09065623aa009cd1d041a3ae4677842b0ac60044009817b005e31640cb8ea503660a343e28d271cfe039c1f34cef8ac633ba75cc51d1d6f3a440344eb58ce21a6c35a86810d563ace16185ff0436118c2eb46d38da61a9a758c48902da1282757c1f71d5612ca0abc15703a13ab628a85070db53aae26f81d0975b139c0aa40818256049c0408bac9d5304ec7104ea7806e02ba752c4e907461392719ce3313d93a8e24484a09d4300840808e3684e3151c1384e9f812a0d0a74ec1eb03da08240e845b9858216e42db4e9b8d4e0ff43554e99880628fa74bc9991d2b0fcc4cd4e93888a2dc271ace3510991fbe26687ee93ef27dc0024e918ab23a3e1578b309d1b028c5aa4e8b83aa0b82744c4d5099e2572743c1d50c6d3a1626a84cf1365370e2a18dc29d0715940954e8185820a5257cc10315f107be0f781cc9cff003c04f8e209cfb021406149eb93d6049a73dc3050041251e4a583fd128d39e603a80b89cef1d0473ac3fd0e7539ce0fc81d08087010c0024e71818a09922ebc5d7047139be05080f29cdb2d8c21083e49cd70804272435b873e0d6a734ce6910bd2d062978b409c67265c15f893287cf0f9c6e34ddb85820b8a1bdc37b072117f62fe825e9a3701741ad8d1a928b32040108059128931be69384ec870310ac1e081030702108421143818856383c20f838102063202309cd6d0c262d024fbcddb070523ae47388eb07fa23c24bdc1bd18dd234651b84cd13ed1b8646886e091830b0446040ed92f603b26d3ce331b4d021e13280870a3139a657481bd132d399e2a38dc29ccb128428a82429cc7128428a8487091209246cfc0990041201e40383fd100533ce1138229004126461168990995b00fc02c8d9e986b381c2bb4a078a8e0cec18183e4932308bc010494589ca13b2471c4eb19e600123adc8450ec2100c4ff46e1928a0b144714467986a119c60545778aee281a36dc2d704c11a5e6568249044e0082349c99309b2264221dc6e10db610ec36c46918d221a5c1f886928d97))) (q (ReplayFast.packedGroup 6 0x19c360805b07fa1954341405b8d56016c22d80071b2511a635584690876001c32e86d70806028c331465d88d210ec32c80070d56028c1fc86668cb30fdc355446988d219641da88190d560fdc00386b30bc2196e196867b0d7d196600383b50cb61b5a234c6ab087e0ed440c86bb0bc21b42033c6ab0a12198432c8549000e14d429d85390d1a10ec337806701022d5435e808b07f21b6433b868708d1019e32c85390a6a001c21d850900ce10ac20f80f9165e1aac29d866f08c619842a4868d0d961a4469e85e50be2376a32cc6ab0cfe100c1fe86610a12196c32e853f0cb1197634e8cbf0cb9196e355840307ee1b0c04086628cb31aac33f840307fa151c5d784390d16196c34c86750cb219cc70d465b8d0a32fc32d4699807e00ec350468b9cc232fc334467f8cc2142c28486ab00b600f401d868d0cfe1ae40968463025e199c34f86a301de1bac6a786d7011611642a38c610d161a646858b1b997a075a35cc6610d1a142c284805b0d3e1bac3518d4f0dae10e422c854718c21a2c34c8d0b1a86376a351c6ab0dbe0fe404086668d3f198434685090a7e150436b869f01021b7a34fc68b0d5600f434f46a19a8e34fc2ff469f8cce04ec1468bbe8d1b1aac35080070a6a14e4351843f0d3d1a1e34f82c30d0d0a8e15782a28cc3198435c868c8d9b179437246b98d560fdc3548509008200ec36185e10d720d9c354832d0d991b9610e82948dc70c9c368c32d0d721b3626886d08d1b19843468b810dbe1b5a21dc6ab087610fc21e86cc8d7b19a421f86628d771aa421f86b48d1b13ec1a3859517b11a0e375843f0dad19be343843f0d191986330866f0a7214fc02d86b30c8a2ebc35f845910320cb433dc4d10dc919be330853f0a86016c33786af0c8a2ebc35e845910320cb426886e28cdf142429f86610cf61a0c337868988660f2a337c6610a7e19ec33786a509aa19ac10ac595042a13c2341c53f0cde14e427d868300320034009833c8d070d1c19984330d5a134c58d866a8cdf14fc2a3805b0c8a2ebc5f38459011620641968683043619bc35d8ce11ae519be21384fb068e134426a8b1b0cdd1a0e34184d10d1119ee02d8baf08b22064339c6710c8a0cb433984d10cf519863558b35167e00f401d8b5916b603d43304b5b850a19825acc1330cc30ff43304b3f8d56100c59ac5390d561b2459a8b3f07fe199a59fc03d007604cc0774b35807a00ec00a800d015e04cc14280f48d572ec43554b27843a13e2591c4270ad12c762c38d10961f087c15f8250960f352425146df87aa1b0c36483f10dbd0b3e2c382ce960b01547134aff8572395257cc42b1ac9218e219886283070ae40c1498f8aaa2c3a4b4c58d09e1251e2c78b82928b109474948eb88562be2467c42d19e9211601580488da70adc5bd468f992620a41984653856e15a2314c229048916ee582854a893b16242aa856888471384583429b8536376a1e0cb3509d1048602380bf01e5044e3298a04820710f46664089806600dc09040138a3a004c15c81791cca1284140826d0a26143428a8507090e2cc40c18249013202ac6ce8d950da6398a009c013011203de15d805502ea3792044c51d0112164c7488ce909e213a410184d701ee1a6c35986b50d1e14941608d4481ef004c21b80890b26233a044c0130af210dc414806919d20224199817b094a324c0ad85130a2a141c1e8809b004200f402c82d707823ad2044c08901ee1a9c42286b281ef004c6748579086e20a407b8cc7094a324c0ad84870206044c211802115f2384422d44238a0e144c1f28c3f004210e4060841a8227004c21b80f7198e371c6498487020618a463f839082072d8c1c840f78112004c6748579086e20a419180210226144c242849d01ee16ec57c810306b6108c1bc845b0e3f030461f45bb8a0e144c01085bb1b8d03de14680f7041a322a2ddcd1b01ee117606083eb06b60fa207bc19701ed106e20d8e51141217fc47543e781820992089c4a102b602240348ce902250f06131819b04d10cae4c88e668227106c7288a090aee30d4702897b128d0226009843701120ccc62240898d62004c2bc88290226324c2898515090e02240898c93090e20a4009857906560082089c0130af220a419181130a2614541e08089804210dc04a8af90206022421180bd06f2116a1e0c113093a004c1918b270657141c2898dc7017a038a178c0bb04c907be10684df09d9044e009857910520c8c01081ef0aca044c1e0810315d60de4172cb2500bd044e6e382f10226025405e82e5077e038a089c43702260e4a178c387073a2c8a0f7c0130af220a41918021012a10dc0f783c102062bac5ad812883df07bc6e342e58a12142c04441ef802615e44148323004212840f7802105ca10dc1c982f1017a025407842e5835231e417282f1817a0efc04a810b0112142c07142e5817a025407741ef817a004c1918c8918fe0f9a009c8290a3a004c15d81750426316425284a103da143428a8507090e00cc1788945002a39220ccc545032637520bdc487064a324a0b4c2b5026e2c72087c4a50942121c19d4013905214740098435021e1ac4278855b02d2313c0bd84a519260f4428a85070136263a0bdc0130d620b920b4c3391af1043e0098435042e043c6638c59090a0c9419c815b02d206640bd856503de) (q (ReplayFast.packedGroup 6 0x22c35b40cb8a860d4c0654cf186523662677c42f161119f633e8ce78b262b625bac51f16e9327e64f88a28cfb164c33e8c7c99cb0ccc6634197832e0d7415045fd8bfa030a670c4cb1bd1337666e83fb080227ea66ec76107e61d8a578c3eb00fe365232ac55715e107f629c865481ab301c5f880d517b5065e0fe8196901b132c4064cc399860942315c4690c9e195c2ea85e50b9e075c6ed862b1d0132f651d8a2707ee285a2bdc57b074639aa65cc515045e08b472d4cad8b1a3722310c32909490e1e1cd83868977188425d4ca1857e0b144d24c8b831a3392308c0830c212ebe140842d014a0f3428b83b707722eba571c1c31cd60a82366c4d1099a2b8a159c2b30d99236646388d8990f0e746894aff85022bfa62ac59318a92dd62c98b7494a713442658a528f0b029c3c24be582e63792375c3b3076e0662106c587041a1baa347c68f10522c4c1988d78979f35b465e8de2979b0adc679824895570cd46ab4a6f857604923e1c3531b991eb62658ac88f3309b449e479186a634e23c6c2b702e21a8a1c3c305070d1e160be86748d9f1b3c3c28401080629ba3c4c7c30f111e163678aab0d9e0ffc53b47778eee1eb43c683f10f311e063c08be501be2f3a3c0c0d901a62f323bbc7770f221e123bbc3fd0f011dc63b8877707fa1dfa131c5090a2e098a17ac597056a0bd25eac8db00bd02e605c8bd499030ecc2394b53856e08a404c8b528ca714843294c79864e1a72635c32d16d20f3a594c50716512c0615c8b0098cb14240404c61899e20d2622c25307b2333261ac4cb13050e161c2841e837b06f435d4c2d9ba2004a5f3c021189e0e5619083ce80a310d4028833507290346157855901a1098628a850704c11cd60ba8c588e6700ec72442f7871e0a620ffc1ff0e660b0c162873485630ad417b426b856209aa33ac2250ce92cde2068c8893730fdc1fe89b884b70e740fa8b3682a3054412d819697c32ef40e84bd9874202da59bc03b00bd0c461cd831096472cdc37245778eb615da410c4d3104127962008403150526361098b22928327641fe89bc925b36bc4f148df925a279415f898c8e931d2446f82c512811d2616182c111991cce0ff87490eb907fe0ff873297ab2f5406c8bea93db02e460546e18dc238ca46bc6e1118b235c16088cb0586231246bc8d707fa237646e82c5127d217e4e189df07fa27b240fc85f109e0ff4418466389a2207a330c6610cc5273e21b83908e430c1419f41ff83fe1c82465c2c10586232a460c2c3118125d6487896d057e270a48dc97512360afc4e74bc189aa20425dfc52d1cb12ebe5d28246975b064c0da4b99886212725c1c32d11ed2dee2168b4481b7036c68544e98b0e13a214dc21d05352d8e0d88c59032d0bce15982f296b7064c25b851504c12d662b28dd2846b007c00e8234967f05c457f4b3588660ccc6a48b38965f15642ab897c96470adc0b881e689eb187c0f8cbe109ea126a0a2c1f1096504fe09f814504712c662948d231ad923261818340917b126c27a8238909b13443bf45618ac213c241ec4cb1c0916ee29485ba88a7114c464482f943e365c50046e38996044a172c6e309f6158428082e5105e0f941d084e8905f158463e42e58dc615841724789950a100c3c447c387fa10043d4473f89a2296a375c4e309d5048613b81208dc713ec280803d00820faa36fc20d032206d236cc4010f2518be15f8c4d05c206e46fb44198a3e0aec65c4311862210641c342a783920a9a008c0110c5d16162c285808daf022c59d432b86560082368c1af0362011c14640e78766039a366c51f0aae2c8a365c43d18591b2621a8b188d8700a402b46c180860c1400246bf806e0f2a35dc2c5043e0a4a35cc3af18d51a8e136873e8d431424729448b8a86063c24580208d3f09cc0c981ae8d3b10cc1e940db9a86321a05cc0e101b501ee03d80b88d3304b45a14691843e0a52346c01f003a08d418445cd810a03122d4c02b015d12fe5668a8d07fa2b721ccc399061602da0c5c4a9031617342d484be8d170c1421045b5856608440f341ad8c0a06b21d8c5b50b320ec473c468780fe031a342c0bf01e91a0e21a83d28cff04cc15a8b988cf713742594677850605e433b82430aca22f425046778a2a1282084c225021119d615582488ce7011c727448b89160d5425b466981562e322b7c52709b215ba333cbc10ae5198633086fd07fa1bda331c82f109a0ffc38246618806100441346159bfe20f2221c44301fa343430a465d88660e5a32dc2b10cb509ae1358cdc8cb709ac39f461398fe1f0a2c8c0391cf5162e01e8e37010a0082256c52f0c2511a62978c65199910ee6f78df0868b0bfc1a242e98d9a17c2145c42719e106ce2c582b501a3147c65c406782b606ca02dc52d18ca024200ac0670d5600f401d801500b603cc14580d107f2199c35e800681a300f401d80f30dae198c256859101a10a2e01e803b01e60fdc201866280b7016c355804100760fdc36186a90dc60d9a02dc6ab00b60a2c21f83f907e2001c33386c90d66386c193865a85171aac00a86d7000e10ec5aa86c107fe0a2c174405b80b611a414586ea88d3196436c405b8db21aac1fc8668802b016c00a86d90d560fe4051866880b7005436586aa802b1aac2348015087e001c36f4015802a003423480af0d56) (ReplayFast.packedGroup 6 0x310201ac00700692c060038b0095f7001c6bc4a37800e364a4f6c0071bcd226e003889a898f001c26349eb800e2eba4c8c007197125460038bcc8c23001c30848a3800e2bea406c007192d164600385908f03001c5f3476d800e2c4a364c0070d91122e003848a8d7b001c7234423800e108a35ac00718f51a3e003868e8d67001c4f546b1800e327a357c0071cf51ab60038e488d57001c6794697800e1a5a354c00713211a9e0038ba48d4b001c6924331800e0cc234dc007161518e60038638841f001c1074689800e31f202fc00700bd008600380208cdf001c627449b893619bc340c0070a7e0b3c229805e8cdf19bc6e346718a4237fa337c0070aaa126c74784fb059e2f52335ccdb11d1197e17081b90406323232cccdb11d9186e33f85768a77133c51b449b8936111a27ecd97143d126e12781498b0e155462e84fb0426019c646814903a200240fc854c888f36841a3c4d310190a164a684cb12a109ee2c38555187509d602a81ea849f093c4f984cb13e9097e2658a36849f13442668a2a841311245cb40f5800e34b2073c76d167102e61908688807f001c0538d9e807b001c02a81eb00ce082421b812900be39741cd8379007a3a7433a8146807b006c0e48106807701fc0624007800e2e040038217176200fc01d842d088e001a01dc6ab00761acc0038285007900fe359803b000e1a9c14284010cbd00ee01f803b036901662cb82b51a3d006600c82488083147474840198a2e0f42006c21b0a5e0b0c6f1864f0ca2186c2ea85df09fa094a003c00d003200340038bb10d66197c357840107f61a9c13d86a8807b100c32f401987be2ec4357400d801a2fec00c8bb10d69006602c800d17f61634652853b05b214e4003869b008200fc01e8bb10cbe1a0435482c3016a2fcc5ff84ab180500360068bb10d6500365d8800d000e197c05c83fb08021aa400c8d650d4d00661a386ad0d4e0ccc35280b916ea0aec26a866a802f0afc7458c4c801b13446b9863d0c3e11ec25e8491002e0c5424d84d302b62ec400c800d067a19ac06ac21300cd005e00b86a509a62fd433540b988061aaa00bc04100760d9a003c00704ee2ec402c803b002e35ec05c817504262d8a05ccbb10d61019e15d8b5e800f2ec4003401581560ae41e785170489001e34d80070d66010401f803d002a097c45182bd017203d406a80e70d521964096803f0076356404580a50ce20b8c2f885d500ce08f206ac0f5000e02e406a86b281eb001c00a86b30cbe093c01e804107f61aa42a38274817300f401d80b8802b00f401d8015017303d405c865e802b001c35986810d3600f401d812d002a197c09d8781011619bc0558671196a17541fd85f10d520b8c46782c30d6919be32f824f88021a9a00ac12d0d02001c359803d007603cc00a80d5826a3a6a00ac08b0d3600fc01d80a50ce234dc6df400797be1a6c02c803f007a00ec30c82d90aa631a435580070cde005435e813b025e03544f6824f17d5005600a803d007639ba00ac55318d2186400a4dff855631526fbc42d16851a6e01d869a9be300dc72f4da19b4228aa430c21f043a21825b5c32d194a158c5b54de98b1a2d5a697c21d0baa16dc70b8634992b325441a83f3104d31d615d81e697f307dc0f34bf7958610f4568477795a22acc1f88a908657313c1e8427184e20caa367c6cf0eed0b7e5f58bf905be2fda620c2e7077a34ba61fc135086229ba48ccc4115a5192628f8648921b30fc63a4731921a246439883f30e5124661fa840112312436393890307f624326f3c2d51a4a2d923b6c3d51b4e28941fc876c9b27364c7588330971b09b45c64b018a2e0edc1dc8ba516012ce66d38a1495e7142c28a84b28cc7198c53184d510a5198e2698662873b2bcc5be437f873a0dfa239c4730a262ce2174c0f905d13796295843d0ae537362688a549987330c171429783720a5a6e4c2bf0bc62562342c0470d0936be460895291c30b0447042e985d20b8a6d6c2bf043e08ec6cec5d50be20b8c03682e08c7f14fc22684ba882718fc20948e185c623844354d939b26324a6cdc98b0996264a61fc35b187d364e589818109491a6e02083690d3535e60b28173004135961d98b7297df04b4503493197de24c45f04959857e1a424aac95507fa25626aec4011d31355e3d384cb0f552f0e13c8bc29a0b132c535462b857e087c3158d0a99ff111466f4b1b96362fba46fc15b1b35107667f841c8e931d2446f4be185821b92149c50b0a06144428b8be080f71a44149807b1a0a345a6a7c5150a16144428b8bbd1d5d352616280909a7f287c66ec4cb14450e0600d8380856716541594b3f85022cfa669c0e502750bee1eb82fa88a714fc2294c9f8572398a4f5c2af1d41021e11780868703003c1c0455f8abe27aa1bdc42906f5275e66e89d698cb10bc23b4a198b0e384a505c22d1b5922ee5058a1d087e28622cfc59f1cf100d601a8cd284bb097418648b380660c141c7833c914714246ae415589ba0d440aa489b8152026c57d4719885e180a33ec719117619f445983f707fa100c64f45e18bc2142466b47198e32385445147198cfa22cc1fc871907e2226c6328cd69a5305240044d2786d618941b44d2385762d7268dc329163d344e10f85329a2314b416089431a8615ca24ec42f0939328e2188ca28d6f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d843d4878907f62a9c322873e8ec317242b48761097a00b420183f70f2a1914268877a8ec3172425e802d0f11172601685690b920b3425e8769154e0fcc3b0476987ee0ff4539827f09a229323b0ca8509a209fc52d46db89962ada166c22b04ee2ccc659834f05991726674856904ee011c36f8263097a00b40df86db154e0fcc2e48a848db709dc02381bf0dbe12f4674802d07ee0ff453985c98a3e028c70d808101e60cbc28485170772054436d426384ee151c05f82d704c60fac1a7805e8ad300b425e8a210ad2100c3b44569805a12f451084bd005a0fdc50883fd197e280a163c4250ad107ae08681ea85530aa416385c88e6f37ac51147218a3e14642ae83cc8dd70cbc1b5802b079d1afe66c8a828d4f07240f342cd859a017a056c3fb12910276056809c8d3f10d439045f7941e0fcc50044b18a260f84258457d8d7e0f3226ec5931c4a0b820ccc59303310d9e200870a83331a2466f402d8332064c016859309ba12d41ab836689bb00b42c984dd04bb131c278402d84ba066401681930eb60ecc1328da9096a0d5c26386a70ac613aa1b3c4c709d50bc601a83d084cb137c26e805e84bb06640c987c305e20d9a016c193017e09dc5c28e57005a386457984db09be0b5a0ccc5f70afa099412e8549032610c431889d70dd635641e5889b033119ee33d870f07f6225233dc3f308021c422fbc19305e207bc02f42f189ba0d4425a426584e6085c10a869f175a09945da802d84e6085c5d6869f005a064c2a282f10e6e228c165867b00bd09960168273032615142fb804704ca1d840c2457d8326136c676857d05a212d41cf805e8edf27243b2c4cb1395097612e87651b6e100c3cb84cb0f251d9612e83f707f6355a3b1c763155a100c3cd476387ee20ea256cce1095909762a4825d1b8e1bac040425d8e6e09dc02386df175a084c12e4761803608b4738473784ee064c2a28b6116b62bcc1d0836789be017a12ec06905ad06660cc83031d7505460c8818d02a2008418e825d06cd1c8628986a791360f3204ec09d004106d60da8d6304060af41708d4319c5196e1fd83f30f0d186e54984010f6d0bc611782f084d710d413545d7813600822e5c09b000d12b64f087f884d7169444d8b3a84cb088c13584ad00fe0992043c0871ce116960c98e30895b1a9c32d44939bc6105c67d447580ce39745fa80390e410c1e1de880c85eb32d433e429b826a039a058c22901610a1603d825f84be28b2076c4d31021039e2c98c6480b301645a682f480f7039c03d8d3f07ee100c20d84cb1c0501ee073861b00f5039e03d8595194502c609a84751512315436180ec80f70cac46088e700f602c4183828501ce26741fb899b197e100c3a540e7843e14a419584ad01ce028c65f808116aa0e9c14d8b630b4a124c32545a5917610f42208a0c85372c0404040e7886a039c59d808b015616943b2870b1636118c14d45a5880622045e580d7053512b650f840307ee106e6b78766850b239c183821f0656230403d80b1086a14a416a85930936106c3a583fb13362bbc59e886d01160a14236441b8b26087c21a841b0b4a0a345ce8419095a2cf4045846d087211a406d8b1b01ae1c2a256cbaf0b961bcc3b1815f095a0f642ff45cb843e0fec2eb88048b4b02ac5808d58883710d43b383fb141e2bbc59e8883011623ca183c32b1182239c03d80b1060e252c1fb8949197e100c39b4307886a14a42c9849b0e6e0fec4a48aef167a219c045846d04360a1611d84390b4a174a058c32b134a02c45138403197a32fc3b740b192a6164c24d876f07f6285c5778b3d110e022c6d6407b91ce0cac4608935050a01ec4178e51043e172c4ff840307ee1d844fd883d0c9611a406d80b1025a0c1c24c841a860f0284183483d8872118c21e8dc913fa03e4401c42b16e1172e1fe8cdc860f0a04078407b850a0cac16a88c111ce24d42c98431126201ec4cc8401060e1d2a03dc5cb0862164c10f807b100604d423884391a8e01b406d480390fa0a343b08b9b173a2a2440185d782be12b406b85d680f710c42c9821f0a5220f4066813507e611c421c864b0ae611a425e864f0ca217942ef807b161d172e2c9883d057210c42e549318862164c500899f140e220c2008767026a11c421c8b1b126217fc6a3808b01f2078461f8808940f10c42c982b908021d9c2e5c1350142049407c8d3d0b96195c5038ce2926b0cac49a8a2e97630aec093c055086e049a49ac4cb1471239e47388ec91e711b421c8b1a91cf132c4774691816a087c16286910a65016e05a805a8d23177423485e508721a4407c828a8927199c24985fe8f0b02ac21a8bb089ef1e1402a84f68563165c09b82b091a7239c20087229183230446988c1194224d2460cdaf057e23044794bd5883201a25e6c5550b0e10625d8cb0107990cae2aa832b0b0e10642234b978cde0f3200cc2b707a200641dc83b702fa05ac01044f7886a2d541e683b909ed06ce2aa81b28f0b10d45aa83cd07a60ee41db8107172d1e06157843500aa04a408087850cea05ac3c04baf910a1c2c1fd887e974b35b465a815b01162d7a5cbcdf106792d8e725888096bf2e1c6d8806684eb0aec13a4b3981562e32375c5130dd5126e21a830681ab056c06a432b97f6126a003c00706552c4e0038d6884e3001c1384b0b800e) (q (ReplayFast.packedGroup 6 0x1ec1a686b105f2147475b80070a9210dc310832916de15e430185130a1a141c243876d163e061416a8179051a1d8c0ee885f06c20dac30987df034e23ac09d83e308ce302c16f80d70f5d1ac621a8b6c85f3055417c83c18782377a339c1790d610be617c83e68c371cac20089068663145411382290662324a17cc34d0a3a3adc03d8007086e0ca45b7850d030a0b54631851d0c420ca421b8b6f0a1a2c7c0c28eb705f21524146836b034e23143308c3103b230ca25ecd8714c10d361a6880d00f50d361a6811d8b2610c408e437b8f1212f412543658636273c1bd8c8906c90d360aa834c897f2a5c1fe8ad4836b06d456f434d8a92388c1fe834d097a22721a6c1b5097d092e4f2876083df10d465f81cc82ab01ec0aa86d5101907362a1835307662bc459d41858a3a30020b3c9b7057e258201fc1cd02ee059c01f4155830a164c03d81ef02aa09720f7ca61033206120eec92707fa243a0c2c18507cd073615c893d0496029c355403f857200fc3558244831f30d44c0418580f615240c281cd05721b3c5c48e4f0a860d4c017831b031e1aac01f88af04890736023816f15fe089c114817700420c6c1a68364830b33a4590807b1ba201a40038549030a207c0e6867309a6186a0e6c83d0db106160f781cd05aa152446b88550a860d4c3398dab031e0a3433081851862077460b4855992a388c41ec4d3029d20360798a608fbf0afc4ba83fd130d1f6e40687db09961f7a406c4cf09a624a23c8c59309251c662a1879081e70c9c4318b6701e5060e35884a10a2a060a27ec2b7131a05c4109835d03da06c40d782810c0901ee03d8549086a13f415d8807101a093a27ec801088e312403d42f1857620f203dc71905e2152403d84fd140612f441d8a0080f70aec00385490862201c03d8e910426158227ec54910760bc42a48855097a13f242aca31099628a2104c425041120f603381ed009e043a41dc0131023161c6e947198e32066440042098a0e0822403c98f00251f4e47784cf0fa51fee4f384cf0ff510762ac8a8885e3107440382f1049e1074403880d842610d415d805500ce2f940b286ad06420e5a178c4351d620bc40bd86ac901713344724807888e107467288008ff3133c26a89f48f8705e457f47b18c0a06c23bdc2bb0c5d1c6608986e3899e201a34ac4cf0cf911262678826883b10742a48b21002502c6140852102de0ae40508511016110762248549083a20ba224c6e3083b066412742098a26112420e820889d30aec6d144c597b21a542624007800e138627484e105a2017a271c4851a720c0c6ea41b7836e09540d842d185a2138c58e45978862165c64c46a382f21a8a344c3290e3203ce64483608107020c7534007800e03cc3448ddf0b262c943bc83c18b260f041d18ad88ef3055402f465b85722cc2178c00f06720bc432d43bf9462133c40542f182f6147464985130a1a141c17840f3800e1a24414868f001e03cc196866f01360f3a0cec04704ee06da079c19d0a9203cc367419d800e1a24347801d033a151c06083bf0702038a079c0070d121a3c023827701760254079476987fa0fcc524473f86621db464946df865a386a030c0611741137e4b183f712cd06562a284df032a12ca36cca8b07ee29e2350c9b9138e0fcc4dd43e7902e0ff46fe419d93220ca46e88b6f0c42141c34789cf06d60d840d4819d07ce0e62344c0070cf31524009445d8a8e1172338cbc113f1108621081468cb7129425083390ed90c8e1918c928b93121c48641518b26126a003c151000d15a642a84d514c9001e0038e4514c10b4e32d86d914e107ae3fc84d5135d05460cc8006823b1a24236402d8ab219c2003c02d02a215542c3832b000e04740f58a83029e098c0a8411d82a2161c2aa802d0ad21724003c41917aa098c53085550b0e106421a84e910c60c9c32484f105a6315c1cc839706ca04740d381a107a234cc00345e9898e108c27645c983d633ac0f5856902a2114c39f8277008e1b7c02f45698656054220dc4cd0ef1098e2c3845304b907ae0a884bd0b0e00b46e981b589a6132c42b415199d215a42e4852704c6106c56989d9143e2ce445881510f4e19e421a81eb1676260404582c103ae174c5678c511bc105466748569083627641318a1f15a6147c0168277197e011c0518e1b01023a340df86df01e60cbc28483b91576054448c86a1036a0b5a20dc569083617a420187b68bd315a420d8263197e0fdc55a41eb8a3e151c0f5441b8bd215a465785e904c615a41ea841b0c8a100c3bc84cd0f65106e201841a8bd3098c2b482770ed21dec65f80a307ee02045aa8683141e14241db85e9065e011c0da818d0d591dee3b4827704c615a4674877b01460fdc5aa8973141e115c2f482c1008e30dc36f82d68ef732fc131476984ee098c2b48ce9133e09fc4d7804709aa1fe410981b702ca05cc166c66f0101098e2b48263059a053c54142cd8ad233ac131c56904c61da450f82cd0f4e100454147698ad21da439fc9e50e7d1da61318569059a152441742638ad233a42a489e5105e098c3b0c7a70e7f0ff43c3426384ee011c36f82628b9315a42e4802d159a100c3d883f7197e2aba2e4c569005a152425f41eb876615641578bd5086a2cec47b857d01360c74356803500d22eec5de81ea8ad317242b484bd005a) (ReplayFast.packedGroup 6 0xfec201802d039a0cc66308c81102d06b6016840307f6032c0d6842d06622e0c64087f90fd90cc64cd81cd865a2da45b941ad899e1fda016c0cb066207340d6852900320d9c2a5863d07f6032c26585e50f1213340168a4a839b100c1fd80cb039a0cc61988446839b20d42698246835b14a400c83670a9618ec628863d0baa06b41e988cf167a022c2658cb5110622e40e68de309b222d21e9c3fb01960f4c40284d3141d0f4e0d680cb097906b600c81ac86cf0fec06587610996267c198c64514c107fe2658cb510ed06b620181ff08662962065c1ad10aa032a169c4cb05a506b606587850eb6159c265824a819714a400c81ad0a9618ec628833107a6168c218841b0cf61c3c67a83670e3a342c6f1843909ae13640658716883700640d683310a52152c32185cf0c7a17942ea82bb1ada2e940ad862f08fa00640d6833107a614a42a5863d0baa190c2e78ba50996106c28e841d0b47168c339c70f07fa1c4a2d1c5290a96190c2e7863d0baa15245d284cd0ee10f4e29480190a9618f42ea8549086a0f4c2d184cb10be1c522d1c51f196a022c6ac850f151111f6266873887a70f4c71e83b30e160f2c196844f89961c521e9c5290a9618f42ea8cb501160f4c59d8da709960cb412343318a5200640d6854b0c86173c31d85db0c7a1754200844f0946168c198847d0a3a06b429480190a9618f42ea86430b9e113c20e85a38806100444b8ba5099a357223ec019035a113c23e4331866221a2251c5290a9618ec2ed821f057e094c06b85ba8663100465a80d301ba2d045e3896d066219ca23ec40116a21004294854b0c86173c31e85d5106d113e2948019035a152c31d85db0c7a175415d851f086a113c23e8b990b46128c46085bb01ba035c65a8253043e219a2d1c51f086a1a1c23e44a3865a2dec5b980a90a261b240b684a288fb100c1fd847d1102283436b8cb488fb2e0c5a288fb1c79113e21a80190a9207fc227881b0509113e00c843503fe147c34341ff880614a42a5863d0baa07fc59d808b196a36120ffc40307f636d20d6c549051a06b423e85a30e9a113c1fe8753107a0b540ff8b9b173a2a222d1c549051a168c28f8bcd15120b540ff8b9c88fb06b4384821b0a5200642a4874b0e9a113c1fe8753168e20f43a8875d075621ac332863d0eae18d423e87350ea91d2e0d6851f086a1a1c2d1c4350ea60fdc3a5874f1706207a0d6c529003215242008403035a215c430886f089e26ec49c883d138634842a582c501a6168a430c1ad08060fec2a4843510c221f421a82bb1036201a430c1ad0a920a1440d886090af086c42b481b9b0e147c5e68a8902460b542ab881b000921860d6843508060fec294801910ea24fc43089c71676022c690487d938e2e0c4ce41ad880610040d68e45137506b62018549057606b428f8559151236e2436cdd7151d219621b8cf1100d218e63f814690bf0aec21a880705f228dc1968eb10302172a357cbf50d5e397242ac593086214840b88a890d0e084c42a855700ce0b544fb41ad82ea1cd40d64855857621523f7c4cf0fdd215e10f886490ab05c4109898d0ca607b408f820d0cea0a4c12441ad851a084c2f481ac8ca715542c38652907b10c467a48379ada32d40ad808b16be37ea0d6c2130359209626588ec8ddb133c376481f89961d5232dc5210cb51f7e3aa84d30de1159e5a98a3686232dcc2b28567062220923c4c8371a8225ca189c4cb06251a5e34b88508f0313443be476389a2293a3b0c7f309a627222ebc43509462c1c6b584870152175a39ec4cb099e20da39dc2af100d06b60f381ed06ba06b2399c76d09411c9e74487e88e07132c396409d8a2e02722e4c4850b9102c613780b08db302ac3c044b18a8612c2281c55915ed00f615d803c8793140c6a740838792020a1c0c01d0701157e2ae855e8d7b0cac5174323890e0c8a1cac3b707290ec62968c4480fb01f41d846ab805e1cca34bc01713111a1e2c98b088ce719cc1f984010e7919ce39d83fb12c5014e0298037072d081e10381ae8c7f0014644838707dd0276113809d15561aaa198c5890c7d073621681cc848f32bc381409782f20cc41408247012e1a3a30dc0c70d0e0ee46ac45a18c360ff4201872688cf168423389068b430ff41fb890286f70ff41f9889e84cb24541fd872c817b02f458541c3865a36620aac2ad16c901ee3db872d05861d5200cc07b02aa070c13282b7086a02ac00c832f063a05c434b42f9865a1292132c07b02aa09942a480070386084c10a8b59009e0be42f442df85be1ab217cc1650cde32a404d8afb05bf0c7436441c382aa0dec16f8e5d0426374c64684ed0b42161c0e142df86f601ec0aa8bf50636001c5908e5d042a015415d821300ce13b42d08afb05be0be21bdc15504ca1af403d8e45009e19cc1bd448b86a6122a16fc01d001e0aec16f810113d91af60aa82bb00f6001c2a486bd0d7f084c39a8175042a17a235ec155009e01ec722826506f70dec65988c9163d09960aa821304ca13b2301c5b71ada23322f4c6d106ba079a2bcc3fd09770fdc53a446787e6244a027c2bb009e2f92228cbf90da10d365fc81b085f3084c0f681e902ca3aaa16fc2ad003a003c35e81dd838e017a0aac155034f28642f4418588a212ea0a7c14f0d7d05560aa83c100f60d3435882f91c5a))) (q (ReplayFast.packedGroup 6 0x4ac0c281ff89762a1a0c2c54910bd04ae044886d0a52029400c854b0c7631440448bcd025629745358abd149d04ae26886cd15622af456740a5805a18c4044802d014a32fc64289be814b022401689cb0c6202241fb89dc811306140168089014a04ac640829b1a361b8a0c2c0a5025615240aac2bb10c904ae0168089014a0a6c65f812b0996133c71183fd109104ae052812b0032022401685290a96190c2e7863d0baa32fc14d8ba509962cfc44c83fd116104ae09581cd02a9011e023836482ff05fc12481850a2a34020c2c17f0492254428a8da482ab00b404480a50256320428e81550a92346c0a88eb700261594590816f10ae1fc400c84cf0ff636043fa416f8a7e06120aac0a5005a152415d812b02a310dc68d8806825700b404480a5197e0a6c2658940819714fc0a484530195029605281258c6200b2052c089005a04941f3812b014a29845a588008257006453087cd10022c640ad82f8824b00b459f802d011232fc29480190a9618f431d85d5025604940a884cd111e1cd465a8a5b078611fa0a8c4cd147d049600c802d011232fc092812b0a52152c32185cf0c7a179415d83fd099a22244f78b1902b618bc4aa8a370d0208cc0808154825729641fe8dfa824b00b40448cbf134e0ff46fa40e982ea099410985e881970b3c02f4097946e201a044c02d01121f0c01680cb011203a404b8019024a04ac0a883f30e7905460658019005a02240748097024a388c095c5210a52152c32185cf0c76314415b849d099607fc1f9859309262ad2092c9eb012f00642a481250256025c6e3412b814a0ccc34e4125824a132c0a741258a52152c31d8c51014a31e40a840e981d20734044409d872a02740b7410f814a31e415c86d909ed03a6530802d167e0226016812b011203a414d8c4904fd03a6044812b005a043c07484cd11120fcc44540e981d2133443d40e9865a03a45bd410f84fe1b7c5b140ef947e0fdc51e408980322c640ad812b005a152404484731a360a6c6e340898a5200642a5863d0baa32d40458b1902b604ac0168549021e08240778135024a0222104c0191632056c62c85290a9618f42ea8cb501160f9c10d8019010231ac1d38665077d043e04585490576217c0878431024a201a087c5490d7e371a044c0130a3a3a4425084a5021e08246478107011109960ba804f021d04ae01680190256099426588a107e6226213fc37b112a0fdc44b42658a52152c31e85d5099632d40a7808b024a17da0ffc42f0b262d0c249812d1526108c2df41518996283c50f8abd0d7904ae0168151025607fc26584cf196107fe02782bb0146020427b83b9003e19ba095c02d0146152463c8a6101020ee470d832f063a0aec10982cd15f604aa074c42d168603a41b5412b88a2007e00f821315f60ab435340cb805a04ac3e180cb005a04d4095801903fe10c42a48593100e0aec63287ee83ff07fc29481250a96022c31e85d5196a0fcc43841ff8f8607fc13f40ef81de159424d41ff8a521b7c092826510dd04ae095802d019607fc0928e9483ff022c05085290032152c31e85d503fd04ae00c802d019604ac092827f82a23a5a092c431026a36245c781250aca11da095c5290116028c0508d3b10dd03be21881350102028c09581250d062e3c19c833301de19bc75886c28197032c35041cd8f8600b2065c529005a00646238dcf1d1a183c265827f0dbe26bc4ec89c91906274a016c02d01961cbc1fd84010806245c477890b124a191421688fd1706134449440cb805a006429480cb0eb2152c31d864318a2173c0e683310f160ff43d583670f221ef21b3c019089a193415e85bb025a11ba198c331039b14a4016801901961d642a5863b18a21e5c6ec83f70ed61eac1b38781039a1eca1b3cb6706221e8c36e87bc862316242aa832706221922065c0cb08061004016801906ce26fc543883d08622a6c16186990b750d9e0658331805a14a400c83b3086a1e141e6867d04cb022c69d40cb880610041fd802d0a5200642a48aa914ea186c2a5863d0baa1e14146867d196a034c5fe402d805a032c19884cb0e5a1c8c2d085490e6213341328724866300b4065833106ce3204266872486cf00b419880cb0e521c8c1fb81cd0e550cc60168703019700b42a4840101961cc42d088d30996133448488f504cb33fc34440cb880600b4065826519020cc42168b8310150cc664084cd11f1099620183fb11d2073448940cb805a032c4128645035b132c29840cb89960992056c4cb124500b60d6802d019614a400c83310a9618ec628836707a602b42678e07107a1c1c6f184d709b2370438040ad819606b405643d38a5200642a5863d0bca152433080691a8239da1b3c02d01961524267861486630d9c0d6c02d019614a400c8401035a152c31d8c5107a6107419884cf083613342178812883b1004201844887a710041e9441b9c0e33d44188de309b2135c6e0882a87a70fec26788228663032c01684011c4506b6200802d01961fc2016c0cb005a06b41988c81099e133437a4331866233f419684cf0a3e1be426683f70dea1bf41888c5486cf032c26786f08663133c37941ad819600b4056c4cf09961bfa016c0cb07f6100c0168331085a02b46408b83100102b606583fb080600b40d6801909460cc42a48367015a10b439d43678196) (q (ReplayFast.packedGroup 6 0x1a8c1ce401584f602cc113803f016604d415c80b301ce00543c6816e823f382469340e78166047c11880e682df1a8c530411f823e1b4a09ac2250da606b41b840f5925a2b92059c13504820ae413680a501ea084c0594135857209b405280f502e219d4124811f931a083414940f58506039e01f837c8167194c08f81ec814f2a441ff8ad081330044184848e807f00fc3c68112807f044c111803f02f21e6201fc113016619a408980e70a8e2984003822301661524290803f04de2e3415c8099127a15dc09a80f4807f09bc5c6865b007e029c0e2804903bd04d618d834b139e03ac2ad8d0681cf044c059866914c2044c2a4818301ce04d40b7418384de1b3a0bbc221000905be1698dd8824b20842b4411399d200b206cc4df07e60ff44b840b399d209b401640a5814a05e40c140a599d202940bb8015050600b437040a5814a33a40bb82d5002a164c32d827d035613c2052cce9002a0a0c0bb802d0dc20a0406c80a515b606bc0dc898d1cd102966748015050600b409280d919d200541418177005a1b8414081b1022605c415b821303da01540b780a5025e0b8c2f78c51012217cc2ef85f10bca14bc10f8dc901b61aec58781031bc6094c07c8439016603f42e085c71a2e13646dd8803157106c66748015050605dc0168d9a81b333a400a828301b106be4cb87bf126604bc2f18c4c8333082446588dc82ff1b9c4e8417799d2253c1558171042607b433a8225021a2d920b5cdef1b95044e674802d002a0a0c1ce4109864e197206cc02d0c4e27a2065c0cb01c2035c5e840cb97ae03645f640b18d3606c2052c0a5125d0226269883e802b0ae400a405780ae0b14161893680af230c16088d4802b148400a843100ae1a1c0848b4280af33a400a85210b260b5402b80b118aa05fc002803f060a0222058c16b03fd015e00a8199002a08a4218859308da1114225843901622d0c08981ff02f22bbc6bb8ce9005a05dc0b882d5035e015c12280cb0382022c3198dcd075600fc67486e102f214841a583bd0256131c0ec852309da0c5426b83c70c123144265857515d108a600a8d7703fe05e414241af82ee05c421885170a1608a411f81af020e18b20ffc0150a42090c2888b30838b0d2c0e241af92fe111401f830b07c9005600a82250da601a20c2c05d05b1005601f801502e2084c4c681f7035d00560ff8265002a073c0c24265863e318a0c2cce9030907fe0ff86d3131a0f2427e41ff99d218340098184808f1a4c4cb4015802a011c0ff8437007e0c0c1c84047861600fa00acce905aa07fc21b8015000a2d7472e803f0646061200ac1ff002a0b24282854e802b00fc0ff80150f86011c1424015807e0c1400a83610aed08ce2658ac683ff07fc113c6770a9e142c3698a608413261c4ef82bf124d07fe0ff86d302e2089c109898d1d560d740d741ff99d200b41be41cd839a246a0ecc3610509073646c82c5118e24ea0e2c31b06c107060168b7c835b05e43314185805a0e720bfc557058d05f626787ba82df21343da416b82e205e4530416388021eba0a8c50b0a2e21e2095c30d07d504966be8ad6819715742ab80050d82032a091c35b03120fa2089c1c50c52030a00ecc891b2a0074309410f9b860c1c01040e981d212a42558c3c81d330842538c2a81970e5c1c140ad95662b0c2208ae4814b132c49540a180ba0b6a04ec76d0d523342044ccdf1a32248203ecb73024633dc1b040418426064c3d881ec805b0494020807d124a00b40448cbf07fa242a044c07d0082245c1fb892480fb0494016807d0f86022203ec0a1013a0224052807d008200b400c8549099e1f5c3e0806902a2346c3e8856500260874590816f0fba36043ec40a58576022403e802d0a920542050c09d0082119a044c09d0082132c044409d80fa312403e8041015a0fdc26589150c8a23b203ec04100fa133404e407d808201f42a484cf099a217c3ea409d91ea0ff447c40899c5e242203ec1ad008301f401687c3013a00b414d8089014a19f403e849100320284065872700fa010404e40a1814a0224700409d813a073403e409d813a0224052867d0a5200642a5863d0baa35b40ad821b1a42022c03e849101d2032c0508726819714a42a5863d0baa35b432185cf0bca005c06540e99ada056c3fe8e850143188459a8112813b0294034407d80fa00b4058852901d200642a586430b9e18f42f280a5011201a404e898910a20afc62681d905c102760168089014a01f404e84d314660ff4425409d81420274530407d81d20294044802d0cfa033403e80038006298203ec019163214a42a586430b9e18f42f286970a5200642a5863d0bca18ec2ed821b1a422c6401284d302ba1fa415f8c4d161e094c0e085c50ba211ec03e8b2681d3029425640cb8a52152c31e85e51632086c690802502c63132052c0890a5200b400c82bb014a152c31e86430baa17942e7818501d210dc02a8ba5170e04a433e812d026a03e40bf810f12b22d7c2dd816b02fa0b0c095820901962652095c1ff0256082615d843700aa04a408086ae82570ff44c140e9805a18c4104802d025632fc04480190576152459f867d1632056c62c80e8841300b40958cbf0112082452e83fd148508260448e0d005a04ac65f808907fa21b20c2c08b01420bd2095c12b01120ff462f412b8112) (ReplayFast.packedGroup 6 0x1fe61280c517c6042c03f40df860a354c1f640d780763534019838f060a0d0468e80d705ee23ac0b6873281af0e3c34540c985f616b404940c7985200bc22f8c25067e0cec2488389074a181c2f58019098103160328c24810f021c204403b815e301c61281150075030e24b8c28815f01bc612408587aa0f641ac839f184d020e5ed806b184901fe0378c06808b1184613839f08a900ae612803b0056301c08a8be900fe00ec0158c07022a2fa4041804501a62fc2041c03b0056301c08d8b7716f20bb4042404580760334302802b180e334c2a98015022a2fa40858c05010601141ea894518520d8405786010b3601c460d80c3011e100445680c50bb203a416640c58d6a096c613840f1845030e22f8087080902be61083450692308c64380e8810f00646144045819a00ac6038cd3019200ec066802b180e046c302811516f201142a9801517d2020c6108b771852001c4bb846b184e0f5c1418a76810700ec0158c07019a2ddc5bc80830c0a0d7c60f8c29022a2fa406983c517e2042c08d8683023202bc669855302720324043800714ee185c61381af08da29fc2c48441153902be01d802b180e03340418605022a0d7c34181370ada1b3c1a7820f010b01c460d4083807600ac603807f022a2fa203fc0df17b500ee0328be28057035c61480cd007639f400385cd0a8e02140708bdb16ee2de463480dd17d200ac00a8049091602bc166811103960ecc074827b07ca18e42fe403b807603745f4403b81c22f6c0668b7716f200ac03f8015009216a40e5803b0186031466d866d063a30a400381ef04ce0b3431c80e880772de45bb80cd01c22f6c0158049002a01fc2d481cb184204b4613828b0076020c6128c2908de11941eb8221018e33140c440c7818e2a7c1298cdb000e359c638403b80fe03340708bdb002a16a4336803a839710d41af83cb0cda021c0e540d781ae2fc210cc315160904a609481b90431049e15d886b11c20b0431e8643025a17942e7812705c2080c07c829719190bd600a889885d705d407842e9800e192a16dc0671a523232133c6a904cd055621b82bb16ba0552169cb871122019a168c2d10116075c2e985d51a5617c432f863685a310dc02a82bb170e04a409682e8859f0b0402a82cf0be217542f281d71bba1b92167cddb128604b4101812700ce03e446f421f8b2a087a166cae7099a133c2658a6710b2055456e42c9802a19f2163c3f507e21c4a15fc40d08ad05a6139816885733a1c26442b79976075a05ac0b50a6611a42ef84390be622ac238427f8a5e094471d8ccc8327086c161836e82470ecc29c866d19520c940918af08303064c0c0899b042a09fc402418184fe20140c08a170b0e284c2aa8d8b141e147462e84cd13e109fe2678a1283030604508827f0ad6362c5078013056e2f3c33542b783022efc0ad82b71a8a080c15c8a13099a019c4f842b983c2201215bc2c311d215ac6c58a0f056b336c009427f89b2284a0dec5cf0ef5064e00a887e830306046c58a0e830309fc2428d9111d2060426d8a170a5e284c26b88051d7225240de82c51afd060600a887f0302285400c81931b16283c70f8b1911d1064e509815b18b2064a0c0ca130302064e2658a0e8303161450b8d61133614dc00a887f090a1cd470f84b3100a23a40c3821b192217742ea8d6d02b6057c62c8a0e82db06040b68020807f044c2a28192807300e401f41938226064c34f84b31d760e840ca805e85570ca4009429386a6150c5784283811e2292071c62101c5011628f8045172e06341e680878a12021a140c00718a509fe2a28cc70326138a138cc93094200e4138427d8d7a10f450d427b8a2e08b42be82de84db1bac16f4265886a02a46f883ce810f144c28b808681df109c0774261803e0082077c3b50709027e3b480ee812b02fc2a38121012a027c010861106960faa12ec22d1915081e1d184ec82df05bc1c841918322081a129c01b045a0634738424982ca05cc2e58afa826b15e409a416382c60cda05cc0b90d5909162ca8c5a848719cc2008403112d05e62a48d5d0ee105c60bc817112cd09060eb86b70dc901f6193807c847f31442ed83b0846318ec3218c510b9e15c420b82e082d712440b5422984ee1a1205cc3b70171089e5948b6a844b155c64482eb0aaa0e7c63384588447005436841ef84d607ba110c31d0d55029605283f708061e5a03ec81900f9087e15a865481e33164071c22105f2088c15d8221043e044c2a484a1094a3a8c51b85130a2a141c1c084e101c603c4367871f06be084c1a640f185763a7425085150a2603c451b40e382023a7c36780c101c5088e11082f9043e0f9a078c277012a02ec1a1810b01e1088611085d7044220a419283390d59088610f8679022615241688dc708a6017a10fc3c10226150446d858904b908260c9871883ff0ecc192845d013b0ce4192809c83b307dc2508eb11ce609820e2c2111a1d058e1fe81628383151c28c83eb04ae00120d8cae30d3613b20d7c425083d06b65598ac315c21ae453141838612060a059c0b31c69060e0a5896e82f3100c73a417188021d020b7c39906c104d662f8a8681cf2ae456b83f1153102ce059840307ee1be2059c6fd07f620d2052caa907f61eaa01fc0331d39005600a8cdb002a08c40524015807e0ae400a80a50f1a)))) (q (q (ReplayFast.packedGroup 6 0x1cda052c0a507ee37ca052c3130bcd020603e80810d061b7c199880107720edc0b680e080fb029403e8129023a091c6d3832d0a92133c6cc80b2814b0474052407d8252132c0528123025604dc1fd84d100fa293a09bc4d100fa1df2095c4cb02460294094831102560fec3c0412b8996048c052812906221d8a094c549023a1b3a091c0e307f6060208dc1d70109046600a8092822b108c02f854d03e613ba041c0e701061d0c3a280bd099e1bba088c1430aa62e4c0d5811f19cd043e00a828c81cf020c073874282173354045803d02b622f2074c0070a95039e07380f70dde133c3a240e78e8e1ce407884d502ea1bba071c76b01c60396265801681c7133c26686f301ee1d7a070c47301e1031e113866d018e048a03ac075084103661178e9e81933164071401f84ee097200dc01b003d031e19681fe818b0ef409540a793ca029a02cc017056a005c00980bd0fa5005e2238017042a267a00bc01705ba014c0168a2c80a716346e94017802e267c66d8052802f005c154894c80a71af400b894d145a1494003854b018e18f431d82bd0c1e314469880f900a6164c50f8a2b0d7a093c0318a1b04fa105426186ca80a7005c4a680c7057a34c407c86bd0a4a001c2a5863d0c1e0ab42ac824f00a6018c3248a1f1436312c50040178192031432c86bd058a005c4cf80590ba616dc0ad80d90bba179431b81b90b6a368206cc0590ba616dc0ad8017133e1af4162852f018a087406c4059802e267c35e82c5049a0314147832b18a2176c07081811a92344c50f876705120162070c017133e32ac06240178d7a005c2ea80df8be2035e4a1806d1bb5005e062801701be1d9c35e8d0b196a1b1c0458a01086a2cec0c084410d22286a00bc6bd049a0a3c32786570baa17942e78603189a250c0ad801701ad037e35e8d0b0872251c50f8d491c2a060206cc251030e0a1a062c6bd145a14941478285000e152c31e85e509e6056c06c899f088e16542da81b90c6e0af406240d98d7a28b4292828f050a001c2a586430b9e18f42f284f302b60b0465389430572035e0dc820318ea2022064c0151105014e02980c7088d014e35e82c1129a0af435e822b000e14942a586430b9e111c15782a10546040421881c9145613344f9805518ee0e5c357859100a62d7a063c6bd055a156417480c7143e2dd41098475049d031e21c83f704fa2ecc0c040c584e60bca061c4d90b7102f60ba8de88127024c33e84cb099a22c407b888e815f1ac400940938d2a1f2a043c3b304d902160c7894b0126261404280868127252c05780e302ea024a057c94b0d1e003c41486d502e202f406c40938fca133c4c1408797a61d02042c2271c2a009c1fa89708107132c3a2407580c6218a038c68d14810116038811d008a01d2038c08501060114038871b023a38f2038c70d044e01c2042c67d1892113a041c083023a1c4a041c8a7008b385402240758e1e0b1c388407189a21c52022c0450e35019633e84d9117d018e03180650b2601a2032c06506f201c4263814280e3018c03440658a06140457c406380c601546a8406386f21a6c0ee8c8c809b0d4c2a183ef1aaa05442878513021d012e07b82ea808b19f4376867d09961c5439a817501c61c2a01dc437057601540948274805f04d4073402b85820a02013c027104e2a1c6c184cd01ee28fa014c2c31a89009e2678a86804707d40a2400181060004011835f060602bc603802f009203945f88085007606040138b3d018d009e000802306be0c0c0578c07005e01240728bf1010a0604014803b0056309c1f0802716aa0cec575842902160e4a015c00100460d7c18180af180e00bc02480e517e202140148c23184a00ec5f4802b08c2167c2078c0500ca012a013c00100460d7c181839f06b62c8422c4023984a00040148c2300762fa40158c1f004e0bf41c583c5062e17e42fd840d0b3630a400c840b080e117c1ea8044800300a4611802318420d14300859b0002117c0158086800302bc60380c517c6046c612800116ee2de4035807117b6306c1768cd28097042c5f14023810602bc603800118422ddc5bc8ce919a60f5c613846b018a25dc5f1400198422fc41ed800100762fa45f880750052308c61082ff015e301c02585b306c6169c1b983750126309c2078c0502162f8c0118063009a160c60d81d3027a06ec64e8c18812730840148c2317e2000402585b306c60dcc2068d0d012602bc6038b13183200ec5f480750192301414880c3183a04dc6ad40c9815e301c08586b517c6018c60d40c39626306401d8be900ea00ac07d8291051e30741008622812730840148c2305fe000402585b306c60dd42618c2a80ff0a74739404b97e200ec5f4802b1cf100065f88c25071200ec5f480750052308c61082ff00560e341c58be3183e34740388c1b03c6079460c8c1507b600040a0800a805300ec0628be3010600a4061804b183e0e3c1af80de8097030c03f8c0500762fa403b802b012616ac0258b3701f9030e0618c2718420f5c01d8be900fe301403b80c517c600ac0648c1f01ae0e3c612846108861034614837f01d212d43ca8e43154d030e01d8be9018a2f8c070838f183e0f14013838900fe301403b802b012616bc2ce80c3063103863458c1f073600ec5f4807f180a01dc01580930b56012c1c1840d01f9) (q (ReplayFast.packedGroup 6 0x7640048d74809f01c4019c04f102200cc39a8213040e0ab40d8404f8a2a3642019c04f00fe1474758822b0ab209c42438513055a3664109817503da00cc13080c1199101fe02788111d62085439a80bd1b3213a41098d9102ea0d742898507090e088c15681e703da31bc0e3803307de0b642c5404f9b2201fc2438eb1009e1aca03fcdd3102202a415685630b1a1ba427388070a2608540c28eb1023a28dc0ba81e700fe036417c86ce81530ab428a8485102206c2015c4d90055029629580c280eb018c03a814716560ddc6398d02812f155c215815505760e0404b409d979a0272051c0a50db62abc07b80a31071029652684cd156d028e2678ab6814338a405089c1023a39440248d8e814336344de89bf017a1fc204fca190b0e045204ec263013a161c0bd809f0daa0cb417c84c501d5027e6248800813b14d40d98541005a141c6f6837c8137047403e8263013a026c0748527000e21ac0508ad50806027a050c00704c6026c04e8c81002221ac1048670813f1ee436f8a34813b026c008800701d2149c435809d04d606d204ec0ed002d026e00380e90a4e21ac2a48a0902c612fc05f835305ce2bb41dd8d35096102663fa81fb1081021e5fd804680e313a4106815680cb29442668ac080c313444d5404982ea0322023c049159628740308227158a17840234061823a01245658a81157e01843d281fd07e22a8a030c04915962a041fa8e15154501260248847099e2b22024c7ad158a03dc3d682eb1589011e2688a568083011c3dd84cb099a01043da404782fa1c12020c0f70efd00e62d88942806f018c3314035811e009a010c04503ae020a00ec11b012500166a682bb003632fc00280ab011600845e6801100722dd401680e3134628ec51288f103262212002ccbf003600441d985570a0a2bc400e8005031221141f482250c720bba010c0210ab603fa010c66d197e10d459d8011076614e45788303013615fc15d804104ca006c28f8021006e00d45de827500e2316406340418426353408682bb03da026c02181e900820044024801b179a32fc2c6810f0ab6056c5c580a90136008405580f90a3e011c14f87c7032e357a023c02d037208d400486e10f8e011c61c404999f21062020c4350a3e0acc61781068037010400d803880872cb40f640418576006c5ba8e15008219b41968015197e00441d98ca9179a022c01688b713c61ed44958ad103262b92020ce150c8a05ac008802c806f008435282a6803732fc00885550ab219142ab855d11ee0a6400282d5014214141d985110a1a1c841498e6b03890046008801b02ca021a00dccbf0022006c01b80398b2a106201bc2730071006e00d8011013a01942a383b30a3e010402181a5006e060c2ad855f1166238a01bc0410022027c0d280490ab2156c01b800709d60b6c4684049886a151c032809d0022092428f8b2b160a093a021c0410036004404e80650a8e0ecc28f8043093e060a021ccbf1aca04ea020c011013a0ecc21a830f0a3e151c0328cbf0072052c00d81830d9100e65da81be806f2ea40d481de803700440b9801b0a3e151c00883b3029602e41d980650a3e006c5c885470022027419e843507a2026c01a401b802232fc00d83b3006e155c2868547176a06fc25b825504b218fa01bc55d0a1a151c1d983d1108a06fc0cd84b6803715741d9835506ae0f2c1d980110aba0c3c04e833d0086017c0f981f91919004665f8bcd002219b418e83b30dd6353404d8021031a0ecc008866d003633141a7835f0161006e008866d00ca151c1d9801b04d20fac1a7835f0d3606da00dc0110cda0ecc375831d1a9a026c010803707c6006c01c8267008206ac1b440418766004401b86451a9a19b418e86eb0136008428f85470d1605dc5de8c748073095c0c882d6806f00dc008806519a2021c0a982111a2900de01b80110c8a01942a383b30a3e14342ab855d07960a6400282cb00be0d3c1f281c10af601846874037802200dc28685a4806f00441d9851f1416021a008c01105760102008c01105760ecc28f8547007200dc1ca809d00ca33442478bbd1bf100e601b83b300222aac15d80b2802300dc1d983cf013a019415d80110092156401c80a48093151c28f809919a100de05180650092334415d809d018a00dc032804919a2028c246890c818b010424740a380ca012401b85470a3e0312024c03700920ecc2ae83ca80930aec032854707660fac6648303073e0d6c02482250086079c0fc805e8093226c6684037813a01942a383b30a3e030433680370092028c184833d00422ef413a40a38aae028c18286128167156405240a3837e2c5c002409d814605d405980c1013a1292059c065014633440e185c8814714346c8409f8a8e027c2ad8ca4813f10d413c80650a8e147c04f830919a22cec1d9857d0576026c5c08619004205345de815304ce079c2e181f3021a191a032c0a300ca08b405486c8814b084c024834c81472d24032c0a3045a08bc010831d0642144404e824e808f0b340238db300c9028e116822b057600e204fc8f70ac62f0a040c045056e020a03ec0810c6201f2040c081026a028c0a785491b8e133404f83291ba22dbc1b0848702de2f643e240a38102132c09a408180fa028c04080a51be631e405940a587ee060463583f7030231e405240b381ca) (ReplayFast.packedGroup 6 0x18dc2db80b503aa002c42982bb00a9010e56880011566024432b85cf05c604b4157804300160156559881d01f21ddc21a8cc0808715ac08280ef0eed000600a839d05ba15ac07a82c3125608ac2ac843b0002397201ccad113c622dc21b80f90072262c1578105020202e400580bf05c2080c05e885300aa019c1cb80430b220e4a05fc5f10bde183c6288412817b074c1ce403993c600e41688b1503c2214a05cc45f087210fc5fb8bb3156500e601c8be0816b262c2ea81d70856022c07c8a6f073902be00a88b681330cd4356408d89a21e4a043c76f00e2021c046876500262722046c0ab1399021e3b789cd00921fcc26789ca810b1524041c09d015d01d65c980a28003000403a40738002076a035c0010ca90196000868680c30004544405f80023ada02ec0011d21016e0008d4a80b32c8c04240478002087a01dc0010b2d002e008803b1c2a00ec088803b1702002c4e289d1008e0fe43a8400b80b2002c01d801500e222a202cc05900a600ea02cc00b09a600543e4400b8016011e5e9803a80170164269808300be117c030803b008e086c161800b0326016c21a808b16760172023c04700c9017e02f804700ca01ac21a805f00c2020c01d821b058601cc2c780bf016a32d40458b3d00b901ce060803a80d7017c023803b010e01c4035807314f5021e023806100162472039c03b0b1e10c40418061017e1b1a032c06b0075017e269805980ca00ec66d805f00b22a7c030856b01060b7448e817f043614cc2ee85df0baa17cc65a80dd05c50166030805f05ba01cc15d80590106011c043843507f224445508193011613445238055169d021e030800b120a0fc4488407380be018416e803b10820264032807301b6336c3ec40659c2a00ea02fc03b00be01945ca883280cb018402f80470fb20b0c10d803b0b1e10c405a808280bf0164000803b0b1e10c4030823700be019468484cb01710196529805f80c2017c03240838076021c04686fb00761e8c05e815f12f61b1404140bd817a00ea046c08d0eea03dc3cf84cb0f45002e16180c3018a1e0c00585f10c9e0b8c2318d0a80171754098800a811b13343d1400b996a02346b6802502b60b0c297821b19860fc4171813f0be6177c5a0800b075a17d424a84810f3e31643d040c58586064c66585f30bbe034c5a040c38586009c3ce8d9d0d8d03060388aba80c3021c01d405f857600ec2c78431059e017c4bc405980e200ea023ccdb007700ec06180ab008d00ee67480c3005a018426780610182031c062803b12f203dc02c403b818a0304061809b0c7a175406785b703ae056c045803d01e200ea067c0c5002a030403088a901ee38fa063c00101820184147855904563a4426580591cba005403a40c589960182060c00101823adc3f140c199d21fd4061806d800e238404d86430b9e01b2030c0c100c2030c04d86430b9e33a44ea897d108608144a140c180023adc030c0c51582018421a80c519d2393400a805113aa02e615d897d059e19f2028c00100aa042400a85591d2208ac03a8b0500a20c840604061800201845978a89018a030c04d863d0c16175430f800701722b0400a80c7045619f403a8a7d0432042a063c0c3010a0ff44b240b9818a3712030c0c500c2005406340618576030c04d863d0baa16dc0eb815b011600f467480c3017201844e940b9813618f42f285d5000e149416080b90ac608c2063c0c50186001c67488a910e6049c44640c58096030a01dc0c300322b04435855109e618f4045815b0bca00ec71c40c3818629542668ac6818708cc56180f7054903060008bf500aa3a442ac8437067e1a9436c8075072502fe16185d30baa31442f88d0b17de0b8a05ec0710f3d02ce32185cf01ad01b6036894280d701c448f405f800233ba02ec07115410166266881512ae00cc528402384360b0c2948cc308c609fa000c561002213fc27d8023098e00041a8805d096d0006011851b174e006426382cd00b2000402ec1a115fa01ac5d14059895612a45cf83a11755008e0cf84ff09f6016401184b706a2017a02cc4fb013e146c02e82cd033e06ac05980bd00d62bd425584a900b2131a05ecb7f095612a45dc8bc903ea0e8427240b3961a01ac5e2405d85ca01f2011c4ff09f60174011405996060e845884017887a02fa008c01707be004200bc0b3002e01642658a3080b302f410a801100e2005c02c807989960b2202cc0c100b202f40088071195a005c26b84cb11de01e44d0405980b228e405980e48183336c00840bf8756199a05ec01100e2111a03cc2c3043614ac23d8bb7179e193c328865702c2057424c85d50c6a177c2f685cf095e32d403c8b4105c60c0406783dd001502ce038801080b32fec008c11d002202cc12680588167044c059401181660d1c2658a2300220ff45024011822600441fb81808173238409682c1048102ce12f853b1076203a02cc4e100b102c60558bfb152102ae270811280ff047403f40a985760e7203fc53f00fa14d429f807f0eee132c017407f8a7e14d46e386cf0a7a14fc50c850719261894659407192d216345ab81a518d9013e019821509d2084c0ba807103ee088c0094009809e00cc758811d0012116c02e81d109d1002605e81750066002410a84e9042607dc111800505e100260ba82bb00663ac42748213069a))) (q (q (ReplayFast.packedGroup 6 0xa00bc0030106003e26580008007000c041800e8007007c014802f00ce000c0318017001e10cc0328077004a015436c805b00a219f40ad85ff0091000e00b801f004a015401480390582000a017c4d10001005e00780830041003e00f802500aa00a4007800b002e0084011842900c600e41608013185a0aac5b7862100fa0e5c244815b006214ac39f88eb087215cc32785d50b6e0b2200bc00f0016009402a801f005210ac15d809700f2018c01c82cf0591003e00f8029081a047403b803f00960eac0128055001e008403c83ff005e010472e8bf506da32241c38c9b15da16f46de8048801f0b2400b8eb1003e00a408e803f00960eac01280550066013c004803905820ffc0098041146e02ec007806900fa013401740698a563794697864e802f007c014811d007e012c01280550046005433e8069002630b401c8b6f00fa0b0410e84790a56005a001c2d105910006001800080ff000c70e40418006010203ec003059901e6001843a80ef000c6dd407380062912036c00311fd01ae001889280cf000c5344061800626d202ec00314bd015600189e88097000c54c4049800624ba01fc00315ad00f600187fe8077000c53640398006264a01bc00312bd00b600187ea8057000c3e7402980062ba2012c21500060e74001801f0b2a004c30e837c8047000c1be402180060e7200fc01f013a01fc04f401f8006007c00084d310b6052421d401f80e62044034401991d6002a003c3b50015000e0088003000e006c03e4007800e20340014007810a000e001804b0031000e00180070496391400c40078032012c003801f00060ff41f98011006e18c4552401f8cfe00b2003c0110032085400c8e450032012400189bd000e00dc0a74007804e000c00c80491212001c0558003003201245498023030e0b0c29285491d66056c09885bb031600a200cc0070226026c31e85d50032056c00f823d0116009403e401f813618f42ea801902b6007c00385b7023a1524200806901cd006600c80c90021007e055801f1c5620c200fc09b003e133c67480a10166017c4b5401f9bfa047400c80ab0a9220b467480a100d230b43f0802b105500667118019005a006400f82170562082c01d4019803e05a400f802100720a6c00c40398042007c01c8003007a1f9c26a829b12b500f6010801f015601b414d81248043000c0558039000e0084047809b0c86173c31e85d50dfe1edc3a187df0b6e07844a1403980ba007a010c401013618f42ea801f002a00e402e8020807318c400fc0030a9200e41f9840107fa2a943d3801f105d00e6001803d07fa248c01c89d8807b000c20083fd0cfe1e9a00cc00303d5001e08e8015000e19fc1214007802a024c201804507ee0ff405580150006152417a88950026007c016400389a2018402a8007007a000c15d8005007e085400c89b7135226c4435863b18a2019c5ba89ad087e15bc4d940678aae26cc00584410add01860018bcd000d01560038003179a00f46828055003221ac32185cf007a132c06b895c80ab001c0018559055a2dd40038003000a00f42658a4f07ee2972003c113002a0154030815b099619f4003809b0c7a13d41e284b880c3132c01e8dd680ab004400180551c8a00f4268817880b709d40e48bf50642026202ac213033900f603c8113013618f430f80070006015401e815b17ea0c540f84055800601e4089809b0c7a022c06a84b8800733a400140478516002a001c0030226026c05584d319c2132c42e80b30fd1000e24880028087093402b81668073093416e802c80530b741268a930052080c1114037845204cc0168011003f007c04a402582420042000c00119d2278a000c0af008600dc572800100ba00e2000c39d0086156401b8ae5004a01840004025806e2b94559852d004a02b42b9864f0cae175430785cf05c60b84096820305a606b2021c037004a0b74572898b01ea08740218ab3015a14b468885730406193c2ea85e50b6e39040ad81b903aa31d44294043806e0474572805516f900de21d805b15c205247054025873a009402389e30aae0aec035858715ca018402a4025804a2b942c380a900d500965598043004a00dc4c540258a5a011c4f18015116e0a3c160821d004a15cc32786570bca173c14a82e3025a02d2012c015116e087402389e3058214b4215840d0872019c2ea85e5047608e4720829500ee00940a080f901fa107c2e083a70b3218d42418ae080cf011c06f89e280872acc02389e3002a22dc56880010086024421f892b0c9e086c06d85d50bca04b465a808b17ba262c05a8294806f1094032803680ab10ec00280391316015400082d1116e09bc05387b48073000456880b900d200e417185f10bde10ec3078c5100c639742b9800b06da104201cc05515a204bc3da826f025a000416e843b00722ec202acad11256019c4c580b900aa036c09787b480cf00540008ad1116e019c21e81031a8e17fc327865702b607842f281bd10a5019e45b83d500020b74005862b08560eec21c841f007210ea02ac92b197e2a4406683d500022b4414780b9199a036c3278651025a175430785df002a22dc5a08cb501f6022c6678bdd0015010e0008ad11566024432b85cf0086332c3da404395a2000455980910cae173c32785e50baa09bc45b82e105c604b4021898b17c2) (ReplayFast.packedGroup 5 0x1841fa8914801b00b4006401f8022006c00e8005004e0114049801f07fe225200fc027008a0fe4049401d80a60184010400180920002007ccb50ba631440168de2800f001402083f5009d0016002803101a100160d38019001e00440118029003a0fe400e8011004a001422f82bf0096009c0458435000e15f4018805b002a020402a80370372142c283801f005e056416f40298022001400e845f004a0afc02586410062016c03480f30d6200fc02780630146010c01380288087032c097802f182630342558c08804b007401f8c0f0022008e0798042803b0074032800f1bed00760078005003a37dc0048db6803b003c6fb81191bee00fc11b801d004a008c2208c1100de310a012cdf7008e012c07c808b0049007600282bf087208dc011852d0ae6193c2ea804d0039010e358804309a2017a012cc0f004900b626b805c801f003c21a83cd0a120162007c00f086a045c016402f834600ba00fc1a9005d003e2ad850500a9002e017801f001e12443ed40018016000202bc0311ba61be2021c04300ae2402034c39f086a001405b8625076e0f2a021cce90085019e674807a80cb33a40cc406399d2073202bcce900ad0006691800080c303fc000405f99d21d2202ec1cf0001016e2c0800080b3335c0004055994a0002029c58f0001014667489da809f33a4043404199d2028201fcce905a900f66748754807733a43a9403999d21bc201bc00101fe047a01ac001172a01d2019c3df000100c62c68000805f1834000402d96ba0002013cbd30001008e000807115a6134c029884e80430444000401f84f2000200dce150001006666d8000802f00d4049401387f20fd4013400f80a60002004c0710003005c0004003875214b427c40018006008c001800100f2002400c8a370025000610a8003003e000402880368003000c0d3800100a200ea000c003001e0004126803f00f1003e001805100e50006001800100a2047402e4001801e0004028806d04de0ffc020400f801e01e400d82c100a2018200dc3ab00d201f424281950ef2004a007c05100d9000e0078003006209146494003809e008400d800301ee069c03f402181ee00bc01e401b81ee00cc017802c800700c401c8003094a01f40ad80a4800b385400d80050041006e00d8e150025006e70a80f30036008a028c4cd000500ce00f80210066017a027c01500010136045804b800e012c1e6400b8856002a025c427001501262ab800a807f01c40274039834e30b2018c1a7055500ae0588a928003000c26784cd099600ac03580f7000100be26780028027069c0094029811a1dca012c0590125007e019800f801e)) (q (ReplayFast.packedGroup 3 0x1e0028a8c8007001454b4001802200140038023034e00c400f80610002013c00c800d14f20ffc5568e4501110006003847b003e008c10d802700020fd41d483f10026000c01285d3007635c47228038802700c403081a7004e00843d74001800a00c403080070046069c013801f00021e3c010801280030014020847b005a00345e7802502be0ebc00086f6804b00b42fa8cb6803300c403081a7004e1e6c027802d179e057c02b4007804600c40048019004e007c03080050436069c00387870f6e00f4033879307e208fc3d385ef09b9001e0028007001a00ac1fa8ab48047002c002801900122424013872d0062) (ReplayFast.packedGroup 2 0xcc00980150022007400081a70006001400740038002000c56a803507ea18c43dc400180020fc4019801b0026028a000c001002a007a000c009046e00040058033000d002e11b8001099600cc006400580120144566801f000a002a007c0270f51002e007800a802700540004005800a005a006c0051529))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23278 : (runProg 6 (evenMask 217) (s23278,get4 s23278 0) p23278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h36 h44 h46 h54 h64 h69 h78 h79 h84 h104 h108 h116 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s23278 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5247 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1175 71),(R Z5666 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2258 44),Z7262,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3647⟩,⟨⟨(R u65 Z418 65),(R Z5356 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1434 84),Z5767,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z2521 57),(R Z4322 u36 36)⟩,⟨⟨(R u78 Z631 78),Z5463,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1674 1),Z5996,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2952 121),Z4779⟩,⟨⟨Z909,Z5566,Z909,Z909⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6432 u104 104),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3260,Z4859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5267,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 Z1254 57),(R Z5688 u36 36),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2345,(R Z7590 u28 28),Z2345,Z2345⟩,Z3787⟩,⟨⟨(R u78 Z478 78),Z5384,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1495,Z5790,Z1495,Z1495⟩,(R (R Z2608 u116 116) u118 118),Z4462⟩,⟨⟨(R u78 Z699 78),Z5487,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1743,(R Z6084 u104 104),Z1743,Z1743⟩,(R u126 (R u121 Z2998 121) 126),Z4800⟩,⟨⟨(R u84 Z1002 84),(R (R Z5594 u36 36) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2022 71),(R Z6548 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3333,Z4878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5285,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1328,Z5711,Z1328,Z1328⟩,⟨Z2413,Z7779,Z2413,Z2413⟩,Z3861⟩,⟨⟨Z535,(R Z5419 u36 36),Z535,Z535⟩,⟨Z1557,(R Z5824 u117 117),Z1557,Z1557⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z4554⟩,⟨⟨(R u1 Z817 1),Z5515,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z6216 u104 104),Z1763,Z1763⟩,(R u121 Z3057 121),Z4819⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5615,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2128 121),Z6664,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445,Z5193⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5320,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1389,(R Z5739 u117 117),Z1389,Z1389⟩,(R u44 Z2459 44),Z4010⟩,⟨⟨(R u44 Z564 44),(R Z5439 u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5858 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2859 120),Z4670⟩,⟨⟨Z884,Z5541,Z884,Z884⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6312 u28 28),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u126 Z3200 126),(R Z4839 u36 36)⟩,⟨⟨(R u54 Z1089 54),(R Z5639 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2226,Z6866,Z2226,Z2226⟩,Z3579,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5252 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 Z1212 120),(R Z5671 u36 36),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z7414,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3707⟩,⟨⟨Z436,Z5363,Z436,Z436⟩,⟨Z1439,Z5772,Z1439,Z1439⟩,(R u121 Z2542 121),Z4346⟩,⟨⟨(R u78 Z679 78),Z5467,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1695 65),(R Z6012 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2956 121),Z4786⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5573 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1924,Z6460,Z1924,Z1924⟩,(R u126 Z3293 126),Z4863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5271,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1271 121),(R Z5693 u36 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2382 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3805⟩,⟨⟨(R u78 Z484 78),Z5391,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 Z1530 126),(R Z5798 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2620,(R Z4478 u36 36)⟩,⟨⟨(R u78 Z703 78),(R Z5495 u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1750,Z6116,Z1750,Z1750⟩,(R u57 Z3022 57),Z4804⟩,⟨⟨(R u84 Z1010 84),Z5599,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2086 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3378,Z4884⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5292,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1339,Z5718,Z1339,Z1339⟩,Z2430,Z3875⟩,⟨⟨(R Z544 u79 79),Z5423,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1583,(R Z5834 u117 117),Z1583,Z1583⟩,(R Z2745 u61 61),Z4582⟩,⟨⟨(R u65 Z843 65),(R Z5523 u36 36),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),Z6244,(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,Z3071,Z4825⟩,⟨⟨Z1054,Z5619,Z1054,Z1054⟩,⟨Z2171,(R Z6686 u104 104),Z2171,Z2171⟩,Z3503,Z5200⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5330,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1393,(R Z5748 u117 117),Z1393,Z1393⟩,(R (R Z2478 u46 46) u64 64),Z4046⟩,⟨⟨Z583,(R Z5445 u36 36),Z583,Z583⟩,⟨Z1638,(R Z5871 u117 117),Z1638,Z1638⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z4718 u117 117)⟩,⟨⟨(R u84 Z894 84),Z5545,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6340,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u126 (R Z3210 u118 118) 126),(R Z4844 u36 36)⟩,⟨⟨(R Z1126 u118 118),(R Z5648 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2238 u108 108),(R Z7097 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3595,(R Z5231 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5257 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1219 84),(R Z5675 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7458,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R Z461 u14 14),(R Z5369 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1461,Z5777,Z1461,Z1461⟩,Z2560,Z4382⟩,⟨⟨(R u78 Z685 78),Z5473,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1703 65),Z6026,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2960 121),Z4790⟩,⟨⟨(R u84 Z948 84),Z5579,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6484,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 Z3303 126),Z4869⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5276,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),(R (R Z5698 u36 36) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7643 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3830⟩,⟨⟨Z493,Z5397,Z493,Z493⟩,⟨(R u126 Z1539 126),(R Z5803 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2660 u116 116),(R (R Z4498 u36 36) u117 117)⟩,⟨⟨(R u8 Z778 8),(R Z5505 u117 117),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1754,Z6172,Z1754,Z1754⟩,(R u57 Z3033 57),Z4811⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5603,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2097 57),(R Z6584 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3422,Z4889⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5299 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1363 u28 28),Z5726,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2439,Z3883⟩,⟨⟨Z548,Z5429,Z548,Z548⟩,⟨Z1597,Z5841,Z1597,Z1597⟩,(R u62 (R u54 Z2789 54) 62),Z4598⟩,⟨⟨(R u65 Z851 65),(R (R Z5528 u36 36) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z6260,Z1797,Z1797⟩,(R Z3120 u108 108),Z4830⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z5625,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2187,Z6755,Z2187,Z2187⟩,Z3521,Z5208⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5343,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1424,Z5755,Z1424,Z1424⟩,(R Z2503 u108 108),(R Z4266 u36 36)⟩,⟨⟨(R Z595 u108 108),(R Z5452 u36 36),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1652,Z5972,Z1652,Z1652⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z4771⟩,⟨⟨(R u84 Z901 84),Z5552,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,Z6368,Z1888,Z1888⟩,(R (R Z3233 u61 61) u64 64),Z4849⟩,⟨⟨(R u71 Z1161 71),(R Z5654 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2243 44),(R Z7217 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3615,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,(R Z5680 u36 36),Z1235,Z1235⟩,⟨Z2332,(R Z7568 u28 28),Z2332,Z2332⟩,Z3757⟩,⟨⟨(R u78 Z472 78),Z5376,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5784 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u54 Z2573 54),Z4414⟩,⟨⟨(R u78 Z692 78),Z5479,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1738 u36 36),Z6060,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2964 121),(R Z4795 u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z5588 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2016 71),(R Z6516 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319,Z4874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5280,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5704 u36 36) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z7740 u28 28),Z2401,Z2401⟩,Z3854⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5407,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5812 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R Z2664 u116 116),Z4518⟩,⟨⟨Z803,Z5511,Z803,Z803⟩,⟨Z1758,Z6192,Z1758,Z1758⟩,(R u121 Z3047 121),Z4815⟩,⟨⟨Z1023,Z5608,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6634 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428,Z4897⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5305,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,Z5732,Z1375,Z1375⟩,(R Z2451 u79 79),Z3986⟩,⟨⟨(R u44 Z555 44),Z5434,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1604 u79 79),(R Z5849 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,Z2836,Z4618⟩,⟨⟨Z859,Z5535,Z859,Z859⟩,⟨Z1813,Z6284,Z1813,Z1813⟩,(R u126 (R u121 Z3157 121) 126),(R Z4834 u117 117)⟩,⟨⟨(R u54 Z1080 54),Z5632,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u44 Z2196 44),Z6790,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3569,Z5214⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5348 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1429 84),Z5760,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2507,Z4286⟩,⟨⟨Z599,Z5457,Z599,Z599⟩,⟨Z1658,Z5984,Z1658,Z1658⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4775⟩,⟨⟨(R u84 Z905 84),Z5560,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,(R Z6412 u28 28),Z1899,Z1899⟩,Z3247,Z4853⟩,⟨⟨(R u71 Z1169 71),(R Z5662 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2249 44),(R Z7248 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3635,Z5241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5248 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R Z5667 u36 36),Z1182,Z1182⟩,⟨(R u44 Z2261 44),(R Z7263 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3663⟩,⟨⟨(R u65 Z422 65),(R Z5357 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),Z5768,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2524 57),Z4326⟩,⟨⟨(R u78 Z632 78),Z5464,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2953 121),(R Z4780 u117 117)⟩,⟨⟨Z910,(R Z5568 u117 117),Z910,Z910⟩,⟨(R (R Z1921 u69 69) u117 117),Z6440,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3261,Z4860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1265 121),(R (R Z5689 u36 36) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2346,(R Z7591 u28 28),Z2346,Z2346⟩,Z3795⟩,⟨⟨(R u78 Z479 78),(R Z5386 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1496,Z5795,Z1496,Z1496⟩,(R Z2611 u118 118),Z4466⟩,⟨⟨(R u78 Z700 78),Z5488,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1744,Z6092,Z1744,Z1744⟩,Z3018,(R Z4801 u36 36)⟩,⟨⟨(R u84 Z1004 84),(R Z5596 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2023 71),(R (R Z6550 u28 28) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339,(R Z4879 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5288 u117 117),Z141,Z141⟩,⟨Z1336,(R Z5713 u117 117),Z1336,Z1336⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7788 u104 104),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3864⟩,⟨⟨(R Z540 u79 79),Z5420,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1560,Z5826,Z1560,Z1560⟩,(R u54 Z2722 54),Z4562⟩,⟨⟨(R u1 Z823 1),(R Z5517 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,(R u121 Z3058 121),Z4820⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5616,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u44 Z2140 44),(R Z6680 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3491,(R Z5196 u36 36)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5323 u117 117),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1390,Z5741,Z1390,Z1390⟩,(R u44 Z2461 44),Z4014⟩,⟨⟨Z573,Z5441,Z573,Z573⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5859 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 Z2860 120),Z4674⟩,⟨⟨(R Z887 u20 20),Z5542,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6316,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u126 Z3202 126),(R Z4840 u36 36)⟩,⟨⟨Z1105,Z5641,Z1105,Z1105⟩,⟨Z2233,(R Z6961 u28 28),Z2233,Z2233⟩,Z3589,Z5227⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5253 u36 36),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1213 84),(R Z5672 u36 36),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z7444 u28 28),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,Z3708⟩,⟨⟨Z440,Z5364,Z440,Z440⟩,⟨(R u84 Z1440 84),Z5773,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 Z2547 121),Z4362⟩,⟨⟨(R u78 Z680 78),(R Z5469 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1698 65),Z6020,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2957 121),(R Z4787 u36 36)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5575,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1925,Z6468,Z1925,Z1925⟩,(R u126 Z3294 126),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5272,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1274 121),(R (R Z5694 u36 36) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7596 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3806⟩,⟨⟨(R u78 Z485 78),(R Z5393 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u126 Z1533 126),Z5800,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2623,(R Z4486 u36 36)⟩,⟨⟨(R u78 Z704 78),Z5497,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1751,Z6128,Z1751,Z1751⟩,(R u57 Z3029 57),Z4806⟩,⟨⟨(R u84 Z1013 84),Z5600,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2089 57),(R Z6566 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412,(R Z4885 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5294 u117 117),Z247,Z247⟩,⟨Z1340,Z5719,Z1340,Z1340⟩,Z2432,Z3880⟩,⟨⟨(R Z545 u79 79),Z5424,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1584,Z5837,Z1584,Z1584⟩,(R u62 (R u54 Z2777 54) 62),Z4586⟩,⟨⟨(R u65 Z845 65),(R Z5525 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z6248,Z1793,Z1793⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4826 u36 36)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z5621 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2183 u108 108),(R Z6688 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3505,Z5201⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5336 u117 117),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1421,(R Z5749 u117 117),Z1421,Z1421⟩,Z2490,(R Z4206 u36 36)⟩,⟨⟨Z584,(R Z5447 u36 36),Z584,Z584⟩,⟨Z1640,Z5956,Z1640,Z1640⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4730⟩,⟨⟨Z895,(R Z5547 u117 117),Z895,Z895⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6356,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z3211,(R (R Z4845 u36 36) u117 117)⟩,⟨⟨(R Z1127 u118 118),(R Z5649 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2239 u108 108),(R Z7192 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3596,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5676 u36 36) u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7459 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3739⟩,⟨⟨(R Z462 u14 14),Z5371,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5778,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2564,Z4386⟩,⟨⟨(R u78 Z686 78),Z5474,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1704 65),Z6040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2961 121),Z4792⟩,⟨⟨(R u84 Z952 84),(R Z5582 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6496 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u126 (R u120 Z3304 120) 126),Z4870⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5277,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1280 121),(R Z5700 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),(R Z7688 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3833⟩,⟨⟨Z496,(R Z5399 u117 117),Z496,Z496⟩,⟨(R u126 Z1541 126),Z5805,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2661 u116 116),(R Z4506 u36 36)⟩,⟨⟨(R u78 Z796 78),Z5508,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1755,Z6176,Z1755,Z1755⟩,(R u57 Z3034 57),Z4812⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5604 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2112 121),Z6592,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3424,(R Z4890 u117 117)⟩⟩,⟨⟨⟨Z292,Z5301,Z292,Z292⟩,⟨(R Z1364 u28 28),(R Z5728 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2444,Z3884⟩,⟨⟨(R u44 Z550 44),(R Z5431 u36 36),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1600 u79 79),Z5842,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u62 (R u54 Z2790 54) 62),Z4602⟩,⟨⟨(R u65 Z853 65),(R Z5531 u36 36),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,Z6268,Z1799,Z1799⟩,(R (R Z3123 u108 108) u116 116),Z4831⟩,⟨⟨Z1076,Z5626,Z1076,Z1076⟩,⟨(R Z2188 u108 108),Z6761,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3563,(R Z5210 u36 36)⟩⟩,⟨⟨⟨Z387,Z5344,Z387,Z387⟩,⟨(R u84 Z1425 84),Z5756,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2504 u104 104),Z4270⟩,⟨⟨(R Z596 u108 108),(R Z5453 u36 36),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1654,Z5976,Z1654,Z1654⟩,(R u57 Z2940 57),(R Z4772 u36 36)⟩,⟨⟨(R u84 Z902 84),Z5553,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6404,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R (R Z3234 u61 61) u64 64),Z4850⟩,⟨⟨(R u71 Z1163 71),(R Z5657 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2245 44),Z7218,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3616,Z5238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R Z5681 u36 36),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z7578 u28 28),Z2336,Z2336⟩,Z3762⟩,⟨⟨(R u78 Z473 78),(R Z5378 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1484,(R Z5785 u117 117),Z1484,Z1484⟩,(R Z2584 u58 58),(R Z4422 u36 36)⟩,⟨⟨(R u78 Z693 78),Z5480,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1739,(R Z6064 u28 28),Z1739,Z1739⟩,(R u126 (R u121 Z2992 121) 126),Z4797⟩,⟨⟨(R u84 Z998 84),(R Z5589 u36 36),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2018 71),(R Z6534 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321,Z4875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5281 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5707 u36 36),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z7751 u28 28),Z2402,Z2402⟩,Z3858⟩,⟨⟨Z522,(R Z5413 u117 117),Z522,Z522⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5817,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2665,Z4530⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5512,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1760,(R Z6196 u28 28),Z1760,Z1760⟩,(R u121 Z3048 121),Z4816⟩,⟨⟨Z1030,Z5610,Z1030,Z1030⟩,⟨(R u121 Z2121 121),(R Z6636 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3430,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5308 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,Z5733,Z1381,Z1381⟩,(R Z2452 u79 79),Z3990⟩,⟨⟨Z557,Z5435,Z557,Z557⟩,⟨(R Z1605 u79 79),Z5852,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u120 Z2856 120),Z4646⟩,⟨⟨Z864,Z5536,Z864,Z864⟩,⟨Z1814,Z6296,Z1814,Z1814⟩,(R u126 Z3195 126),Z4836⟩,⟨⟨Z1082,Z5633,Z1082,Z1082⟩,⟨(R u44 Z2198 44),(R Z6808 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3572,Z5216⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5352 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1430,Z5762,Z1430,Z1430⟩,(R u57 Z2509 57),Z4290⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),Z5458,(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z5988,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2949 121),Z4776⟩,⟨⟨(R u84 Z906 84),Z5561,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,Z6416,Z1902,Z1902⟩,Z3257,Z4854⟩,⟨⟨(R u71 Z1171 71),(R Z5663 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2252 44),(R Z7254 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3637,Z5242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5249 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u8 Z1196 8),(R (R Z5668 u36 36) u117 117),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7322 u28 28),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3665⟩,⟨⟨(R u65 Z424 65),(R Z5361 u36 36),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1437 84),Z5769,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2535 121),Z4330⟩,⟨⟨(R u78 Z635 78),Z5465,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),Z6004,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2954 121),Z4782⟩,⟨⟨Z915,Z5570,Z915,Z915⟩,⟨(R (R Z1922 u69 69) u117 117),Z6452,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3291 126),Z4861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5269,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1268 121),(R Z5691 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2377 126),(R (R Z7592 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3800⟩,⟨⟨Z482,Z5388,Z482,Z482⟩,⟨Z1497,Z5796,Z1497,Z1497⟩,(R (R Z2612 u116 116) u118 118),(R Z4470 u36 36)⟩,⟨⟨(R u78 Z701 78),(R Z5490 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1746,Z6108,Z1746,Z1746⟩,(R u57 Z3019 57),Z4802⟩,⟨⟨(R u84 Z1007 84),(R Z5597 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R Z6552 u28 28) u104 104),(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,Z3341,Z4882⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5290,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1337,Z5715,Z1337,Z1337⟩,⟨Z2428,Z7795,Z2428,Z2428⟩,Z3866⟩,⟨⟨(R Z541 u79 79),Z5421,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1566,Z5827,Z1566,Z1566⟩,(R u54 Z2729 54),Z4566⟩,⟨⟨(R u1 Z825 1),Z5519,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6236,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u121 Z3059 121),(R Z4822 u117 117)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5617,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u44 Z2151 44),(R (R Z6682 u104 104) u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3500,Z5197⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5327,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1391,Z5742,Z1391,Z1391⟩,Z2463,Z4022⟩,⟨⟨Z577,(R Z5443 u36 36),Z577,Z577⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5862,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2877 u117 117),Z4686⟩,⟨⟨(R u84 Z891 84),Z5543,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6328,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u126 Z3203 126),(R Z4842 u36 36)⟩,⟨⟨Z1114,Z5642,Z1114,Z1114⟩,⟨(R Z2236 u108 108),(R Z7043 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3591,Z5228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5254 u36 36) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5673 u36 36),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2295,Z7454,Z2295,Z2295⟩,Z3729⟩,⟨⟨Z450,Z5365,Z450,Z450⟩,⟨Z1443,Z5774,Z1443,Z1443⟩,(R u121 Z2548 121),Z4366⟩,⟨⟨(R u78 Z683 78),Z5471,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),(R Z6022 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2958 121),Z4788⟩,⟨⟨(R u84 Z945 84),Z5576,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,Z6472,Z1928,Z1928⟩,(R u126 (R u120 Z3301 120) 126),Z4866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5273 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),(R Z5696 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z7602,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3808⟩,⟨⟨Z486,Z5395,Z486,Z486⟩,⟨(R u126 Z1535 126),Z5801,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2632,(R Z4490 u36 36)⟩,⟨⟨Z758,Z5498,Z758,Z758⟩,⟨Z1752,Z6136,Z1752,Z1752⟩,(R u57 Z3030 57),Z4807⟩,⟨⟨(R u84 Z1017 84),Z5601,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2091 57),Z6576,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3413,Z4887⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z5296,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨Z1341,Z5720,Z1341,Z1341⟩,Z2433,Z3881⟩,⟨⟨Z546,Z5425,Z546,Z546⟩,⟨Z1590,Z5838,Z1590,Z1590⟩,(R u62 (R u54 Z2780 54) 62),Z4590⟩,⟨⟨(R u65 Z847 65),(R Z5526 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,Z6252,Z1794,Z1794⟩,(R (R Z3118 u108 108) u116 116),Z4828⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z5623,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2185 u108 108),(R Z6738 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3506,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5340 u36 36),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u84 Z1422 84),Z5752,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2501 u104 104) u108 108),Z4226⟩,⟨⟨Z593,(R Z5448 u36 36),Z593,Z593⟩,⟨Z1646,Z5964,Z1646,Z1646⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z4768⟩,⟨⟨Z897,Z5550,Z897,Z897⟩,⟨Z1871,Z6360,Z1871,Z1871⟩,Z3231,(R Z4847 u36 36)⟩,⟨⟨(R Z1128 u118 118),Z5652,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2240 u108 108),Z7193,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3613,(R Z5235 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5260,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 Z1223 120),(R Z5678 u36 36),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7491 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3752⟩,⟨⟨(R u78 Z467 78),Z5373,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5779 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u54 Z2567 54),Z4390⟩,⟨⟨(R u78 Z689 78),Z5475,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,(R u121 Z2962 121),Z4793⟩,⟨⟨Z961,(R Z5583 u117 117),Z961,Z961⟩,⟨(R Z1975 u118 118),Z6500,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R u120 Z3305 120) 126),Z4871⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5278,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1282,(R Z5701 u36 36),Z1282,Z1282⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z7736 u28 28) u104 104),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3835⟩,⟨⟨Z503,Z5403,Z503,Z503⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5806,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2662 u116 116),(R Z4510 u36 36)⟩,⟨⟨(R u78 Z797 78),(R Z5509 u36 36),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1756,Z6180,Z1756,Z1756⟩,(R u121 Z3045 121),Z4813⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5606,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2115 121),(R Z6596 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425,Z4892⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5302,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1372,Z5730,Z1372,Z1372⟩,(R Z2449 u79 79),Z3885⟩,⟨⟨Z551,Z5432,Z551,Z551⟩,⟨(R Z1602 u79 79),Z5846,(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4606 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5532,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z6272,Z1805,Z1805⟩,(R u126 (R u121 Z3151 121) 126),Z4832⟩,⟨⟨Z1077,(R Z5628 u117 117),Z1077,Z1077⟩,⟨Z2189,(R Z6783 u28 28),Z2189,Z2189⟩,Z3564,Z5211⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5345,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R Z5757 u117 117),Z1427,Z1427⟩,(R (R Z2505 u104 104) u108 108),Z4274⟩,⟨⟨(R Z597 u108 108),Z5454,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1655,Z5978,Z1655,Z1655⟩,(R u57 Z2946 57),Z4773⟩,⟨⟨(R u84 Z903 84),Z5558,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6408,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R Z3237 u61 61),Z4851⟩,⟨⟨(R u71 Z1165 71),(R (R Z5659 u36 36) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2246 44),Z7224,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3619,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5264 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R Z5686 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z7588 u28 28),Z2342,Z2342⟩,Z3763⟩,⟨⟨Z476,Z5382,Z476,Z476⟩,⟨Z1487,Z5788,Z1487,Z1487⟩,Z2596,Z4430⟩,⟨⟨(R u78 Z695 78),Z5481,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1740,Z6068,Z1740,Z1740⟩,(R u126 (R u121 Z2996 121) 126),Z4798⟩,⟨⟨(R u84 Z999 84),(R Z5591 u36 36),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2019 71),(R Z6536 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3323,Z4876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5283,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5708,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z7753 u28 28),Z2404,Z2404⟩,Z3859⟩,⟨⟨Z523,(R Z5414 u117 117),Z523,Z523⟩,⟨Z1553,(R Z5819 u117 117),Z1553,Z1553⟩,Z2668,Z4534⟩,⟨⟨Z811,Z5513,Z811,Z811⟩,⟨Z1761,Z6200,Z1761,Z1761⟩,(R u121 Z3055 121),Z4817⟩,⟨⟨Z1032,Z5611,Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6644,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441,(R Z4900 u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5309 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,(R Z5734 u117 117),Z1387,Z1387⟩,(R Z2453 u79 79),Z3998⟩,⟨⟨(R u44 Z559 44),Z5436,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,(R u120 Z2857 120),(R Z4658 u117 117)⟩,⟨⟨Z873,(R Z5538 u117 117),Z873,Z873⟩,⟨Z1817,Z6300,Z1817,Z1817⟩,(R u126 Z3198 126),Z4837⟩,⟨⟨(R u54 Z1083 54),(R Z5634 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2204,Z6815,Z2204,Z2204⟩,Z3574,Z5217⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5353 u36 36),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1431 84),(R Z5764 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2512 57),(R Z4298 u117 117)⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z5460 u117 117),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R u1 Z1666 1),(R Z5990 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2950 121),Z4777⟩,⟨⟨Z907,(R Z5562 u117 117),Z907,Z907⟩,⟨Z1908,Z6428,Z1908,Z1908⟩,Z3258,(R Z4855 u117 117)⟩,⟨⟨(R u71 Z1172 71),(R Z5664 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2254 44),(R (R Z7255 u28 28) u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3641,(R Z5243 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5251 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1209 84),(R Z5670 u36 36),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7413 u28 28),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3691⟩,⟨⟨(R u65 Z428 65),(R Z5362 u36 36),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R Z5770 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2541 121),Z4334⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5466,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z6008,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2955 121),Z4783⟩,⟨⟨Z917,Z5571,Z917,Z917⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6456 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R u120 Z3292 120) 126),Z4862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5270,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1270 121),(R Z5692 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2380 126),(R Z7594 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3803⟩,⟨⟨(R u78 Z483 78),Z5389,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1498,Z5797,Z1498,Z1498⟩,Z2619,(R Z4474 u36 36)⟩,⟨⟨(R u78 Z702 78),Z5493,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1749,Z6112,Z1749,Z1749⟩,(R u57 Z3020 57),Z4803⟩,⟨⟨(R u84 Z1008 84),Z5598,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R (R Z6562 u28 28) u116 116),Z2083,Z2083⟩,Z3373,Z4883⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5291,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1338,Z5717,Z1338,Z1338⟩,Z2429,Z3868⟩,⟨⟨Z543,Z5422,Z543,Z543⟩,⟨Z1580,(R Z5833 u117 117),Z1580,Z1580⟩,Z2735,(R Z4574 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5522 u36 36),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6240,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u121 Z3060 121),Z4824⟩,⟨⟨Z1051,Z5618,Z1051,Z1051⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6684 u104 104) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3501,Z5198⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5328 u36 36),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1392,Z5745,Z1392,Z1392⟩,(R u44 Z2472 44),Z4042⟩,⟨⟨Z578,(R Z5444 u36 36),Z578,Z578⟩,⟨Z1637,(R Z5864 u117 117),Z1637,Z1637⟩,(R u120 Z2913 120),(R Z4714 u117 117)⟩,⟨⟨(R u84 Z892 84),Z5544,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6332 u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 Z3209 126),(R Z4843 u36 36)⟩,⟨⟨(R Z1124 u118 118),(R Z5643 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2237 u108 108),(R Z7072 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3593,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5256 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1217 120),(R Z5674 u36 36),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,(R Z7456 u104 104),Z2310,Z2310⟩,Z3735⟩,⟨⟨Z456,Z5366,Z456,Z456⟩,⟨Z1447,(R Z5775 u117 117),Z1447,Z1447⟩,(R Z2556 u117 117),(R Z4374 u36 36)⟩,⟨⟨(R u78 Z684 78),Z5472,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1701 65),(R Z6024 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2959 121),Z4789⟩,⟨⟨(R u84 Z947 84),(R Z5577 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,(R Z6476 u104 104),Z1957,Z1957⟩,(R u126 Z3302 126),Z4867⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5275,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),(R Z5697 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z7615,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3823⟩,⟨⟨Z490,Z5396,Z490,Z490⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5802,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2634,(R Z4494 u36 36)⟩,⟨⟨Z777,(R Z5504 u117 117),Z777,Z777⟩,⟨Z1753,(R Z6152 u104 104),Z1753,Z1753⟩,(R u57 Z3031 57),(R Z4809 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5602,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2095 57),Z6580,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3420,Z4888⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5297,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1358,(R Z5721 u117 117),Z1358,Z1358⟩,Z2435,Z3882⟩,⟨⟨Z547,(R Z5427 u117 117),Z547,Z547⟩,⟨Z1594,(R Z5839 u117 117),Z1594,Z1594⟩,(R u62 (R u54 Z2781 54) 62),Z4594⟩,⟨⟨(R u65 Z849 65),(R Z5527 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R Z6256 u28 28),Z1796,Z1796⟩,(R Z3119 u116 116),Z4829⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5624,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2186 u108 108),(R Z6754 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3519,Z5206⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z5342,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1423,Z5754,Z1423,Z1423⟩,(R (R Z2502 u104 104) u108 108),Z4230⟩,⟨⟨(R Z594 u108 108),(R (R Z5450 u36 36) u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1649,Z5968,Z1649,Z1649⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4770⟩,⟨⟨Z899,Z5551,Z899,Z899⟩,⟨Z1879,(R Z6364 u28 28),Z1879,Z1879⟩,(R (R Z3232 u61 61) u64 64),(R Z4848 u36 36)⟩,⟨⟨(R u71 Z1158 71),(R Z5653 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2241,Z7199,Z2241,Z2241⟩,Z3614,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5261,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5679 u36 36),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7522 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z469,Z5375,Z469,Z469⟩,⟨(R (R Z1471 u30 30) u61 61),Z5782,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u54 Z2572 54),Z4394⟩,⟨⟨(R u78 Z690 78),(R Z5477 u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1734 u36 36),Z6056,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2963 121),Z4794⟩,⟨⟨Z969,Z5586,Z969,Z969⟩,⟨(R (R Z1976 u104 104) u118 118),Z6512,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u126 Z3306 126),(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5279,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1288,(R (R Z5703 u36 36) u117 117),Z1288,Z1288⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7738 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3837⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5406,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u126 Z1544 126),(R Z5807 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2663 u116 116),Z4514⟩,⟨⟨(R u78 Z800 78),Z5510,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1757,Z6188,Z1757,Z1757⟩,(R u121 Z3046 121),(R Z4814 u36 36)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5607,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2117 121),Z6632,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427,Z4893⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5303 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1373,Z5731,Z1373,Z1373⟩,(R Z2450 u79 79),Z3886⟩,⟨⟨(R u44 Z553 44),Z5433,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1603 u79 79),(R Z5848 u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,Z2825,Z4614⟩,⟨⟨(R u65 Z856 65),Z5534,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R Z6276 u104 104),Z1808,Z1808⟩,(R u126 (R u121 Z3156 121) 126),Z4833⟩,⟨⟨Z1079,Z5631,Z1079,Z1079⟩,⟨(R u44 Z2194 44),Z6784,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3566,Z5212⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5346,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1428 84),Z5759,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2506 u104 104) u108 108),Z4278⟩,⟨⟨(R Z598 u108 108),Z5455,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1656,Z5980,Z1656,Z1656⟩,(R u57 Z2947 57),Z4774⟩,⟨⟨(R u84 Z904 84),Z5559,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,(R Z6410 u28 28),Z1898,Z1898⟩,Z3243,Z4852⟩,⟨⟨(R u71 Z1167 71),(R Z5661 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2248 44),(R Z7238 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3620,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5687 u36 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R Z7589 u28 28),Z2344,Z2344⟩,Z3776⟩,⟨⟨(R u78 Z477 78),Z5383,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1490,Z5789,Z1490,Z1490⟩,(R (R Z2607 u116 116) u118 118),Z4434⟩,⟨⟨(R u78 Z696 78),Z5482,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1741,Z6080,Z1741,Z1741⟩,(R u126 (R u121 Z2997 121) 126),Z4799⟩,⟨⟨(R u84 Z1001 84),(R Z5592 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2021 71),(R Z6542 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3325,Z4877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5284,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1322,Z5710,Z1322,Z1322⟩,⟨Z2407,(R (R Z7766 u28 28) u116 116),Z2407,Z2407⟩,Z3860⟩,⟨⟨Z529,Z5417,Z529,Z529⟩,⟨Z1554,Z5822,Z1554,Z1554⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z4546⟩,⟨⟨(R u1 Z814 1),Z5514,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z6212,Z1762,Z1762⟩,(R u121 Z3056 121),Z4818⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5613 u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2125 121),(R Z6656 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443,Z4903⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),Z5312,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨Z1388,Z5736,Z1388,Z1388⟩,Z2454,(R Z4002 u36 36)⟩,⟨⟨(R u44 Z561 44),Z5437,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1614,Z5856,Z1614,Z1614⟩,(R u120 Z2858 120),Z4666⟩,⟨⟨Z882,Z5540,Z882,Z882⟩,⟨Z1848,Z6308,Z1848,Z1848⟩,(R u126 Z3199 126),(R Z4838 u36 36)⟩,⟨⟨Z1088,Z5637,Z1088,Z1088⟩,⟨Z2207,Z6853,Z2207,Z2207⟩,Z3575,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5354 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1433,Z5766,Z1433,Z1433⟩,(R u57 Z2518 57),Z4306⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5462,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2951 121),Z4778⟩,⟨⟨Z908,Z5565,Z908,Z908⟩,⟨(R Z1919 u69 69),(R Z6430 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3259,Z4857⟩,⟨⟨(R u71 Z1174 71),(R Z5665 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2255 44),Z7258,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3644,Z5245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23278 ok23278)
