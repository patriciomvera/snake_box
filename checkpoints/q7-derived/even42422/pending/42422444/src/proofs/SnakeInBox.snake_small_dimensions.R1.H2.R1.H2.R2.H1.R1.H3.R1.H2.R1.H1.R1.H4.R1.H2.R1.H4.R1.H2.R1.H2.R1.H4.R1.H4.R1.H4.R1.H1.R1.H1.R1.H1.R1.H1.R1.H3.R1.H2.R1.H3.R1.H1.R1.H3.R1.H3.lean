import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539277) (lf 7231817312605183361044) (lf 90117)) (node (lf 10671579287) (lf 1117009265149542484) (lf 122060287049822) (lf 10671579287)) (node (lf 869299194305118384) (lf 136347495776308) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 96765278486576) (lf 15504007331) (lf 15504007331))) (node (node (lf 900799099506311300) (lf 3187075) (lf 7674566195271317061658) (lf 900799099506311300)) (node (lf 10847144907794593103878) (lf 85769020833820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 1035937872303800392) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 7674512142180183867400) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 9060565032) (lf 828759099465662500) (lf 11879456905)) (node (lf 3288719403) (lf 864793387331960872) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 208915397509228) (lf 7453250292487068925960) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 972878685320429704) (lf 981886982677020730) (lf 891806191687614506) (lf 972878685320429704)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844703002698) (lf 134704671146006) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3440987) (lf 7453223277486374420500) (lf 1204359)) (node (lf 15100813471) (lf 1008926172627337306) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 1008908577555529786) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1103490773510832196) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293049477) (lf 85764591550475) (lf 118759605092378) (lf 95118293049477)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1117002666804592712) (lf 119311039013001) (lf 119311039013001)) (node (lf 15973843152) (lf 5903651732698609958920) (lf 15973843152) (lf 15973843152))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 8191237164420267802660) (lf 10403111059)) (node (lf 16040452267) (lf 981894675969933352) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 666609718516678668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 118759604944904) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 1071953475720249392) (lf 120409073868947)) (node (lf 855787295844221098) (lf 864793387331960884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853205) (lf 1103472079396962336) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 7674566187574735667212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 8191246162823429537812) (lf 2483200005)) (node (lf 2886000675) (lf 123154631311456) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1116994970223198266) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 134703731245130) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647215) (lf 1026906486276390940) (lf 7453232291282698944544) (lf 647215)) (node (lf 24741897609229) (lf 1008892084881113116) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432453) (lf 1026940568519524438) (lf 5436432453) (lf 5436432453)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 116553870114827) (lf 7305703377987562766374) (lf 954848892909928580)) (node (lf 12953460881) (lf 1035947767908483112) (lf 12953460881) (lf 12953460881)) (node (lf 12544308434414017740820) (lf 1103503963892465676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260685) (lf 891787499989942280) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 954873081494143048) (lf 114361558171728) (lf 88521223397517)) (node (lf 11732417495893935505438) (lf 1116998268757737524) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070927) (lf 134702523777060) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 828759097855049740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3285391) (lf 882787997316579350) (lf 188423)) (node (lf 55528894341157) (lf 1117019159478976519) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 9150566950839874437184) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930564976683) (lf 6124949611188743929864) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 102263909990440) (lf 118757994070048) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 837764092583575592) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 8781388844198808289288) (lf 2007253) (lf 2007253))) (node (node (lf 14563860617) (lf 9060565044) (lf 972888581327110182) (lf 14563860617)) (node (lf 12416606359) (lf 94565113954348) (lf 12416606359) (lf 12416606359)) (node (lf 12618104422856248672326) (lf 134704671129620) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293463) (lf 6051198665889813790732) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 1117002668079775816) (lf 1071964470836527172) (lf 8117414157133615890572)) (node (lf 1564847) (lf 126450683002932) (lf 1564847) (lf 1564847)) (node (lf 123709890961569) (lf 134704671277094) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162439) (lf 891789699013197836) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 972862191839690772) (lf 155659)) (node (lf 14966579351) (lf 123151745466379) (lf 14966579351) (lf 14966579351)) (node (lf 869298094524989600) (lf 9150449853951027707962) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731139018789) (lf 134703731900490) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 352267) (lf 3416479) (lf 972867689800564762) (lf 352267)) (node (lf 26940786663461) (lf 8264916049926136627228) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101424440460528091144) (lf 8486484168583169130568) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1648378493358686254) (lf 5903633718300100444168) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14027202705) (lf 136348770959400) (lf 792723701350400036) (lf 14027202705)) (node (lf 3154468903) (lf 1026922976333217832) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 1103475376321282056) (lf 6510223439) (lf 6510223439)) (node (lf 1941725) (lf 7010555456314998652936) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 1008908580441292858) (lf 118758665158698) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 8265123224305089069100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 1103469879971020826) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3244383) (lf 972868788909555732) (lf 1335435)) (node (lf 15100813469) (lf 1035947770391609434) (lf 15100813469) (lf 15100813469)) (node (lf 4899512387) (lf 8412697184591615311930) (lf 4899512387) (lf 4899512387)) (node (lf 61029942616103) (lf 1103503967650562116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774704907479523466) (lf 85771235524636) (lf 7674737332057157451802) (lf 774704907479523466)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882211819656) (lf 1117009263874195540) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15839396016) (lf 7231817306008113594376) (lf 15839396016) (lf 15839396016))) (node (node (lf 7748434236364146507923) (lf 1035922479140667403) (lf 972886382169604132) (lf 7748434236364146507923)) (node (lf 1450033) (lf 109958276907048) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1103466580496564236) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 1008911878707740736) (lf 936856486981271620) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 1008908577555300404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832803997) (lf 134702523744288) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7453223273088327909388) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 972891878654083092) (lf 10000343173)) (node (lf 15235063971) (lf 1035953267681312868) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 8486403099391829803072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 1103503968455868496) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 85769020735499) (lf 7453250305681208459296) (lf 1302673)) (node (lf 59926672416781) (lf 1116978477548617756) (lf 59926672416781) (lf 59926672416781)) (node (lf 5033730061) (lf 1026943867054456918) (lf 5033730061) (lf 5033730061)) (node (lf 2007219) (lf 8191075019440519381000) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 9328836660) (lf 891813892429758502) (lf 10256777031044682629126)) (node (lf 3557187619) (lf 1035951066443415592) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 1103466581033435156) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 909801898499457032) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 1008916276754251848) (lf 130854232637544) (lf 121506572230797)) (node (lf 106115691405487) (lf 1008916274136809524) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 1103492970386636836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 792710507210866700) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3359091) (lf 891795196571336726) (lf 1237127)) (node (lf 125905692565637) (lf 136347495776263) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 9150611986836148224064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261412394) (lf 7305541231908302716936) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473613) (lf 109960491499560) (lf 7305658340891777351716) (lf 3288473613)) (node (lf 97318390243469) (lf 1008900880973791272) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 7010510420318724866056) (lf 2039929) (lf 2039929))) (node (node (lf 14563942549) (lf 136347495333899) (lf 936839988938145830) (lf 14563942549)) (node (lf 12819259559) (lf 837764095804915756) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930389) (lf 1103466581167652886) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 828743704692031500) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 1008922871206674443) (lf 972891882009526342) (lf 4228128799)) (node (lf 175926223028272) (lf 1035947767908483124) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 1103489672254357546) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342663) (lf 8781559983183671934988) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 6272613642368306118676) (lf 548883)) (node (lf 53330676293649) (lf 126452897726550) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 8412616119798322495546) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 16443179112) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1400971) (lf 3539325) (lf 7231889373497756303386) (lf 1400971)) (node (lf 57727649128487) (lf 837755296490618908) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125765) (lf 8486511190180933402696) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958095) (lf 828744803935240200) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 864785695783780396) (lf 118759605174308) (lf 1812111379)) (node (lf 7449468967) (lf 900825483422728232) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 1103490769484300296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040845503) (lf 7674638242969750470664) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590957989897410068490) (lf 1035930177937129530) (lf 7453376415266868084784) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 8412724198492798189612) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 134702523695130) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 8781343810401557757964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3408225) (lf 101165002719252) (lf 1597603)) (node (lf 12953329809) (lf 1117012562409111563) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 8412724206189379584058) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 134704671539270) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 900805696441352220) (lf 6272631663363885400096) (lf 385041)) (node (lf 102815948431523) (lf 900805693153017884) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107521091) (lf 8412724220483030745172) (lf 6107521091) (lf 6107521091)) (node (lf 974947) (lf 972862191034384392) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 1116987273641295883) (lf 999917875538673700) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 116555346772008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1103475376589717516) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7674728314962298044424) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1035933476740448320) (lf 936857586492899398) (lf 18143888236557)) (node (lf 12953559213) (lf 900825483422728244) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001951) (lf 1103492970118201376) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 828750302432985110) (lf 11074117765)) (node (lf 12013887651) (lf 125351439925259) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 8486457142587358347328) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500754985) (lf 14496522344) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 7305766425083811184672) (lf 1433739)) (node (lf 11068532859376786292748) (lf 1008892085552283676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7315431437) (lf 1117018059967332438) (lf 7315431437) (lf 7315431437)) (node (lf 134155586912434) (lf 6493992579054663139336) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10671546515) (lf 123151745187851) (lf 999900283486847014) (lf 10671546515)) (node (lf 12550824099) (lf 125351439925288) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1103475377126588436) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 999917873659625480) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 1026930675532202056) (lf 7674737355146901635140) (lf 103914654638221)) (node (lf 1581247) (lf 1117002666804314164) (lf 1581247) (lf 1581247)) (node (lf 193520556703776) (lf 1103503965503078436) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309887) (lf 118759604977676) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 999881587628425238) (lf 40134926016521)) (node (lf 125355399856260) (lf 774704900767809564) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 8043735289215570313288) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 630578721601978376) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 9060401192) (lf 8191102056431446442020) (lf 3288604689)) (node (lf 130303739076749) (lf 102258474123304) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 206716307144808) (lf 7674593206973476683784) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12416458889) (lf 900822189384204346) (lf 7305703380186586021930) (lf 12416458889)) (node (lf 104465954128038) (lf 900814489246040108) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711885013) (lf 1103475377260806166) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 1026937272601968724) (lf 118760544206918) (lf 6375596059)) (node (lf 106115691421881) (lf 1035951066443415604) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 134701583761450) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 118756651892748) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 7453205263087864905748) (lf 1138821)) (node (lf 10805829789) (lf 136348502523990) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 8043735281518988918842) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1103490773108179006) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3020136461) (lf 119856096296967) (lf 7453277323980437848090) (lf 3020136461)) (node (lf 57727112224777) (lf 85769020932124) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 1026930673317609544) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960209) (lf 972859992011096072) (lf 16040960209) (lf 16040960209))) (node (node (lf 10134659219) (lf 94567060389932) (lf 7453340379872779288612) (lf 10134659219)) (node (lf 12819243183) (lf 105560230330408) (lf 12819243183) (lf 12819243183)) (node (lf 15101206729) (lf 118756383612936) (lf 15101206729) (lf 15101206729)) (node (lf 15973728446) (lf 882806691161735176) (lf 15973728446) (lf 15973728446))) (node (node (lf 120407060603027) (lf 102261695397899) (lf 972888581998198832) (lf 120407060603027)) (node (lf 105015911276715) (lf 1026915280154820652) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 1103492969715548186) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 828750301761896460) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 972885281584218132) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 1035951068658057312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 8486529196882861523002) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1103496271471706186) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 85771235803164) (lf 7453223284083444187168) (lf 647179)) (node (lf 837765199679471754) (lf 900805694495195164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113263322349706) (lf 1026937270387376212) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007699) (lf 6493974564656153624584) (lf 1007699) (lf 1007699))) (node (node (lf 10537312389) (lf 109960223064116) (lf 6494019617145101828134) (lf 10537312389)) (node (lf 12953460911) (lf 126450683002920) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1103492968776024076) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 7453376393276635529224) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635340) (lf 1116998269764829248) (lf 936859785516154954) (lf 1279039888305635340)) (node (lf 1564735) (lf 1008911876090232884) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 134700912672800) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 828755799320117260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3506539) (lf 7231916392896497319958) (lf 13221798021)) (node (lf 29139809902627) (lf 1117018061242564708) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217785703672605851654) (lf 105560230510656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 5460866824533992112136) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695879) (lf 9060122664) (lf 972886381901168672) (lf 1695879)) (node (lf 103915728511147) (lf 9150611967044938924060) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495254454881517580) (lf 9150593986731289870426) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 958549) (lf 7674584199774221926408) (lf 958549) (lf 958549))) (node (node (lf 10805764233) (lf 125353654517812) (lf 7453376409769309945894) (lf 10805764233)) (node (lf 11363716796102272647188) (lf 136347495776296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 1071931485487693832) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 109960223342664) (lf 936856481612562500) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 1117009263874179124) (lf 12819325087) (lf 12819325087)) (node (lf 123710025179345) (lf 134702523793446) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 7305793435686459179020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 828750302701420570) (lf 9740205152082650513412)) (node (lf 10846892702916925472774) (lf 900805692213231644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 6124985639985762959368) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 125351036780555) (lf 7674611236765148987428) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 125351036878888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 16443441275) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 8781397851398063046664) (lf 1007723) (lf 1007723))) (node (node (lf 828750302433935496) (lf 102263641784378) (lf 891813892698193962) (lf 828750302433935496)) (node (lf 104465551376534) (lf 900814490588217388) (lf 104465551376534) (lf 104465551376534)) (node (lf 16711885001) (lf 1103489670912180246) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 666609717644263436) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 116555346771979) (lf 118760812642378) (lf 10805829787)) (node (lf 106115691323553) (lf 125351439925300) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1103490772168654896) (lf 15504023779) (lf 15504023779)) (node (lf 3391821) (lf 6051225691885624573972) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7305604288900155785236) (lf 155653)) (node (lf 12819095707) (lf 119855827861590) (lf 130856380121192) (lf 12819095707)) (node (lf 869299194305118368) (lf 7822284280641524072506) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1035953273856082082) (lf 134702926594110) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1138699) (lf 3219847) (lf 972865490777276442) (lf 1138699)) (node (lf 15503515811) (lf 1116978477548240924) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 109958277021768) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 972858892499451912) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 9329000488) (lf 7305703376888051138596) (lf 14026940553)) (node (lf 3288719399) (lf 900822184887795752) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1103469878763061256) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 7674611221371986198536) (lf 2007277) (lf 2007277))) (node (node (lf 972878685320413320) (lf 1008908577555300359) (lf 7674755355251759988778) (lf 972878685320413320)) (node (lf 1531963) (lf 1008900880974135340) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1103503964563554326) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3473755) (lf 972867689397911572) (lf 1335431)) (node (lf 123708011454623) (lf 1026940568519524363) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 102261695627322) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1103492972534120516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 101165405372442) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 8412553052910864777244) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211819716) (lf 1008922871206690900) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973843120) (lf 6051225685288554807304) (lf 15973843120) (lf 15973843120))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 882795693897973796) (lf 14161207443)) (node (lf 12819226791) (lf 1008916274136809512) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 999900281473581064) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 900825487650652224) (lf 104465953521726) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 900822184887795764) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 1103473178908606496) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 972865489837752332) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 891794097059708948) (lf 4630683653)) (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 7822320312737077985344) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 127008761233574) (lf 1103512764146368586) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 972868789714862112) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 1026906483659030556) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315529803) (lf 1035947767908483158) (lf 7315529803) (lf 7315529803)) (node (lf 111830139851395718072385586) (lf 7453205256490795139080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252017190627065862) (lf 116557561364532) (lf 7453277330577507614758) (lf 1252017190627065862)) (node (lf 864788446912544912) (lf 119853881704488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685190164) (lf 134699570495500) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3293453) (lf 8781541966586139164680) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 109960223178824) (lf 122060287705182) (lf 86322065875085)) (node (lf 1432179870104141854) (lf 954873077803057204) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14967070879) (lf 1103486373316771876) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 7305703363693911605260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3309935) (lf 7674737329858134196246) (lf 319495)) (node (lf 88253503491431971867082756) (lf 1117019160485757030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 9150593972437638709312) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 6272523563778688778248) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 105562176487464) (lf 999887085186564128) (lf 1187857)) (node (lf 103915460059277) (lf 864785690750451752) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 1117012562409242714) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 6272640657369000624136) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139159) (lf 7113965579) (lf 909818391173873702) (lf 14564139159)) (node (lf 12819308711) (lf 1116987273641361452) (lf 12819308711) (lf 12819308711)) (node (lf 12618104422856248672278) (lf 1103503964429336596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326231) (lf 6124985642184786214924) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 116557292945492) (lf 972888583474593862) (lf 1302559)) (node (lf 1564831) (lf 7114244148) (lf 1564831) (lf 1564831)) (node (lf 123709890896033) (lf 134701315325990) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227975) (lf 7674755338759085572108) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 693635713455046676) (lf 286731)) (node (lf 14966841503) (lf 123154631229526) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 900822185827434554) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 134704134553680) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 614411) (lf 3441021) (lf 7453232287984164061210) (lf 614411)) (node (lf 22542605918217) (lf 8412490002516081475612) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532526851584983048) (lf 981894677043822664) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1958119) (lf 6051207670890045292552) (lf 1958119) (lf 1958119))) (node (node (lf 7674638256168252833928) (lf 94561490010123) (lf 8781442902787499622436) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 1035930175722176552) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 134702523547656) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941693) (lf 7231916385199915925512) (lf 1941693) (lf 1941693))) (node (node (lf 50031738707987) (lf 1026922978682372154) (lf 118759605272624) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 8412697176895033917484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350227) (lf 1103472078994309146) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3277151) (lf 972874286467776532) (lf 1597579)) (node (lf 106113677893777) (lf 119853881704459) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734143692867) (lf 8486484160886587736122) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 134703328591940) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907278172292) (lf 837755296490422283) (lf 936833391868379162) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 8412580074508629049372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211803272) (lf 8412697198885266473044) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 958563) (lf 7305604282303086018568) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 1035922481624170540) (lf 891802893152731172) (lf 1220629)) (node (lf 35737416605737) (lf 1117002666804314152) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151123) (lf 1103469879031496716) (lf 5839151123) (lf 5839151123)) (node (lf 3449251) (lf 972881982243979272) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 1026926277485690944) (lf 118760410644548) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 1026922976333217844) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 1103486373048336416) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178801) (lf 7674584201973245181964) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 936830093333495828) (lf 11074084997)) (node (lf 11476983971) (lf 1035953265466703883) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 900825485704495168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498697) (lf 134704133898320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 85771235967004) (lf 7305703374689027883040) (lf 1433745)) (node (lf 59926403915789) (lf 8265123215508996046876) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315480589) (lf 1117015860944044118) (lf 7315480589) (lf 7315480589)) (node (lf 1859795) (lf 720650714149552136) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 119852807651339) (lf 909828290939273254) (lf 10671546515)) (node (lf 1532083) (lf 123152416636968) (lf 1532083) (lf 1532083)) (node (lf 121510599237829) (lf 1103469879568367636) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 972891877848776712) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1008916277022687304) (lf 972885284402790462) (lf 88521223348365)) (node (lf 106115691405471) (lf 1026930672914726964) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818512) (lf 1103496268921569316) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162431) (lf 882806691430170636) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3391859) (lf 972891878788300822) (lf 1368199)) (node (lf 94569074278532) (lf 136348502524010) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035937878814244998) (lf 9150620994035402981440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288167125515646877738) (lf 7453115184498247565320) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 116557292929064) (lf 7453232293481722200100) (lf 2214731785)) (node (lf 103915728511117) (lf 1035922479140667432) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 7231871349203642138632) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416360585) (lf 136348770959412) (lf 118758396723238) (lf 12416360585)) (node (lf 12819259543) (lf 9150422824656682041388) (lf 12819259543) (lf 12819259543)) (node (lf 15101272277) (lf 1103469879702585366) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 8191291226307494019142) (lf 6375612447)) (node (lf 175926223028256) (lf 119853881704500) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714698912) (lf 1103490771766001706) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408201) (lf 8191291194421656813580) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 828750302298767380) (lf 548899)) (node (lf 10625612834976808796176) (lf 126450683002891) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 8486403096093294919738) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 12349038696) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1663115) (lf 3383707) (lf 7305676349792728727578) (lf 1663115)) (node (lf 57727112241161) (lf 900805692213329948) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 1008916274808094792) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958063) (lf 7231799291609604079624) (lf 1958063) (lf 1958063))) (node (node (lf 1812127763) (lf 900814492534374444) (lf 999900283352629284) (lf 1812127763)) (node (lf 7449600047) (lf 954868679756480552) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 1103492968507588616) (lf 123709085573321) (lf 123709085573321)) (node (lf 1949918) (lf 972874285662470152) (lf 1949918) (lf 1949918))) (node (node (lf 87421711769747) (lf 1035930175722176523) (lf 7674737344151785357360) (lf 87421711769747)) (node (lf 105016045559963) (lf 1008900881645305900) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 1103486372645683226) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 6051252709085342334988) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1117012563684425818) (lf 15100813457) (lf 15100813457)) (node (lf 46734143692805) (lf 8486511182484352008250) (lf 46734143692805) (lf 46734143692805)) (node (lf 108203214755541699262988326) (lf 118760544362566) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647185) (lf 900805696709787676) (lf 828752502127362080) (lf 647185)) (node (lf 6862972516324592599178) (lf 8043681221830785957916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7181393995) (lf 1008922871877861460) (lf 7181393995) (lf 7181393995)) (node (lf 974931) (lf 6051252706886319079432) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 1116987274916986924) (lf 118758262505508) (lf 10537312403)) (node (lf 11215908654132681310224) (lf 1117009263874179112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 134702523580428) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 972885280778911752) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 105562176831552) (lf 118760544862278) (lf 15944730714125)) (node (lf 12953559197) (lf 954868679756480564) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 1103496268653133856) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 7305658327697637818380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 7305631311597431685142) (lf 13221601413)) (node (lf 15235113123) (lf 125353654567012) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 954868681233039424) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273269289) (lf 134706148081774) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695883) (lf 94567060045864) (lf 7305793446681575456800) (lf 1695883)) (node (lf 11068532857727317475340) (lf 9150593952646429409308) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1495254455284219972) (lf 1117019159478976598) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2007157) (lf 828752500516749320) (lf 2007157) (lf 2007157))) (node (node (lf 10805764245) (lf 123154631229492) (lf 101166210678822) (lf 10805764245)) (node (lf 12550824083) (lf 1117018059967332392) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1103478675661520916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 118756383457288) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 1035937874518523976) (lf 972886384317087812) (lf 121506840682637)) (node (lf 12953575599) (lf 1026937269984591924) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212121) (lf 134701181108260) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 101164465848332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 6051252716781923729434) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 85765396955164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 5534689829625983565832) (lf 893035) (lf 893035))) (node (node (lf 5436088337) (lf 119856096297000) (lf 747687705076613156) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 105557411659816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 1117018059967381604) (lf 14027448523) (lf 14027448523)) (node (lf 16712106200) (lf 972868788104249352) (lf 16712106200) (lf 16712106200))) (node (node (lf 14563942537) (lf 954865384644313146) (lf 7453277332776530870314) (lf 14563942537)) (node (lf 104465954128022) (lf 8043681230626878980140) (lf 104465954128022) (lf 104465954128022)) (node (lf 136904298930377) (lf 1103478675795738646) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391773) (lf 7674512144379207122956) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 1071975471858434118) (lf 4228112407)) (node (lf 106115691421873) (lf 123152416636980) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 1103512761998884906) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 999876090070286348) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7674566191972782178324) (lf 1204357)) (node (lf 106113677910173) (lf 136347495612427) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 8412670162993851039802) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 134704671473726) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 123154362793995) (lf 882806692369694746) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 1116978477548339228) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 9150611991234194735176) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960177) (lf 8191029983444245594120) (lf 16040960177) (lf 16040960177))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 972881984123027492) (lf 10403094675)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 1103503963624030216) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 891813890416492552) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 102263910383674) (lf 972891880533131312) (lf 120409073885339)) (node (lf 105015911276699) (lf 9150611975841031946284) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 1103496268250480666) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 7231844329804901122060) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 882786897804951572) (lf 2483101701)) (node (lf 1335331) (lf 1035951066443415563) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1026922976736215098) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 134704671572042) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385031) (lf 981870490002604060) (lf 972867690203217952) (lf 385031)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 119860593516682) (lf 9150611997831264501844) (lf 119860593516682) (lf 119860593516682)) (node (lf 1007667) (lf 828750301493461000) (lf 1007667) (lf 1007667))) (node (node (lf 14295474325) (lf 109955995041803) (lf 828755801064947750) (lf 14295474325)) (node (lf 106114751766673) (lf 7114244136) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 1103496267310956556) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 7674737322161552801800) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 118760813297738) (lf 1279038238836817932)) (node (lf 35738356244527) (lf 1026926274868150324) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321435) (lf 1103473179177041956) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 7453250294686092181516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7231862348606289805445) (lf 3539307) (lf 118759605059606) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 126452897759334) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1116998268757917760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 5534653800828964536328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433759) (lf 3489988619) (lf 891800694129475616) (lf 1433759)) (node (lf 97318390292621) (lf 1035913683316555804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495254455284170764) (lf 8486529214475047567450) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 958517) (lf 972867688592605192) (lf 958517) (lf 958517))) (node (node (lf 12416458903) (lf 126452897726516) (lf 7674737338654227218470) (lf 12416458903)) (node (lf 1387172460461588500) (lf 981879282806980652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834291348) (lf 1103490770289606676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211543) (lf 5534689831825006821388) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 109958276907019) (lf 999917877686157380) (lf 8117414157133615939732)) (node (lf 1564859) (lf 119852807929908) (lf 1564859) (lf 1564859)) (node (lf 123710025179297) (lf 1103489671985922086) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506497) (lf 882782499758440460) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083120300038) (lf 3473785) (lf 7231844337501482516506) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 85767678656540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 981894675970048072) (lf 44535120453641) (lf 44535120453641)) (node (lf 892973) (lf 828743704423596040) (lf 892973) (lf 892973))) (node (node (lf 11879456909) (lf 125353654517800) (lf 972870989006585892) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 126450682724392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 6494019600652427411464) (lf 1007707) (lf 1007707))) (node (node (lf 972865490509791368) (lf 102260353220619) (lf 101166479114282) (lf 972865490509791368)) (node (lf 1581241) (lf 9150485875051465343020) (lf 1581241) (lf 1581241)) (node (lf 1117015867454554312) (lf 1103490770423824406) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522845) (lf 8781316788803793485836) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 116557561544788) (lf 1071967769371410506) (lf 10805829783)) (node (lf 106115557171377) (lf 1117018059967332404) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 134704671359024) (lf 15369789635) (lf 15369789635)) (node (lf 3440973) (lf 6125012668180596998164) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7453178241490100633620) (lf 286725)) (node (lf 14966579355) (lf 119856096297046) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305052832) (lf 8486367067296275890234) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3375485) (lf 6272631660065350516762) (lf 106507)) (node (lf 15503581351) (lf 774704901304713244) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 1117002666804428872) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 8191020976244990836744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879587985) (lf 136348502523944) (lf 7453277329477995986980) (lf 11879587985)) (node (lf 4228259887) (lf 102260353220648) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 972870987127537672) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 1008908580172857402) (lf 8191264189316566958122) (lf 1269787)) (node (lf 34638576115755) (lf 94565114232876) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844702937114) (lf 134700241584150) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195173) (lf 828747003226963980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3490139) (lf 7305658332095684329492) (lf 1597575)) (node (lf 10805813393) (lf 1026940571136852058) (lf 10805813393) (lf 10805813393)) (node (lf 8338874188302428700867) (lf 1116994970223034426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1103496271069052996) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 774704900767711243) (lf 7453340374375221149722) (lf 702640716170477700)) (node (lf 32438613270563) (lf 837755299711893532) (lf 32438613270563) (lf 32438613270563)) (node (lf 936859236700815496) (lf 1035944469373567060) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857723101360) (lf 6125012661583527231496) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12013756563) (lf 1026915279751708683) (lf 7453376408669798318116) (lf 12013756563)) (node (lf 16040452263) (lf 1026930672914726952) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 666609718919331852) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 101164197412872) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 954868683447631936) (lf 891820490707484740) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 102260353220660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305045) (lf 1103475377931894816) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 6272631652368769122316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 7674755343157132083220) (lf 4630814725)) (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 900825484362317888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857387475110) (lf 134704671621200) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1187979) (lf 1035913683047514123) (lf 747685506053357600) (lf 1187979)) (node (lf 26941055082509) (lf 1035913683047989276) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432397) (lf 119853881704534) (lf 5436432397) (lf 5436432397)) (node (lf 2007267) (lf 7674566185375712411656) (lf 2007267) (lf 2007267))) (node (node (lf 10256777031044682629126) (lf 9060401204) (lf 972874287675736102) (lf 10256777031044682629126)) (node (lf 1466419) (lf 1117012562409111592) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 76974069186572) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162383) (lf 7674755336560062316552) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 109960491614280) (lf 14497022056) (lf 103914386186389)) (node (lf 1432179320012783646) (lf 109956934729780) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 7453277316283856453644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3342703) (lf 972886381230080022) (lf 581639)) (node (lf 88255274378863047984037892) (lf 1117019159478976523) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 8486529200181396406336) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133265261609034) (lf 6493884492663606050824) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1140957193) (lf 105562444922920) (lf 6494001601647080685604) (lf 1140957193)) (node (lf 130303739125901) (lf 94563771711528) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 6494001586253917896712) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747849) (lf 9329000500) (lf 8781559997477323096102) (lf 10805747849)) (node (lf 12819308695) (lf 8043618180232095678508) (lf 12819308695) (lf 12819308695)) (node (lf 12618104419007622332438) (lf 134700107366420) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162395) (lf 6272559594774731063308) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 116557561380948) (lf 909835983359918150) (lf 2214846491)) (node (lf 1581121) (lf 136347495612468) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 1103512761730449446) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260743) (lf 972888579582279692) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 6051252713483388846100) (lf 548875)) (node (lf 1318945) (lf 125353386082390) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8043681238323460374586) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 16443441336) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155211) (lf 3473789) (lf 6494019610548032061466) (lf 1155211)) (node (lf 57727112241189) (lf 8486276978811053899804) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077023240) (lf 9150566955237920948296) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911055) (lf 6124994647185017716744) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 94567328546860) (lf 909828290805055524) (lf 1204243)) (node (lf 7449468971) (lf 102261695397928) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1103486371437723656) (lf 6510223433) (lf 6510223433)) (node (lf 1810621) (lf 7305703361494888349704) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 1026922976333217803) (lf 101166881767472) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 981879283881033772) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 1103473178505953306) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227943) (lf 7674539165976971395084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3318163) (lf 936849887495585812) (lf 1335443)) (node (lf 123705863938193) (lf 119856096428122) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704851525) (lf 981886980462428218) (lf 5704851525) (lf 5704851525)) (node (lf 61029808136231) (lf 1103512763743715396) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 837755301926486044) (lf 118757591416858) (lf 139275)) (node (lf 90068884532267569981440010) (lf 864776897476165660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 981901274113589332) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7453178234893030866952) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 94565113888779) (lf 972891879727824932) (lf 46732801187861)) (node (lf 35737416572945) (lf 1026937269984591912) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 1103472078054785036) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 1035933476472012864) (lf 999906881764573252) (lf 1286173)) (node (lf 12685107373) (lf 102261695397940) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1103489671583268896) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 972867688861040652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 118757188763668) (lf 13221568645)) (node (lf 12013854883) (lf 1035953267949748324) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276696404100) (lf 9150485886046581620800) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498665) (lf 134705074339934) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 891813892027105312) (lf 1695889)) (node (lf 11068262641749675245580) (lf 981870487788011548) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7315529797) (lf 1035953265466703958) (lf 7315529797) (lf 7315529797)) (node (lf 1859763) (lf 6125057697579801018376) (lf 1859763) (lf 1859763))) (node (node (lf 1237139) (lf 119856096297012) (lf 936849888703545382) (lf 1237139)) (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 121510599237781) (lf 1103472078591655956) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293455) (lf 8191291192222633558024) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638229) (lf 1026930675263766600) (lf 972886383914434622) (lf 103914654638229)) (node (lf 12953575611) (lf 1035937872303685684) (lf 12953575611) (lf 12953575611)) (node (lf 193520556818464) (lf 134704671260708) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211583) (lf 909828289194442764) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3424627) (lf 936831192845123606) (lf 1630343)) (node (lf 125355869642914) (lf 136347495776267) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278150) (lf 1116998268758081600) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176132714901618730) (lf 7674476113383164837896) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473609) (lf 116553870016523) (lf 7674593222366639472676) (lf 3288473609)) (node (lf 130304007577741) (lf 94565113888808) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 1117015860944126048) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 7305658325498614562824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563844233) (lf 864793392365174842) (lf 999890383721447462) (lf 14563844233)) (node (lf 12013854871) (lf 7822284272944942678060) (lf 12013854871) (lf 12013854871)) (node (lf 136903762026697) (lf 1103472078725873686) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 7231790286609372577804) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1026937272333533268) (lf 936857581124190278) (lf 2080595991)) (node (lf 1441187619047604256) (lf 1117012562409111604) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976446263456) (lf 1103492970789290026) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424585) (lf 936825695286984716) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 7231844334202947633172) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 126453166162006) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 900822187169611834) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 134706147819630) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155085) (lf 105562176487435) (lf 7453250302382673575962) (lf 1155085)) (node (lf 26940786647049) (lf 981870486713958428) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013063) (lf 9150593976835685220424) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911055) (lf 7305586267904576503816) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 900814492802809900) (lf 101166076461092) (lf 5570224147)) (node (lf 11879702699) (lf 1026926274868150312) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 1103496267042521096) (lf 14027448521) (lf 14027448521)) (node (lf 1949886) (lf 792708308187611144) (lf 1949886) (lf 1949886))) (node (node (lf 102815008792731) (lf 1035930178205564986) (lf 972886382974910512) (lf 102815008792731)) (node (lf 103916399648923) (lf 9150593961442522431532) (lf 103916399648923) (lf 103916399648923)) (node (lf 999920078253867210) (lf 1103489671180615706) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457321) (lf 6125039685380314759180) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7453367392674450538516) (lf 1089541)) (node (lf 15101075617) (lf 1026943869403299936) (lf 15101075617) (lf 15101075617)) (node (lf 6778691653) (lf 1008908578226700346) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 134703462809670) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 954848891969896476) (lf 7231862355198526914592) (lf 253963)) (node (lf 783720904639398026) (lf 8412616103305648078876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385788735498) (lf 9150593983432754987092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 6125039683181291503624) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 102263909990452) (lf 999889284209819684) (lf 14295408787)) (node (lf 106114751783085) (lf 119852807929896) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1103489670241091596) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 8191237149027105013768) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 105560230330379) (lf 999907981276201030) (lf 18143888187405)) (node (lf 12684992669) (lf 105558888153140) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393488019486) (lf 134704671227936) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391797) (lf 7453232280287582666764) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 720658410730946582) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1117018060974129252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 9150539929242110165056) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 134705073422430) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 94560953106443) (lf 882793494874718240) (lf 1302663)) (node (lf 11068532859376786243596) (lf 8486529180390187106332) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1495239061718728716) (lf 136347495776342) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 991349) (lf 7305649318299359805448) (lf 991349) (lf 991349))) (node (node (lf 12416376981) (lf 125353386082356) (lf 1071957877524906022) (lf 12416376981)) (node (lf 1387172460461703204) (lf 126450951569448) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003002018649834406036) (lf 134702523645972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227925) (lf 1071975467697684488) (lf 3227925) (lf 3227925))) (node (node (lf 121506572181645) (lf 1035937872303685643) (lf 891820485338775620) (lf 121506572181645)) (node (lf 12953575583) (lf 1035944469373550644) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 1103512761596231716) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 7305766414088694906892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 6125039693076896153626) (lf 9740205138888510980100)) (node (lf 125355869642884) (lf 837755296490520604) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 8486457146985404858440) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 5682263782215928414216) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 123154362794024) (lf 828755800930730020) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 109955995041832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 1117019159479009382) (lf 14027448519) (lf 14027448519)) (node (lf 16712106168) (lf 8191102041038283653128) (lf 16712106168) (lf 16712106168))) (node (node (lf 14564139169) (lf 954865381221548043) (lf 972874287944171562) (lf 14564139169)) (node (lf 101167016493206) (lf 8412616112101741101100) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272265) (lf 134702523662358) (lf 15101272265) (lf 15101272265)) (node (lf 3440925) (lf 972858892767887372) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 1035944469373550603) (lf 999907975907491910) (lf 6375596055)) (node (lf 106115691421857) (lf 1117015860944044084) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 134702523875376) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 1071933684510949388) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 972865490374623252) (lf 1335429)) (node (lf 123705863954589) (lf 136348770959446) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 954865382698156090) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 1103503967247908926) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 86321394720901) (lf 126452897726475) (lf 891813891624452122) (lf 86321394720901)) (node (lf 10920940892388331929636) (lf 7084387479601361141788) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455598217) (lf 1035937872572366920) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 675614717875765256) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 7453367401470543560740) (lf 12013707411)) (node (lf 11745452199) (lf 954873077803057192) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 134699302060040) (lf 14027399313) (lf 14027399313)) (node (lf 3187075) (lf 909828288926007304) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 1116994971229945914) (lf 936845486496284720) (lf 102815008776339)) (node (lf 105015911211163) (lf 9150620983040286703660) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 134704671178778) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 7305631306099873546252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 7674737328758622568468) (lf 4630585349)) (node (lf 2617548835) (lf 123154362876000) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 9150611983537613340730) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704518) (lf 999910175803162698) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 385055) (lf 1008892087766876188) (lf 738678306798600224) (lf 385055)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860392116362) (lf 9150621005030519259220) (lf 119860392116362) (lf 119860392116362)) (node (lf 811091) (lf 7010483398720960593928) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 109960491499572) (lf 7453250308979743342630) (lf 14295408773)) (node (lf 12953460909) (lf 136347495612456) (lf 12953460909) (lf 12953460909)) (node (lf 1531287650685304900) (lf 134704671064076) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3195149) (lf 972886380290555912) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305586188) (lf 1116998270033264704) (lf 111063023288394) (lf 1279039888305586188)) (node (lf 35738356244511) (lf 1035933474257109044) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321423) (lf 1103475378200330276) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 972870987395973132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3162479) (lf 101165136936982) (lf 1105927)) (node (lf 55528357437477) (lf 126450951569419) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 8412697187890150195264) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 5682227753418909384712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695903) (lf 9328558120) (lf 972891879459389472) (lf 1695903)) (node (lf 130304007577771) (lf 9150620974244193681436) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1026940568922259546) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 8191093033839028895752) (lf 2040053) (lf 2040053))) (node (node (lf 14563942551) (lf 126450682724363) (lf 972886382303821862) (lf 14563942551)) (node (lf 12819308723) (lf 1008900880973856812) (lf 12819308723) (lf 12819308723)) (node (lf 52232641372183) (lf 1103492969312894996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 5682263784414951669772) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 109960491778120) (lf 118760409989188) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 123151745466420) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 1103490771497566246) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 7453376395475658784780) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907717) (lf 3506553) (lf 7305631313796454940698) (lf 9731907717)) (node (lf 10847144904496058220550) (lf 1026906483658653724) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 1008916274136924232) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 7231790284410349322248) (lf 1941733) (lf 1941733))) (node (node (lf 14026940557) (lf 126452897726504) (lf 8191120070829955956772) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 7113965608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 828755799051681800) (lf 1007675) (lf 1007675))) (node (node (lf 972878685320429716) (lf 102263910219834) (lf 7453367404769078444074) (lf 972878685320429716)) (node (lf 16711688377) (lf 8412670155297269645356) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1103492969447112726) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7231799293808627335180) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 1117009264881107028) (lf 118761215295568) (lf 12819112095)) (node (lf 106115557105825) (lf 126450951569460) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1103503966308384816) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 6272586620770541846548) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 7674539170375017906196) (lf 548869)) (node (lf 12819095703) (lf 123154362794070) (lf 12819095703) (lf 12819095703)) (node (lf 869299194036617376) (lf 864793390150582330) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139264549) (lf 134703463465030) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 221195) (lf 3391869) (lf 7453223280784909303834) (lf 221195)) (node (lf 1035923583015338118) (lf 7379472334386467536924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532530700077023300) (lf 8412697192288196706376) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1648378493627121710) (lf 666607518621007880) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 14027071633) (lf 136347495235595) (lf 972874287541518372) (lf 14027071633)) (node (lf 7449485359) (lf 1008908577555300392) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 828759097586614280) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 1008908577555300363) (lf 909820590197129258) (lf 50031738724379)) (node (lf 34638576050203) (lf 1116987273641639980) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 1103512760656707606) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309861) (lf 7231817308207136849932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7453232284685629177876) (lf 1204363)) (node (lf 12953329821) (lf 1035947767908483083) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 8265123232001670463546) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 134704671522884) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774698310208405636) (lf 85765396856843) (lf 972881983451938842) (lf 774698310208405636)) (node (lf 58827831877675) (lf 9150422815860589019164) (lf 58827831877675) (lf 58827831877675)) (node (lf 972888033719779464) (lf 116555346788436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973613744) (lf 6272586614173472079880) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 7674737337554715590692) (lf 14161240211)) (node (lf 16040583343) (lf 1035937872303685672) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1103464381473275916) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 1071957875511640072) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263818) (lf 981890281211904064) (lf 909834889216999492) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 981886979388424244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 1103478676466827296) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 828752500785184780) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 972888580119150612) (lf 9463472261)) (node (lf 12013838499) (lf 1117015862219309152) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 8412616123096857378880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 118761215451216) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 1035913685531148316) (lf 7305676353091263610912) (lf 1187975)) (node (lf 59926672416805) (lf 85769021210652) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315480645) (lf 1117012562409111638) (lf 7315480645) (lf 7315480645)) (node (lf 2007251) (lf 972865489569316872) (lf 2007251) (lf 2007251))) (node (node (lf 1252047977422446598) (lf 5771788299) (lf 792724800862027814) (lf 1252047977422446598)) (node (lf 3959857203) (lf 1026943867054456872) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 1103512759985618956) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211535) (lf 972888579313844232) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 981894679258415176) (lf 122058139566174) (lf 103914386186381)) (node (lf 12953575611) (lf 981894675969933364) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 1103490771363348516) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 972874285930905612) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3482023) (lf 8191246163922941165590) (lf 1122439)) (node (lf 125905692565667) (lf 1117019160754192486) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 1026926275271098432) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609002) (lf 7231754255613330292744) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731789) (lf 109960223064104) (lf 828753601907441700) (lf 2214731789)) (node (lf 103915728511141) (lf 981879282806915112) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 1026943867457142880) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 828753600028393480) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458901) (lf 136348502523956) (lf 972891879862042662) (lf 12416458901)) (node (lf 12416508055) (lf 8264979109117012951084) (lf 12416508055) (lf 12416508055)) (node (lf 123709622493385) (lf 1103512760522489876) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195163) (lf 6493920523659648335884) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 981901276328181844) (lf 8781560015069509140550) (lf 2214846487)) (node (lf 35738356162593) (lf 1026940568519524404) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 134702523826218) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293511) (lf 909804097522712588) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 6125039689778361270292) (lf 286739)) (node (lf 53330676293661) (lf 125353654517846) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 8265042167208377647162) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 134705074077790) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1269899) (lf 3506557) (lf 828755800259641370) (lf 1269899)) (node (lf 26940786663433) (lf 774704904928591900) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 8412724213885960978504) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 6493929528659879837704) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 837764092583575563) (lf 936849888569327652) (lf 1543675923)) (node (lf 4228243495) (lf 1116994970222805032) (lf 4228243495) (lf 4228243495)) (node (lf 6510223377) (lf 1103489669972656136) (lf 6510223377) (lf 6510223377)) (node (lf 134156258083004) (lf 7453277314084833198088) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 85232590831888008332066826) (lf 1026922978950807610) (lf 7305766433879904206896) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 9150566939844758159404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066907) (lf 1103475377529241626) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 972862191302819852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3342687) (lf 118759605043220) (lf 1597587)) (node (lf 123708011454621) (lf 1117012563415990362) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778593349) (lf 9150566947541339553850) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798918) (lf 1103496271203270726) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253969) (lf 864776899690758172) (lf 6125057710773940551712) (lf 253969)) (node (lf 102816082665643) (lf 9150449837458353291292) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107553867) (lf 9150566961834990714964) (lf 6107553867) (lf 6107553867)) (node (lf 1007735) (lf 7674539163777948139528) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931262867980292) (lf 94567328989228) (lf 936838889426518052) (lf 10182836931262867980292)) (node (lf 11215841098488869093392) (lf 1035944469373550632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 1103473177566429196) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1035933474257109003) (lf 107764488405060) (lf 18143888236565)) (node (lf 12685107357) (lf 1116994970222805044) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034775) (lf 1103490771094913056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 738667311682322444) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 999880488116797460) (lf 10000375941)) (node (lf 15235080355) (lf 125353386131556) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 8412670166292385923136) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 16443441256) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 101165808025632) (lf 1302667)) (node (lf 11068532859376786292772) (lf 9150566931048665137180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436383245) (lf 125351439925334) (lf 5436383245) (lf 5436383245)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691))) (node (node (lf 1302679) (lf 123154362794036) (lf 118759605190694) (lf 1302679)) (node (lf 1466515) (lf 1035953265466703912) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 1103473178103300116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 936823496263729160) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682645) (lf 1026930672914726923) (lf 118760007335998) (lf 121506840682645)) (node (lf 12953575583) (lf 109958276907060) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457250336) (lf 118758262661156) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244351) (lf 936849886958714892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3506547) (lf 118757322981398) (lf 1122313)) (node (lf 1026915284114751620) (lf 136348770959466) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 954873077937373256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 972854494452875272) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 116557561364520) (lf 972868789983297572) (lf 5435957257)) (node (lf 103915460010125) (lf 1116987273641295912) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1035953265735155812) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 7453232278088559411208) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14564139157) (lf 900822189115768890) (lf 828759099868315690) (lf 14564139157)) (node (lf 12819161239) (lf 864785693569187884) (lf 12819161239) (lf 12819161239)) (node (lf 14564368585) (lf 1103473178237517846) (lf 14564368585) (lf 14564368585)) (node (lf 3326235) (lf 7305577262904345001996) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 1026937269984591883) (lf 999917877820375110) (lf 4228112411)) (node (lf 175926222913568) (lf 1026943867054456884) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013430876934635680) (lf 134704671309866) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457353) (lf 8781587004781436207116) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 7305631310497920057364) (lf 1106053)) (node (lf 10625756967207516225552) (lf 7114244107) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 9150485882748046737466) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1103489673596534846) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3020005381) (lf 116557292929035) (lf 7674611231267590848538) (lf 3020005381)) (node (lf 57727649128485) (lf 1026906483658752028) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 8486529204579442917448) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 7674521149379438624776) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 954857684640038923) (lf 1071957877390688292) (lf 3422773267)) (node (lf 11879702695) (lf 1035933474257109032) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 134704671031304) (lf 15101206735) (lf 15101206735)) (node (lf 1818814) (lf 8781442887394336833544) (lf 1818814) (lf 1818814))) (node (node (lf 120407194837147) (lf 102263641948218) (lf 891809490222497840) (lf 120407194837147)) (node (lf 103916399583387) (lf 8486529189186280128556) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867162) (lf 1103490770692259866) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 6272613637970259607564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7674728321559367811092) (lf 872488965)) (node (lf 123708011454609) (lf 1026943867054456843) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 9150593969139103825978) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 1103512763877933126) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 85770967367708) (lf 7305649331493499338784) (lf 385035)) (node (lf 837765199746654346) (lf 8486403079600620503068) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982089117834) (lf 8486529211176512684116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 6272613635771236352008) (lf 1007715) (lf 1007715))) (node (node (lf 117108525670547) (lf 105562444922932) (lf 1071946878650482724) (lf 117108525670547)) (node (lf 11879702701) (lf 125351037157416) (lf 11879702701) (lf 11879702701)) (node (lf 981901281160872082) (lf 1103490769752735756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 882780300735184904) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305635348) (lf 105562445267008) (lf 108864000032838) (lf 1279039888305635348)) (node (lf 864795044787617948) (lf 981890277923356724) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913148743045081579550) (lf 1103503965234642976) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424565) (lf 7674593209172499939340) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 6125057705276382412822) (lf 13221666949)) (node (lf 1351717) (lf 1117018059967332363) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1026926274868330560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 134706147213416) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 94567328481320) (lf 7674737335355692335136) (lf 1433735)) (node (lf 97318390292645) (lf 1026906484061798428) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495254455284219916) (lf 1008926170412744794) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 958565) (lf 7453223270889304653832) (lf 958565) (lf 958565))) (node (node (lf 14563860629) (lf 125351036878859) (lf 7453340380972290916390) (lf 14563860629)) (node (lf 1387172460461703188) (lf 1117019159478976552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9002984002601856041108) (lf 1103486372243030036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293461) (lf 999873891047030792) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 1035937874786959432) (lf 972891881875308612) (lf 6936696433977169445004)) (node (lf 12819325103) (lf 116555346772020) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1103475378334548006) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 7674701295563557027852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 6272613645666841002010) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 864776894657396764) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 954873079279550536) (lf 40136939708425) (lf 40136939708425)) (node (lf 893029) (lf 5903624711100845686792) (lf 893029) (lf 893029))) (node (node (lf 9731940489) (lf 125353386082344) (lf 7453250307880231714852) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 123151745187880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 134700107522068) (lf 14966989007) (lf 14966989007)) (node (lf 136905573990584) (lf 747672311913824264) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14564139145) (lf 954865384912748602) (lf 792726999885283370) (lf 14564139145)) (node (lf 104465954029718) (lf 8486403088396713525292) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711950553) (lf 1103486372377247766) (lf 16711950553) (lf 16711950553)) (node (lf 3473693) (lf 8191020978444014092300) (lf 3473693) (lf 3473693))) (node (node (lf 6375858207) (lf 1035944471856726100) (lf 1071965570348154950) (lf 6375858207)) (node (lf 106115691389105) (lf 1035953265466703924) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1103489672657010736) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 972859992816402452) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 720657311219318804) (lf 1597573)) (node (lf 12953329823) (lf 1008926169741606923) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 9150539925943575281722) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 134702925938750) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 85770966990876) (lf 936849887898239002) (lf 95118293082253)) (node (lf 10920940892388331913224) (lf 837755298369716252) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 119310502109321) (lf 9150620998433449492552) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906513073) (lf 8781325793804024987656) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 972885282657959972) (lf 14161191059)) (node (lf 12819226795) (lf 109956934729768) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 1103512759717183496) (lf 15101206673) (lf 15101206673)) (node (lf 3195139) (lf 936849886690279432) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 1116994970222805003) (lf 118759067811888) (lf 120407194820755)) (node (lf 102816351084699) (lf 1116987273641803820) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 134700510019610) (lf 15101305051) (lf 15101305051)) (node (lf 3375405) (lf 7453205258689818394636) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 972886381095862292) (lf 1409392645)) (node (lf 2885984291) (lf 123152416636939) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 9150620990736868098106) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 1103503968053215306) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 647199) (lf 1026906483658555403) (lf 7305658338692754096160) (lf 647199)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 1117009263874359380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 116557292929076) (lf 828759099599880230) (lf 117108525670533)) (node (lf 11879686289) (lf 1026940568519524392) (lf 11879686289) (lf 11879686289)) (node (lf 1531287650685304852) (lf 118756652048396) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3244301) (lf 8191246156226359771144) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 954873081225707592) (lf 118761215950928) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 105560230330420) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321375) (lf 1103478676735262756) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 765688909446594572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3244399) (lf 7674728322658879438870) (lf 73735)) (node (lf 55528894308389) (lf 126453166194790) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 981890278997311552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757367775272) (lf 5903588682303826657288) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695919) (lf 102263641554984) (lf 936836690403262496) (lf 1695919)) (node (lf 103915460059301) (lf 1116978477548781596) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 9150612001129799385178) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 738665112659066888) (lf 2007269) (lf 2007269))) (node (node (lf 12416376969) (lf 126453166161972) (lf 891803992664358950) (lf 12416376969)) (node (lf 12416606375) (lf 1035922479140732972) (lf 12416606375) (lf 12416606375)) (node (lf 65427317907479) (lf 1103496267847827476) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277079) (lf 5903624713299868942348) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 1117002667811340360) (lf 999906876395864132) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 125351037157428) (lf 12819325087) (lf 12819325087)) (node (lf 123709890961617) (lf 1103492970520854566) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 7674737324360576057356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 3539321) (lf 7453205266386399789082) (lf 13490069641)) (node (lf 10847144907794660253702) (lf 1035913683047612444) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729796874309) (lf 1026930672914841672) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941677) (lf 7305577260705321746440) (lf 1941677) (lf 1941677))) (node (node (lf 10805715081) (lf 126453166161960) (lf 765702103586127908) (lf 10805715081)) (node (lf 1433647) (lf 136347495333928) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1103464381204840456) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 7305676339897124077576) (lf 1007725) (lf 1007725))) (node (node (lf 972878684649324680) (lf 981886979388424203) (lf 7674737340853250474026) (lf 972878684649324680)) (node (lf 2039993) (lf 954857686116761644) (lf 2039993) (lf 2039993)) (node (lf 52232909840411) (lf 1103496267982045206) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 1117009263874179083) (lf 999913473465630800) (lf 14966595743)) (node (lf 106115288670369) (lf 1117019159478976564) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 134701986414640) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 828747003763834900) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p37963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e048921ea6c3019c02580808e9713dc35240c38e96030a9afc15f06f14d7608484f501c14d6e2949224a6b304249abc4f701c11c9e02f80c300be1c9a9aac2bb065d4d4e3f0872e896b104425a52b786124ada9a8c109269d1fce44187f2a69f024418a80e08e8b017c061874511021cbc03b800525711f8e19f80e08e93030c3a28749110221c439787e300ea001c22b534d81f64d2a25fc093097d4d2e035831701c14d260f7808726914ce602f9338a693044c0a45347905a218c34453458e661e6a391c0ed09ce1c8a9a0c4df00be10449a0534380be4d0623d8458a67f03b4276862b0e454cf699e80c28977024c27f84baa67b1d243998076a67717942905339800e01d23a7c74f01854cde02f8144896b198c25a53358b92200a391c29b08fa017c39153338e8a030a998c3870cc615fc61652b9a57209ea435c88910d61b0a997c5c70a214cb602f828b007601ca995c33d08094ca62e38520a64f03ac147932586061e42991c05f007a120c03a532187ce0cca960c5c90a211e4602f92dd105a1e4413c800f000a4b0296ec05f0e6e1d8496e531f85760d0a964c01501864b2438f479d905a1e72966c09125994c7612282f88fd31f4c3f4531b8fa220b43b6531980a20b8498bc24504d51d1e3a380c2a5970e1c06192cb0319200e061851110061d1298ac31b0d414c4e07d8342a5d34ba4109531186c61012987c05f01ca026c03a87330e7d4c36089814285530e1c154530b8a5216bc2c1530981120aa2983c32b07dd1f0644487c088cf01b427a841308cd1d0e3ce882d0e854c1607d82e906854b8604680fb05d24b82981c8770fb11bb637693018e0221d444488868f2b219c3ca472d8e5a204a97fd2610b99207e444881e90ef21e443b474d8e9a030a97ec5190bdd2036444880ca5f71b6c1a38356a5f308bc20252f7868e0d5297ac4f901c14bbe36d834725dd4bce155879981864b243cc479791021e5a978c2410c5a0a023c6c8710f194ba63c0873390e21cca96bc063051e4ba20a4c06101864b5c0a452ef86aa4a2c1c547bf91261efa976c09309754bae36d8355253a1bb2053c08d014d1eb63cc87ad065d4ba601c80728e7b220c39e52b5a56a0cba910c6c30e02488443452e180a2028a96ac08900c6090497082ab0f161e2644187988e53018c970471d8f121e4438e87290e5e1f9c96a52e78e92030a391c0c30e8a1d2438e87230e5e1f8c96ad2d500ed4b9643887e2a5c71e4441687e6a5c3090413d52df8822157422f52dd80e6000c0a147ad91061eb296dc09309e6038296cc72701851d76438875ca5af1d7443887488e4f1c9c3a547b18e521ec296ac00708b11d664408758a567018401d80eb0ed701cc06192b30e5d1d7e430876a8e4f1c9c3af8142a5a7023405252bda57a1e22968c1ed02854b3e44087888ecf220c3b352cd848a0ae23f0c8810fc14b2e3b392c991061d1a963c77d0429069e04781a6a58b03241a152c38ebe21843c752c1828601cc95fc759257b2204397475391061d4a13ac09104e94aee394879090a7222442952b98f22030c394874c84eb0c7c15b426d84da007413a41ab811e06aa95bc24104f106ae09081aaa56b030c3d592b391021d12958c06d082611aa957c01f006209aa916c04d245922164428700a55b023c0d552ab8d161c52945d28b0f7d093e126824f0da14aa636e83810de94a9e2b886f78dba0e0437b46f38dba15b4379472d8e5a21f2952c83325094a8e371864f0dd54a860c381b6a53f04ac0bd529d90ea1ed644487b48e5721dc39587d907d14a6e36e837f0de94a3e37384550ac1173e38085cf251e221a94cc24900654a5e2bc927aa52b1c2435052938b964a46406928f911220c2946c20f07d51ede3db83eb0e561f62945c8930f654a261ab92458e0249143db52878a0e1a82377c6d50ddd4a1628685ca90db21b436152838eea203e43c880e903b20744498770a503202c93fc893103949f60828342a4f71b7437952798ac2202c40bc893102d49de1d183a506a20ad293ac6030da149ce3ba927190f21eda937c34106720382301c02d005e180a936c25306420ad2935c3b30e1d49a618f82b2a4cf0c7415a52658dd6498e2e5926190ee21e4419525f8db2149429e525d803600bc222525b87460e9c0488245063e0ad292cc3cd0745495e04984fb083612fa92acf4b08f23cf2929c3ad074d1f2e06480cd0b890f06182833107821eac44087caa4a30ec4387524f80da119a926c7e5249721843af524981a6036401952478e0220fc922c8791115092612382490da1490e03684fb08cd490635086a9063648fe28280e0a47b07fc2e2523b970e0eb46125239818e035411c523781b608e291ac06702020202401c881100548ce2f1870ea463175438744b78126105425b522f89ea01b4247841308d148b60338103093a020225bc4f3096d48ae27a849708cd48a638083e9110e22243eb5227876a1c3a912c6fb096619cc2c092238e022074910c8931109487e19082b6a43b1bec33984b30cd1486e36a86ed0c1e21d441ec8891079486637d867b242f0b3c90ac7010f4a219c44652138df612cc2c345138a26146c0705211824e0692907c6d50cb61bc2906c52f0a6200ca905c6d50dde1ad41aa52098df616bc2948580a40f143490246eb8daa1baa902c455090d) (ReplayFast.packedGroup 6 0x220c3ac873aa84306d404d541f860a0f9c1df541d8dbe09c2a0dc03d01da0a6c2418076a8330c141f3874d0fa20efaa0bc5a703c1505601e847708b2504e9a980749fbb3fa43168fdca823080409081a2a81f163c908540d8aea17b2a05c09b277a0852a04c3e703d24ba2a03c1f3028506fe08d81f9037e068aa02c1a3034e049c2ca540380a6029aa00c69b0e1d4ffe2be85c48c6b18d436853fd8d3a1c4a9fdc70b0d414fe614592b6a7ef0bac387441f8b521c3a20ec41f083a1b42965c08906164b2a9fad2bd04f54c3698692c304f14fce0e992d2905720ac2da53f1883211121fec3fd0e1d4fbe27a8468a7db125423653eb8d221c4a9f4c319020a0fe41a153e78a4e16029f2c5af04294f8e11e932d27c34af413c53df80d2081c07053dd87f61c3a9edc04f014d4b1e3ac92c6a7b30c6c1a1536b80d24daa9ebc69f0e1d4f5606f8520a7a70414290869f24654f462ee8238a79f005c96942ad870e0c2c3b287972796003c15653cd809e4b4a9e2c0fb00a24f129e5c38703de06329e4c3b50cfe0bea9e3c31904164d629e2c2e9014d4f0e105923ea783103422b53bf80b211129bcc20700d24de29dec73d0efd0dae1b586d0a777140423753b9860618a4342523f864e48fa9dbc50108d94ed63a98130a767104c280924ea7630d1c1c453af89ea493a9d6c7b527571f5c1f453a98826493a9d3c41308894e960188446a7471b7438753a18e161aa29cfc55d02894e76209846ea737008c135539980a24b4a9cbd38f25ed4e561248272a7271ccc03b53918a06104c234538f8e4a1eca9c6c40d08b14e2e27a846ea713072c9695387808e4b4a9c2c5190d514e0e19382f78a060382179c2f70e160bca0e8c05101f20bbc0e880a2a703491c3095371a4fe16029aec05101fa4b4a9a4c09b0e7e1ccc039534381fa029a99fc41308914cde38087dd07d54cce0e881d30e1d106620c84170da14c9e0399321a57e4b42178c05105e1029602880a485e30bc4053530f835a4b4a3d6c301057a08fc3d682aaa5e3222c41a85caa5df041c29047cd8f121f32971d2b70f1e492c96852dfa5c6116296ac4f10d114ae603192b88e47022c39152c186064cfa38ec0650e394ace0f392b285530224154489389c64b02448c305264112d604584b4911f0c3c9a4488d80ca4bc2444c4e925bd221e042930e9107079c9b8488180da4d7243cc1e7266d21c60f3932690db13849a1486786124b52432c6fd25dd218e02a826a80ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d466d8df219b2334c6f90cd119ae37c866a8ccf1be433346658df219922c4c6fb0b11161637d85848b031bec2c046118dae1842309c6d70c250636043818c84f3018c13c42ab81120aaa0c7c087031d0646043819088b7019422d445980ca116204dc0850135115e032845688bf019422f445d80ca117213ec06304f90a06031828084f7018c13d427f80c609fa0a2c0610289051e0308146828701840a143598db60d621abc6db06ad0d6e36d835a8a871b642a145418db2150229fc6d90a7d0d5636d8354855b022415643898dfa0e222c3c6fb0b0d160e37d8582871f1bf41c7438d8dfa0e321c5c6fd07151bc636a86f08a7b1b6429e46158dae1852306c6d70c19183e36b860e90c321e4436481b90f2206a3f6c8790fd920fe43c883e90bb222444347f991121fe23d0c8890f411dce44487728e4321c4390484b90e2212a3aac8710ea920de44093328e37220438d47df910221723eec7df0fb91f263ef87c88f7b1f7c3de47a98fbe1ea23bdc7df0ef520d641b8834904b20dc4124813906e204a3ffc8370ffd1fc641b87f08ef320dc3bc485790ce215a424c86710911ff643387fc8fdf219c3f7484190ce2102392c8930e4921464498850908f224c42347d38fa62192427c7d3109d20be3e9882e90131f4c404482d905a218a426c82d10991e1e416878690572184415478390c21e0a38fc8830e3d1e1644187848e032244380488b911e1c02443c8870e0121be446870090d3222c38046c390de1b0a392c8690d85005639280148e431c8400a471f8e3e005238dc71b00294ba6075805f25d14dfe1c381ef06160efa9bec31f079a0ae295bc063256d4b46089806125a14bde36d92f6a6171bec985526d812249b2933c09124cd49a60489268a45701b491540ab811a02aa30ec6df0c3912e604984b8897b024c25e428780d60a1a15cc09105710ace04882b2856b024415a42b781220ada2aac6e10aa911a603684688147023405140a9811a02a230dc6df0c35188e36f86228c3f1b7c30f46218dbe18822adc6e10ab5155e37085568aa71b842a945598dc21562040c06701011bd636e86f4a423023c90841a5811e06920d1c08f034506a604781a888d701b4235446d80da11b2921c41b24854dee0259234a6f30c9c97a53778f02084a974d2e900e54dd615d826aa5af1ee43d2c8670f49406607692d683b30ec417a41d783b21c340eb4f9f9f3e06c40d78f709f3f3e7c0d99018a61b07bc031930c814b023407c80a488df01b423747cf8eba1f3a9b9c3ad07494b7696e87d1905a1f423fac7d30fe91d964408764a6e3043c0a1536f8c1233229b6c02f08951276017801b093a11229b5c1fb01c14da6018844aa6cf090c1385365829a04a29b1c24304dd)) (q (ReplayFast.packedGroup 6 0x9aaa85c6db12d55426046808f20ea3fec0da8f80aa0f507417d55058cfe0be2a81c675054e0e3c333950190ae1f1283bc86f108218327fec08d0122023c7c19077036a3ff2a7fc8570ccd50ae273942aa9fb0beca7dc019005209c2a7cd4610ccd53de37e885ca9bb1bf4a6e50a18f7a4282a7ac02700321b840a054f3844e100aa78c08d011e169c11481dc8e5b1cb429f54ef825a24d27c6c1b5035e3e323f1c7e310d153b6532853ca14321fc3754fa383663e8a817d02f214206cc7e854eb863a092c14354e9a646539e95f8142a9cb0c5ca6b54e3965a10bc58e54e18d621af42b054df8db61ed442e82cb06b5537633a82a7110a1efc1c454db84a2094c36854d981120c043a654d784860a1aa6ad343076a4b4a38dc063047a1c6aa69c10507fe0d0aa68c08b09d220daa67c30f03ee4b9aa66c0e901e2397aa65c203073a068aa64c105298f07f407054c5820a07fc07054c38a0611b2a60c315056952fe18a82d7048a0acaa5ecfd3007e40c2a5dc3eb24171f5c3ec87b510ee482aa5cc5f50c2552dea5180e1011e0e9aa5ac435085a2732a59c4c509823db2a09d41308ad52c608380f91ee5509e270847b284e1172a57c6630f591d0e15f809b0e864c22a56c1ed02260632a55c319068552a641a888aa94f177429054a58cc61a1aa51c091063e0382a50c4b71ee1527e2d181dea93b043c0898f5ca937049495654998e3e1cc29a2d3452611525e15f82412611525602c8032a92713bc3138458a8eb13eca3a5269873a49a2a48c2ed01f6029aa47d2710fb152361e3834b0741522e10685cca91317cc30754878a4a14faa42c8471075520e2d2870ea90316942a9547f8236068aa3ed2830a7d51ee21384d8944f021433b8a26a8f314b42a95475883611a2a38c83f10a951b61ac86bf0c25516e33e86a8a8af19f438754458dba51061da844d8cfe1c3a221c443003e1132532c813111529762d0852d0aa9292e33894529477203441e860d0d7a14f2513c43509b1284e296855893eb10ec2ad4993820a179c0ff924092bb21bc42b866a882f1b2c30e861b00b2105c222492990a21e7a462c7c324e24bea3fdc7fb0a7d22762d1819b0b2d1fee409887d0ddd1f8e407853e8b2717f42fd803285a314b42ca422d94ba257451d822d144e167c2dd85930e2508b6116882310ae1fec168438d866e1f8a168c8c50e2a0ee44ae8a3b0b7a16fc116882310ae511441387c90f4a22740418087010a02241c6899307ba511c07086a5067e0ca4494867b05a12316116882310ae1c4c3fdc0890d06487452e4593845a208c42b9445104e1f24043808b01121a0ca20866d0cea19c435f892914960e3c36f899309ab0eb4387422d810e08b42918a5d09aa484c51344d592ba28eca36822d0e261a44a2b889d0106022c04280890a66135425c859889ab14d438986910d261c5c2c982030ff603840d1851f073a17aca1b8fba845b021c045822d13ea50fc51384d5118a257451d946d28ae22740418597032e275638987fb8d261a44070821d0ee3147c2f544d5845a27d44ae8a3b011602143b885070a32275421684d50ff6203c92f8a12935f1a4c070477192ba28eca2b946d0bd608344d794710ee21c5a4d7c087010a1b7c52581b914ba1ddc338885728a51dc61dc895d1476515ca36945b144e165c043808501121c3c0dc83930ee2264c3df838c845b257451d946d28ae1b8438b83b9045a2314a38870f28ea17ac2f3820d07ea15a44d78a1314ca51de37286ef26074c0c1f5547592ba28eca3687130d221a4c38b9457113a020c28f80e10406165ca2d8a26845b257451d946d0e261a44349871728ae2274041821d0bd6147c1f180e0843b08b410e80e0a8e715ac2f35471810e022c042866f288a216c42c877b0ffe135c0dc8507041a17aaa37c13b0aa951163379444a8db021c04585ad0b76289c50985290b1151ae09681baa8cb1ea4169546190ae21baa2dc0870116161c2948a12a8af021c045859f0b4a289ca1f89f4a89f0ee41f5495d92ba19cc52e495d94ba1be4043808b01122574a2d944f0e02222c442877b104a2144334866b0d061af438a858728c2289c4d785a328c9513e043808b01121b6435586ad13ea19ac2d08859144e20942c3495d92ba297437c9457010e022c0448701110a1dec3e488510cd219aca2986830d7e292c38a838f0dbe51844c9870f289e26baa34c16f03b5519e38086af0ddd5196a2688c4a8c722141a387bf071d257636d895ca8c3021c04483b9071a0f344c9545f8ffa208aa2ec33d0d49516e043808b0f8e1f2441287010db21ab44fa85870b42289aa2cc347071d515e33794450cfa21445258a5d0dae1be44425455848a0ad2a29c08b0112510aa28d3010ddd513604380852899513e0438085075e2314a26c20f0371512e9858821289321dc377544789ee147c0705441811602243419440a88b022c044867d14962974a21c5f50cd551063348a5ca87f149c2c3543d80c61f9c97292bb28774b9c005827aa873022c2758836a86f023407c80e0a86b006c13554338826124492753bd84264ef404d543180a64b4aa17c387078950b602a8270a7a3041c9e8542b882211f4a14c459284f4d4c03b54258a0207e4a07858f045a17129abc1ff020e4d5a444c0610aba22249268144a84700fc03080e72842) (q (ReplayFast.packedGroup 6 0x581a8d6d0251cee11c403691ad0bb205bc2b5962d2bcd58ce036847b090a46daaf3d5e7235154f6a9e92faa36b05bc8da51ad88e215acb16816f235958b601280170889584679284751e314096b0890252c47588c22a8a06ac2358cc73b96112c5a01b40b7960aac6739dcb08963180da019c0b78f1aac2301b40338f3d2c5a11c406c80c700da474c2409610ac5b58b473b562f8d6a0d5ab16c47101b2031c2908025002e11142a7806d2c57019c8208f3cac5301b4035915ca08347a424291f09cef01b40338e771cfe410481e9627890a410a820d0251cee01b48209043207e176494d8a432c4b193cb11d5c3147139de23880d9018e39dc23d847d209a412c82785d90a41588601280172c3f15ac22256178dd63a1639288729cef019c73d8e851cee05d47414e8580ce3a14034820d02f6587c2ec9616ac3f019c23895b92c2f57cc740502588e2036406380670b8e143481296170a423a02b0bc5c72c2d587623a8f30ac3717d4338860eac3317e430e4f159e2a3bdab0bc47101b2031c81285212c2d1fc63f8887cac2f14340338f4b00ce1434b0ac16f1e3d584ea1c872e8fe71fcc3c5560d8be61832816c30f0f214096812902d0a1a11c406c80c700da58340b796118a4247a2b06c47d204a40b4286847101b2031c0b7852123f94096286847101b2031c812847d0a42412ab04c7b506b5409694d806d00d6409482182932c12570c47e56098c9e2412816c50d08e2036406396090a4240b2b04d60902d2143423880d9018e5832b07d1b308fa4712b04c06900ce58240c0560d8a4246fab04c471253615ec2a79608ac17582c2418477236d582e8d2847d235d582603684710a1a56e4b03d1b108ee46a2b02c06d00d6452414991b6a79f031c9e7507dac0a41f40d98f9cac0b06d40d78f88ac071d640a154578dbe515ab00d29b0af557fe01280170cfa111aafec0d9004a12e2afdc8752bf31ed41aa554384be4bda750d5430de139d672f8e771cb206c473a4e5fabf2397c0d98ea0abf306d40d78e5cabef579c78d55f580da019c78d84791e4957ce03680671d0e11e473f55f1a522150aa14c013000a50a2af7c06d00d2019c74e84791d2957b61068178abaf0ebcaeb55eb8cfa186aaf4c525251d579e23d84812349579623d84791ead578e340870ea82b1034a0a55e180da01ac0338eed21d343a414a9140abbf0a241458f12abbb54dc1aa55db913e083c86c4f5580da019c7aa862d1e79576614092c302893c561448f14abaf168c0cd81da9cf318ac73c55d580da01ac23e829322b5574e1488ed0aba30f34ae7c3ab080957362e28716ab97168c38755c9aa224beaae3c06b00d20f6c1a58378ab8b01ac03395c52b8e43b687682931db1571e0358067051a0a6477855c580d6019c7a79169051644baae1c06d00d61a2c32255c185163d3aadfc06d00d656f62fc8642ab7701ac03483d106ed56e606c80c70a41541e3839506a6731cd43f2847b2672115aa0fc1e9283d56de18192b88e3b1c7413d55b585720ad4ad9c34b2b630eb41d155af847a0c4413d5393a7262012ad6c50308d10b7612582dd24cd1d0e20a84be8e83163c956400f870e0afc3a0818d0006003c3a147418eda1d7c3ce87410552001404d55ab8afe0642ad4c089010e3c0c1ce8eaeab4f07dc18983c48e870c043a155a583da044c0a255a388461b42ad0c59124ad567e1848280ab3b03dc04046858f261f4c342559ba6061bc20e2c1c528fd56661da81dd282e046c956559789fe108c25c559590de564e42b8664ab234874ac7c8571045563642887b2a91b0eaca46558b80d60a1c01480e0ab1321d441e860c903b20740dc5587813255b2ac2c3ab0e1d560e3458712ab031b8c37555778cee55da9c5c4a7271612aaa36c811102a21043de946caaff17d4306557d8d661ad4a8a557b8b4e17aaabcc3d10e2d55de21786550c194be638592f8aaeb07f4a51453b8d7a14ec30955738e161c240ee93dba7b6076aab8c5f90c3555be32585f30cee183426987ff1085136e43787fd09b510de21b843f006555b60de92830a814db600d936caad719e412e832b05a955a62b58a5caacf014c05555658db654aaab1c86924e20d52a8cc08d011e5462ab0c43b094d4fd69fa8076aabf1a2c350555da2f63f4c15f918caab70ee49555559858a3ee2aabc5f30dae4882aaac093011e168c2cc555388224b22aa8d4a90b99553e34187188d871b0caa6c8130a79552e2e28718aa93026416955478d0655161dc87149fff404c7ff81b11ed1550e43a87b525f5550636a9450aa7f0d5ca9ec7bd10fe1bba497c673125d54ee0468019012200a413882faaa73023404882f905e61a04a7d553790821ee2a82c3b1011a024419e9504aa6b023404785a90276077aa91c3b3011a023ca9155338df2266a7fec59f1ff954c693892f6aa5f40340d88f60aa5b54b447d864911fd54b63288657149954ae92292f6aa5321d4a93c7b525ed5496a92825b04c223eaa92c8dd04ba2562808c5f50c1d3ff6049808f0b7616627cbc0911ffa3e5c0d881b320213e5e7fe808d01223d940d78f96aa47169c11781dcaa4312cc332551f89661602a8ec5270a7d543e049808f0b42543aa8dc7bb1026521aa8cc22703ad545e259866aaa2b14fca89c3572a231ef440a550f8a5a166aa86c0190052) (ReplayFast.packedGroup 6 0x1b403381751e791fc6033806d0fe23cf2821ca5d088940fe01280170b4a11123f8c7f1207e15ac2388025002e111473f503f8fe2019c0368d110aa204ac23880d9004a005c81f85df0ad611142268f2d1cd212e42648f38a07f40fc033806902f540fe033806d0bca3cf281ec215035a06d49698e688fe311c406c80c70a42019c0368f1b06fe019c0368f3b1e3601a474a8f3d02ea3b0481e85c90abe290c3f884271cfd40f603680671e7a1544095847101b2035479f929b0a1a17142bd8a430a5a16843728559084e1fc6b1286eb0fe2122a81dc62b05220c0c078943d08be003400995b6a07301b40338ebf1d8a11cc7604e7f80da019c73f8f2d1e7611fc7a04e7fa0563cdc2398f4e9cfb11cc7784a079cda11cc73348639e1611cc7884551940e1544036806710c6584478d4863940e218c03680671cfa05bc73f50338cfa40a2749c06900ce3a4c2398e96a05711e4b0e502988e252d273ec551140e39f44314f5580d2019c74984751d3939f67aa806708ea39f27aac06702de3a1a73ec16f1cf9281e8148483140e40ac7aa806d208540ae2a8806d2c1540a6503855110c601b48d2816f206539ce33e9570940f11f423b855110c601b4b05816f20751546431855108e203640638025002e281c222854f1ce611ec23e904b0ad61482739c06708e2009400b84450a9e036406380691ce657cc743855d1d0214842b48a190cb623c27fbc06900ce07ac0fa8e889e47035c06393dd27ee0d0a503c06d1e46281c81e806d00ce589c73f4a07940e3d560b788629e47218c789c4712c42470a782c0d500424ab475dc3af0349281e2388025002e281c2224e7b8f7a0d6a503ca0708e2218c2a78e7b20263a462f295b89cf701a403395ec940f019c7898a071e3e11f48e04a078aa23c4c782806710c616b423d8e7b02d23aec2e485eb00ce01a45038e908b6b1d8c41785b49e2701b48d8806700da58cc78d4f0588e2218c741c025002e152c222486390c611c40128021002e39dc2d385a5088a05047414ec78dca1bba73bd1c31ced3a0e03680671d0640fc23b90389cef01b4461962a90c715442d688631e263c147aa8f231cee179c0b38ec69e473c8c03690409e4701ac034847b22ce41ac8f9919a9e2715442d6806920b6470c7898f231fed3c4e2a892030aba218c789905b238640a489491db205540a62d6806b1e4640a2901c55120b6470c2d69202a4631bac94e8356a40701b4791903ea31703b41478303106e0524397800300e5416e789806d10c6154403580692366416c8a7918b23e715748edc28f11e13c4e0338f211e26470e23895b89e27154478991298b5a3c8a431c06710c63a0c431912908fa4132894c06d207d3d560368f13207e11ec8244f1380ce3a0a431c5510b5a008c7898f551e0a179c431816722523b1c73b5129a35a0fec06b80c700da58a4894828b0686238c47a83b52bb53d560368f552c1e16b423880d9018e059c2f485209eab01b4033869d1e7a01ac036864500d2019c74c8ef31eaa15745084f1380ce3c4c78291c31a164f5a8e1c06d2c1d3c160368f05236611ec8df4f139e261542461d1ad118543668e9848323e140967188f1988ee11f48ee4f138b5a11c403681670bd256e4b1591ad1d8f01a40338ec71e963a642e48a078aba281a73bc06d00ce3cf2461c06d00ce49547a9455188e239dc8128f191186436423d84770aa248c4789847108f611dc2a891f308fa4774aff870f238601ac0118863226643848b5803b051603ac039872f259e1a74901862d2b5d15462a891db0baa475a918c8c321b211ec73b90251e3248c4789cf13237d4c9612092b8a46339dc8128f19118643648e1847d00d601a4870916b20de21c48cf51c38bba059c8e151f3a9c2389a8d6c47d08f647f286cce77204a3c6446190d900da11c48d991e9090246b48e950d99cee409478c88c3246211c4036806b00d217542ee906522ba436471880eb03ce47c4241829323a657fc38791f3264a46528f9c06d0046218c894803b00da01ac8ae829300e61cbc967869d23e618a4ad7472986121ca2431c2e710c54f8e14593e2ac2b0ca414795e0a46301b48f748c39e32409473b806d00ce230c79e8f0500ce11c47a584731e6646b62a88f1382ce17ba782c0671e41230e8128f19235a01a403385dd0302409473b8f19118646b248cc3ad0345230e06c85d500ce009468b844d1cde230c79984b909923d1a461c0670baa11c468b844d1cde009400b84471ea61754b0a85dd00ce3b1c0358ef300da3cf406a862b12320eb41da81c51d6206c4adf88c29233019c2ea96150e1617747638d1701ae031c48c923106863c4a48cc06b00ce3bcc0368f3d01ce02140348e9903ce035c01183030522246415f82b51e09246602e8919256958560338d1700da3cf4238870f1ea657fc23a8f32889b031c00b94d5089a4d0ab03c2892b6d3c4e0338f12a463019c91883fb1e25538601280170dc21b7c22451ad80ce3d422a8c025002e15442224f2382ce17a278cd0251cee019c8d68f190bb205bc7914f199cee40948d694e12c0e05bc2b5847300ce3c64238962cac0f39dc8d680672c2924662298918abcf066c1a583a2a96b52d421789eca9c346b4b188e76a36b538431751ada04a39dc8d684770902109c03695e70bb246d2af3c06d02de)))) (q (q (ReplayFast.packedGroup 6 0x11f42278fed036a03ac01c805d002e008c441875b0e7a4dd404d444f81d611f423d8039021e01ac02e8eb122d2113c8974eb181d611ec0358fb71f560a2c996872f0eb24b3c1df8879280e3fac22a8fd72b5e1c447f747578eb2220a227c085089d114623d847d21bd113e11e8451265a113ca4c471b847a1d5a228c23d05160214072932d0e5e1d64967871b028a114405e827a9cdf16cc2388e831cdd39de406853c9cdf028c23b847b08fa4762461c8eb113e04b446c48b7a9c238922d9c0a311861544095806900ce16cc0bd45b5836a06bc7c745b38aa239dc2ee85c7014616cc08785b5014611f490045b583ea13b42ae85b5077d20be14483ee8b671544095806900ce05ec05188c30146154423880d9018e148408780d5018e019c01080170b8e17747a881f509da15741df8763045220bc45b85b30afa069475881b325a639ba748c6cf06f1142e74880670a1657d478f4787abfe036406380170a42535481f870e8eaf031c0128017088e029c7ec860505761d5c3c382649fab587c2904e91814611f423d847101b2031c036960f23824cec7ea450b9faa11c406c80c72676019c2a8812b085301a40bf43bf83ea4e7a051c4290a1601b41df80a308e2036406391b7090a4cec8d844298aa201a41df8067025605fa1dfc0a30a16154403683bf1d2246547488429014615447ef850a9fb3031c012801725a611140d68fd89fbf3f7c095847100da410481e80ed01b2031c036806b00ba45748f1830320321cbca538fe123dd40f60128017208612da7f0c1f529a13f7e036806920c93e76162809a9d2305d4051477f83ea050a214c0a30a1601b423890d91d221e6a1dfc77f077e10a23bfc47100da1dfc74895ff0f371e6c240848323d91e6e8e8848523a91dfe238806d2bfe4362214c06d025611c406c80c7004a005c0ba904121b214849e98445088e178c2aa86cb0c3a0b9c7e143bf88e201b4a708e3505db120c71040a38a161544036806b0efe433485f80a321960efc21482ed05d242dc14580c7002e4b4c0368daf08e2036479185a70a4223d428690d68853031c00b80a6877f01b40349053021e01ac85f803908e2017401280171f3a021407283bf0f361cfc04d82bb1f8642dc996823d0e621c7c3a984290262434c29c84448f3701b47ce80e500d642fc01c8fde877f01b47ce80e500d2414c087806b217e00e406b80d5018e00840d6907d03460e0c7f090d103e60c3ca0387910ec20a2c3e890b7077e0f941a182bb05ae1e6c8634fe1804203540d1838301ae031c03683f72996431c98f879b80d601b485f824106120394984879b1fbf1ccc039829321b5028e2a8806d00d21dfc829810f00d642fc28580d500424064181872f0f2e1d64a0390d11fbe06b40518f9d20fa532c0d190c70706525a051c5510a161dfc0368fdf035a01ac85f90190e6e1ec4181828f01da031c00b935501453f7e036806920a6043c03590bf20321cc43a9803908e204c429c962d085a434a7ecc53902611dfe3bf850d0a1612142408fd90aa203ac01c847100da009400b8fdf021e079c10a87810eaa04c429c844523a93f7e036806920d11dfe7ec877f0a161544034806d20c6043c075803908e2009400b91ed090657548e88073088a1cc429c93b49fb31dfc285855101d60354063806d00d601a40108017035a06d40d78fe122b6418c7ef90a903ce028c0d182bb07063f6497082db224e45fc996823d06124d127ecc06900da418c035915b23263f6414787909fc315440d6850b090a06d403693cf1fc13f66036802106060c3c184918f299645c27eac55102563aae034806702f1246606a80c70042005c0e3891901451dfe3bf81e700d201b40f590670aa2019c09591c30bb205ea3bfc47101b2031c3bf85208fe30a2c881477f8a1615443f887810efe1ccc036806b1d563774226915c9d5703ac033812b00d24cb4734817b089b177c2264e6980da005c011941d1b8d1dfe285855101d600e43c0873300e6141c095806900ce1dfca0b8e6902f615ac2bb88b5116e2334372865b0dd621ec3f7842d090d1dfe285855101d600e43c0873300e61dfc39e806d0e161c1c3868eab28420aecb028fb31f865854af0932d22053f0e00b939a9f67035c06393dd06853aae036806b1f660a4c7f047f18b8e142c2a880eb01ae0354063806d0042085410b81ad036a0f943f8907d034639a41d683931faa0f9c1a18fc29cd303540d6802100da154428587f120fa06942cf81b508e239a4aff8fd909063f82734c06d1a6e1c3a3f8c1ad279d142e03680670aa201a46888f1b1d2a043c3f88f3d20b63b040f381450eba1e042858eab1e76177c81e80e71cd140f62ef85c700ce01b40348e9503ce344410a81b51cd311347344eab8b8e019c03680691d2a079c08781450eba1e04063801701e640f2285c06700da01a474a85511e361fc482d8ec103ce043c0a2875d0f0211c4adc8f3b01e6143410a81ad036a39a4033806d00d23a540f3810f028a1d843d880c7002e028c15d850b22ce3bfa285c0f300ce01b40348e9503ce043c0a2875d0f021d6c3c4806b1dda03540108089061209040a493090a160e0c10a81a3035e3aaa8b3c0c7002e028c15d806b00da019c776912905b63b547868289060603c41975129818e005c17080a2a0d70224120871ea0b7) (ReplayFast.packedGroup 6 0x2f2c639812d156929ce8d6904094e310d465e4863806e218a3a0c1270e81281e03380f7247d246607b9386916f14b42cb48b58da2106444fc6010065225e125926690c703949a447f1a1d20a3c3f848039006218c542825f1515218e12d825d152d200e5388a7d04c229ca3c3c67f068515462d394408a170c5c1434397860a03d440141318cee183206cc6e30be6562437540a381b204c40518069072e11f4837439780d2019c74c40d9872e01a40338131014611c406c80c70a1615442908e968aa304c4af7450b80d211ec23e91c320d911360da8f9c872f04c428580a30aa211c43c3839708ee11f4431870b0899218e43185df00d21c3caff906090c701a4a708d78889b11f42ec85e500d2113443181eb20e1218e0349054889b11f42f28069089a4152228c72f00e5113623b8471089a031c034801729aa58847be444d81d61c1c01c85df0b8e01a403581b5042a502c3c082bb0e6601cc7d98fc3089a0a3c14a9056889b11dc23880692c4241621cbc78700d2019c09880a319fe218c16f8451072e396c034806702621e1c2f285d91d363fdc74485c70aa200fc07381b51d3a113415d940a889b019c098806900d63a34051862b09da3f0c745828d047a113495c8e8f06221a7474f486388e257fc7aa478788e2028c098962100d23a4c23b847b20bd1d5e293853c8ea7203441885d08b67149c73b444d847a581a159c4c51e9104c62d982b308e2009400b961f02610bc639586f082631544051850b0b660bc415995fd02621434b11413188e2009400b844702ea043c238806700ba009400b844d007e3c4c76281b5088a14e409887570ea11c6ea5485d0889b11c43c3844c88a717649ff444d88e205d40338ec51cda11347888e8329c2005ca488f22889b11c40338f4509ce022c0358ef1021e0c0c44b855d1e9a588474194e101b2035406380170b8a4a6c2bd85450b36029c48c95e285d716440d242b3abfa0aca16fc5df0e1d0ace05185b305e20b7c22682eb0a1605d42a8810f00d6019c02e82b308a6139c208871b1dd63afc785830303ce03c496c471b821e01ac033805d00861c6c75a8eb91d7a0c0c0f9940725b21d6ca66871f20d608f475b93191d651c6e021810f00d6019c02e81e70e363c247729407061e1d6c96c871f20d6039c11e8efb1cca4c64768471b83ce043c23880d9018e01ac033805d01e21d4c77483e7060a1c6c99482168ea703c40f3810f00ba0c0c96c445380ce3cbc23a8f488567028c2d982f105be1134175850b02ea154408780d700d6019c02e80230ea63b0c7778f2f1e1e079c206804301e20c0c22987670e7a1c7c835823d1e023b5c431926905663ab41c181af2959218e15d82e1284239aa3a9c50b014616cc17882df05d61544063801709ce1d4ca6a844d02ea043c23880d9018e01ac03385210bb215ac4318eeb1e163cd4181855d1d7e225e0f380f10291218e385870d01aa008400b80232052218c78283930b2a068c36583b5112b09ac31048638256019c72f81d7085a22d23a9c0a30a1616cc17882df05d611c406c80c70a4205d403385df0bb215ac3a981e703ea3b223a9c7530e1e139c035806720663bac75f8f0b1e6a3cdc2ae903a8ea7019c36f90291a1d1d1e37086dd0af511363a3847101b2031c03385210ad6113444b842d1a1d1d1e04280671cce11d47384397810e021404480d701aa019c010802308a23974731839705660ed40d14451818e005ca6a42df85e2028c033874705be02140438a0712323abc2398ea885bf1d1c05182f108a2019c1758863060616cc2858175207203c40f38551021e017422988b71e620b7c206804320d50b7e033805d1e623c0c20680430e3e08f476c82df1f851d1e05182f108a2019c1758863060616cc2858175207203c40f38551021e017445b8f31081a010c3a387530e36114c109906b0e3e06b40da8f03047a281c8948ed88ea7019c0118089112a3c0c9be84048e8f114418180f101ae019c01183e71e521d1c04495a905723c0a3a3c0671e62010c20681e708a2043c02e84530ea641ac781889f085a04c2229c75b08a61d1a45bc0a305e2019c17588630b66142c0ba903901e2079c2a880c7002e143445b8215035a06d49698a06916f01743c0875d1105227e0338021035a06bca658eae8e371e043be875d106e114e229814485d70bc42d9850b014615441758e7e8d3f06d407393bc88a301ac0338e7d1dd50bae23880d9018e1c6c0338471116e1a7c0ba845101b2031c9eb82eb0aee1482175c067116e3ecc06a806700420aec1da82eb075a068c72f9423113e233432d8e70916f347423a8d0e88a3019c75f84751d950bc617885b31e2611423c3c0d9018e009400b8fd488a31144051847d08ee16cc285817521a91c6e2ef852088a30bc4051847d08ee15442d9847101b2031c29080eb021e009400b85c70bb215ac228844503ce043c3c3875d0f0208540da8fda88a3171c0f380eb018e005c38d84510f0f0efc8ef471ba9c21e1a228c75d0f024c3c10a444f810a022c7da42f1814611f423d85510b66142c0ba806b1cde1144227916905e211f423d84770072043c23891d92b8a1c6c89742f180ba3ac4238847708f622dc23e80c705e246741748fb29d63079c075810f20320a3c181872f0e661d64967887908aa114ca1d444f88f6)) (q (ReplayFast.packedGroup 6 0x3ece0fc80e092bb1be44ae4939814624e27d5c8750dd53e960968fa29163028c4584fa38a863e76a88835a937f028c4df4f358dae3cd27c8c6e528913e3e19086a29f13092c18e82b89efb07e411c4f358df219c479a4f558dbe1c3a7a8c53f1e931b041ab4f458dfa518a79ac5f512b93cc698086f0975b1bf437c8bac9e5f36d42e48e4c9e53083c38d4f238b4e5662007c305001d3c660f792ca81b3192406c444d81e21132789c7032a0d3c4607793389e1f10bcab74f0981ea0cca782c063299d3c0e0779426911307d44444f01861650ba77dc30f26190ffe08283fe9cdf19c47374e6d8dca39b2731c5071cc5281e0468a069db3018c8354ebd88fa40aa75bcf1921b13aa60f895aa9d3f0c64a644e9b807e5082154c30b0551224e0798892912303c444844b589ce12d2446c30d1119221e01b88869237168c48d42eb840a0baa51bc6712971276e07e94d4925f07fc9e8492181f24fca441c0611105243e1d592588e8308143a048d58cf624ba3d3c6fd2a65113e023959c81ef0814a0740b9889e03dc053409d813a02e4042808b0cfe19f42b687a704da3ea23d3c67d0cfe243a26bd2ed097214b420a8558817302e404e8085011215b433f867d04da243c7d240f7803a007c15a80df097102e62b680b90cfe225c26b87a701be0c8425c841b01ed1e9e44b82b5006212e427f84fb01ef1be4337808b011219141168ea90bee19aa055c62d0e3902762b680b90f4e276c07e870901f217ac07b80fb0196135c33f866f01160214044867d0156027446a9185230643242e489211d3628da46ac0cb09ae225c15a82b7048a2352400c6bd0b0d02ae056800101160224ab380ab003a014415a918521ee45f478091832192200424089e9a726224a4edc4d70cfe19bc33e80a700a2011c05481ad0df21b6c0568001016a021c04580850112276c8c2909521ee3c040e08801219201cc39a8783042a172474f49db814e013c0288047003a02a444b82b5063e0c5448781ad010e022c84391051dae4084875911903820a3c73f90b89237066c2cc47a78ada02e4384891b019a03f497684b90062007c20a84210b2e19fc22780ab038615642b680ab0cfa09cc3d3491b8e1219fca0180a9014e007400f8051123612f425c80df09e60ad43d3c7090cde021c044867d0f4e243c84290fd21f207042f590b10b9228dc21a89e8921f3b64400c25f04b624923d3c0870116021404484d921221fdc400819b0f7e1ea4753890e89af1c24337808b010a022475e867d14a20984169879f0f4e49fc3ff84d909ae109c21a842f0a0e27e44ed8641147e15bc2a9852d142d3a9e043808928b1246e00f804f142612f2320c7091d5d113e06580cd056a00c425c40b98ada1c2433780870116021404485ad01723af433e8a5104c20b4c3d1879f0f4e49c493f87ff0b0a13645158427086a27e42968eb6817315b42d686db0cde022c04280890df219fc05c844f1f76190412b805101561c04a32891a8c83022c04480851f7619f433f90f70c8252448c380471e020a6476c4e998a020382320c089011643dc0428fbb0cfa19fc8b98e9901ee190274cc0850112022c7dd80a7008e190678082951db1113e05c856d0cfa19fc0458085112e190406582b5056e007412288d501f63f9c2278fa9051a3b6246ac67d0116021446a844f1df63ea246ac67d0cde021c04580f701563a640e1839d11a919062b6867f112e02e433e8ea70c8209b47814641810e02140458f8b040a225c227869b062a3f9c7f482b50c52008c129822d269e14043204f03810a022c7d4844f0cfa3bee7e282891db13b46282832101c13a9e44b867d0cde021c04580a9014e00740238051009e0ad418f831511aa3a6684590871da23b6246ac1ad0116021404481c11d4e3b4447c88d51d323b6647c826111a93b467688ed7051e4412768c28905163c3a753d0eb22ae409c8a190c11dde0a5473f40b98ada19f436d867f0df219bc056800d000202e4043808b010a022427e84b925da00c400f84150846106c2c882731da23e0c84290912126029c9a1949101ee425c8468ea708e60a5403b872f0fc211642fb895c9da3021c0428897056a032c19080a71f223e247c0862d0c8e08b2764c5012865246e384866f010e022c042867f0cfa2494a2988590ffe209426c8585084e10d448d89170a5a3b0e09d85589d7b19fc4964a178116285c9048a2a921f0214044898d121e3ae613082d29d6f1564758c12b06b53abe2b385e69d5b21dc3754ea98db6518274fc86f0ffa135a74dd45304c2519442d4e9985a624a4a29496386960dc24a8c6e50dd515b6384866f0116021433e896312ae514c42c87ff104a1364217893b1d3225442b6894b2412251a2b6c7090cde258c33e895728a621643ff808b010a1364217893b086a2504213885510ee14b42a9856d12d23b1c4a348db84ba236a74cc0870116109c21a89410ace154c291852d0b0e252a74bc3d10e293a4e326825d0cf25222747c02d003609c23a4c74900020034a0943ff87fe08e2745c0ed0e393a2636783749d074afc03a4e7f8072502238ed4290e3939f6120959e9cef01540a04e6f886a52e2736c5250ac939ae2da8fa32105399e2d285549ccb042408285ec9cc711ec3cd4e5d8bf218f2539ca7324a9396e1d382d724b52a2e5398f52950b) (q (ReplayFast.packedGroup 6 0x1be466e54ff90de17d4a7f56598e2a141438b565789fa1712b2ac4ff0843108425f5653ab1e199217bc06d05ed558e1309562a89f16b4a278716aca315c493d564f8966134aaf6c4352bd92e663398b98ac9b107423750b78dae42dab25c6f90db2491c73756498c36591e02c826aa63f1be498f544b8dca512ab22c579179d590e06e8520ac8311548f8563f8d0616b4389563d89fa4bb2b08c1852c2158ee93f8582a52710b428692930ead58e62bc86f6ac6f10dc30d5635805a00c429b546982ea51a2b19c5230b3549de1e69276ac6313f425c562f885a497a8e1c5ad238558b621395eaac571a4428a86a0ac530914a6056278b5a1c5ab12c67d2c31588e216850d0a7a134cb10c7fd1021587e33e8622ac3b498c37756178cf619cc5bf56158ce619ec5b056118a4e484ab07c01d00621112b05c3af2c0b53340ca9604ac0f1bec37c8cd6ac0b0f6c8748b8d8e2a1a442e245b38b662e32afec6b323dd5146a3387bd06aa1aec35a9450971b19cc5c64b938ce619ec5c955f9abfa57e2affc673196557f63278651163957ee35d8354abf331d432d8b2eabeb1bec37c8cacabe7096cab155ef86560fa2af6c52523dd57868fe90e10b924802aedc351074157560478029285d5716976928b89fa4a2aadcc6fb0df22faaadbc5af17c53cc636a8f30ab570e8c1d2809106a156a6047809107490d461a883530065077e047808d03bd49de1d2809124ed4a2636d9288ab470f34201559f8df61be4671546790fe519a93bc3cd24ee0e94acec3210e2956661a583db28760de2acac0df0b8956261d0926d0da155be442927f2425553620a84b8aa7f1b7c1a885fd0da154ce339867b173d544e1d79456aa0f08ac2024b8d8cf62e329d1c67d274553b612d8354a9c30a0ca6ac6430c7e140c92754cf849209aaa66c34b07b60e8aa64c34b07b60e8298cc6fb263152e642e94b58fae0fbaa56c20f295351740de54a78846186aa4cc5f90c3d525e162835a8ac3158440d8820a9231b9486c4fc39f861abc35d953ea8cb486c43a86bf2bf1518e35a95dc8e570ee439554618cfe1352a2ec6db0eea1dec93887010d760d5aa2cd5372911514e2948580a8130984a044ae984c2097c5745449862e1a8aa21c5f719e15106130825f15dd3b0e2d48ec2a877225c1d0542f874e0e8c18f82b49f871b547e154298df25502573c26115cd1bb636a86eca84f4bfc377540990d249c441f83592812184a320c5190c813f0e86c88690d6a3f0aa10c25b168d502e27f8718a813109c0958558a7ff15bc2aa53f78b4214b49f9c05900aa156244ac67d11294f7633a832b24514f5e33e86a0a7a70dec4b153d18cfe5172395c72b0dd54f3e35087870d4d4ef61a583a8a76b14a4654539baa9a210a9c9c527270f14946634ae384c2097c5715375886a40a29aac67f0d414d26923957ea68b089c0f0533b97fa4ce63288afca62b1ef498a5329907e1f6298fc67511154c6629391eea62b1ad41aa530f85420bea986c67710b94b2e362863ca53b15747bb528b89fe1c4a940c519281949a6a898542a4cf04b48ab8a36a4b31b64437523f88aa193c91f525587be1c5a91fc6ef10f621243175203aa6e0d6a8f9d3150d5147be36c94eca3c70d6c1ab86c10d6a150430486eaa3b71a0caca51d58dae192437651d18ae649ea8e1c7130d0619928d6c3290d4d108621095a2a34b39ec38048958062007c44a519d813213628cdc1090685465628c86a0a3270ebc0cd85970d8e1c3a8c7c3ab069649625ccc6770cf62e628c3c2350bd13e3e15a83151f1d225621184151129461637190d8a30719cc8bfc20f266d455e42188450f7a204c8ab8358a2fb1ef43398700a2e304b482051678c9256028aec4f30bcd4106abe9040a2b70bd417c805125a603f435451578d8215028a1c5070bcd44a61dc83e8a24f04b4abe8a8a9fd312e42798fe8a233097ca44510386f6100287ec3cd0e2d43e627984b8a1d71eec3de88130e021ae42a040d98cee0362874c3db0e2d3d267a48540a1b31b6ca28502b8ce640aa532ca650a85434621a925ea1972fe4864c65715f9431e20d84fb0971430637c8673245142fe37c867310b942e6338885ca16f1be42fa86712153491c30750978df217d43389594a1274a0ca4350918cb6193c5a74a8b95161bba846c13526c9421e2e692610dd5420ea388a36a0df1b5436b8bfa93bf028c4ef49a38146268a4ecc0a313b141ae36a86db12cd41a63729450a0cf4824669506586520fba831c6712885418610c80e0a0bf041c0ee505b8df217dc3719616a0af204c421480189fe0c8482b46ad90021aac356866b12bb563c2c34801910a257493f8800a0b3108c20a861a84a7094c122861ca0af0ae401884bea0a70dcc821c20102420692820c6ef1ea321d43da880d1ea140feafd86f0a07b2174434887524e258bc375503b825a40e610781bca06729942a0502b8bee2572545d60910e929ce5398a8aa053149c814943e9f3b3e742a05029a50214f2813c12d1599408651d8874a033097c5ac4fef80b209c27eac5251fa93fae00f82709fd313fc35247fb8a4a1fea7f0c33b05f93f7ea2c928b25ed3f6e2fb86e70e493f66218925e8ea704b41078753290d3f5e06b80329fab04b43fd4fc5902621f495147fb8dca1fea7e1d27106ad3ede36a86d917b1) (ReplayFast.packedGroup 6 0x4a5c4e440c38e5a1baa02ed5c314721b8c4d68fab2b76570c4d686d501ae031c4d4805d0686247c1958e012e150176ae189ad14721b8c375887f0fba21ec42489a90f6a226c036806b00d2019c02e867f22521a0c51e85f70c6218bc13b95c7130a253c1bc83b90e220fa41f5832d051e08347ab8ff71d3a13b441580c2929f1b344a792f704ae097c30e8a34a25319fcae189ad14721b8c375887f0fba26a4351832922521c52bb1c67f067a1a8abb0c2a12cb956ee1bd95baaebf19f4ab8c43b2ae15c9e31d96ce889b00fc2264f09860e3c22780c1ef1e015a6e338969aacbb19c4b2e557f8ce255fa503c20b140d3a6e0738e9aa9bf1a04b9354798b4251e2837c6db20dd4b5618992d4a5b3018496c541983d25062a09c1e72de93c46240803d00e921e6788847b249621e40088003282552d60259298a92f525c164c6ff0592537ca5a549790ba21a43eb9271292e0fbabaec6d914c90cd619d833501c15ce62cf9738aeb70f34202833b24ed5d662ff924eaeaf1c4cbaac3270e2d1a5e34b8714aea719f4ba8d67525555d3e406962eae9b04b497d574b80ae111286ec1af09824372ba4c10725e95d1e9509745a4e64beaba1c66f266d399e2b58e66a6074c0c37549af8d2226baba0c5bd27d55cfe200973d86365312b9dc3d507a603828c3c56b230d5ce62dd85eaab470eacad15737841e17327f0c09f1fc15b0e029805703ad3cf604780930b353ade75b8f331e7a3d4a98dc14d06e948661539218a26317ec21c861a81d345d42cd400f81d2003a88dd6c30c4542261608862a0474224811911b21f644c40f8931a9faf03447eb57358ece1cc2b99c3b3045e505ab98c5270a8116ce43a85b32c2d5cbeb9282f8ae5b4834b70572b8ce65a0ab94c52d0a624ab2b93c5fd04ce1872129c25305715c9634782b8ae4715ec0c05721a97e0ae406580df06421484353571f8bfa5be2b8ed1331ea60a2c8b5571b85f60bf419b82b8ae3304ec114856b0bd2075c3a08554ae2f0a9c1674c498ca23122b8ac2a72db65c4eac68666ae230ebcb57570f825655a2a47c25b291d5c3621c852f0ab15c2e33d885cae134bdc15e93b0ae0f096c583570585424ec2882c08f01220e9a7d4cfa9220a0afc87b56f98cfa1872aacd16f2ab243d28bac0932df13f1e10583a29f7b3ef48ba8fc70582441a7ded705057a0b147de57059f5a0afc87d5703818a03441a15701818e035c1a156ff912a12e2b24c0df2c91590e0649642adfb016430d52c581b64b12b24c0cd0685091e36682472c91485e1539216adf7080c9565435854e3f7a8ccc02d2869458666384b319a93d1e8b08f47051e4662b7cc41500655bde25e85fb082a1882b7ac10f02895bce19e82fcade30c7c15c56d9adb22d8ab77c32b16891ede3db8354a5930ebcb57960a854b0a949644fb78db63edab76c25b21e95bae1b896e982c60de29e5c323050d4c6e08893cb26363c0273fc28f1cfd5b9e0c981db03f604a2a47d5ef291e4bda79ec4751e794ed62d1853503324ed4b72d6310b354ed62d196b30b2e12e40cc9248a70f4ed49c38caeadc7065c2cb517d868e0d5437c917cadc35b4c36856df8cf60b52b6ec34729b95b6e12d92f6adb32ebc1538c00a3ff47d4af291fe9e3711e42428f1aadaf15ac2f756d3869a5b4ab6ac0532685416e36a905aada70d3c01956d189ee1482b66d6cd0d513a7674e855d1e815b3e1928286ad9b148427c86a2ad9746248e7838721595b2636c96c7a2fa4bda8c5c06323155b16359853ca29f14342e85111a29e44441458f20ad8711142fd861cad83065c10c81daad7f3c948c6828f22a55af63278af4ad77053c0bd56b98d9e0dc27a2c6db1e891d260328748ad631c441048376823f047408f86d0a0c308948304f07ad6244fc1498f06ad6f46f47e984c523815ad67a988871fe15ace2d18594935b23d43288a3891c7238c32889ac9e470874070809f1e455ac6148829b1dcd5abe2d3870ead5b027c17c56ab8af605eab54c3b5013e0cec17c56a78a6612e2253c017004a019c036844b094d5a9628084a8ad472e741308bfea22f179c2f785bd0439443687a91170cc64432b50c5170a3e52dab4dc5f50cc95a2e28c84a8abab1b3cb4d543b869650eaaccc5ad2af550eeb48960b075e57542d3959907b6571c874968f287608a4b45569f87b61c52b4ec57525f95a6e2dd889cad331214682569784c22f1a8a1c5ad22855a560b785eeac7758ec44256938aea12aab48c3af07be06541d1568ba88e5a2ab47c3dd2d1b1a4c38a568b82c617bab44c5bd0e315a1e2d689d4ad0b15dc93d49d58b4e27529dac527276956761ee959d0741563eac79212ad071b548345681a4de1022a04c6d72811558e36b95628b0b1994ac78584aadf1be4ab75463a8c6183ab3fc5ad2449227e2ff889eacef1b5c33c9676acfb1924a44567b8dae59daaeed5dd146d59e633c8671173d418eac79062acef0984a2856758d16560c35193c70d4159ce3248657169159c615086830ccd59be1ed92aaac17582cb36c3af03365332b35c6790ce22dfaa88d5110a8159a6b1d87b2accf1a4c937950701c1599682b8e6ea8bf517c2695371a6e220eaa1dc34b2876258ab31c3430d4559865c6871695cf097c573565f830a076ab2ec5f50ccd4d2637c9348a0235774808565b8df6))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec3159178a00729bc047918f2a0a268449982a706f624cc4848019012200a413596ed12d53bfe2db868b1cb93b8e77f862b1dc53bf613586cd0c393be683e90029d9f3c343158ee49d9b0ed417c4ea58cfa1a8a751c67f075a0be2526cf610c123db22dbca4d0b6d3a3615390f4949b293452c8e8d121219349558a669d1b293452c97f914ce2934537867111d226841e889bd0dfa1b5c06980cf018a024c00c808f01021a2cac1863d0b5a1b2c73085070a32291c2e285cf0b36083c2d188d09cc3034406293ce949b49ec0bb86f491d3024404788e88b6f024404785b711d30f6c9de45b79dfa23a452685b72ff11f36048808f1dc60e1c75245b78c4e18ac068808d00320244014808f0dea0a1c1388ecd1dc63a947308ef9047e0b042db8ee91e021f3415445b786ca1c4474685b71de929360688019012200a40478a4d14ce265495489b1050e23fc138895f04be4bdc7518ecf1d9a1ed41c38291275520a6ae98ecc8b6f023c75281ed01263bbc20884e7005600642ae857f0b6e20a4972845708e211d42238eeaa6e73b8c3318ef89e8700ac00c84469e7302440478f1c9dfb3bf49554f278122023c9b94f1d87560e9277ecf390dea29bc04980911dfa3c7434586631e4d3ce634583630c8923a6474929b0d16024477f80931e723d0c3318a6e91d35fdcbfc97f50c9a192c94b88e8afeb034400c80292fea23eabfcca590c9a2422bfbc8ff01a2006401497f5850e3bb414682711da95fce1d99456ae7b195cb9e57f185f603ec9695295a52a179abf6cd1d2fda392abf7c47b1b8d5fb623d8e34afd7090cb9357e98b2248f2a10c7050e0e0ffc08281df0d923a7c9a5837884fb08f4145827c97232bdc5f7825d16b92ba6574942117215f9e12f8a82afcb19dca3157e38d7e0d52bf0c6df009609c4122826d0e0e1c0c227937b05f15f7e98091669f5719e47d55353a6a601e2beec48f1c555f6e36f86dd17f604b456c57d98dba1b8463c8bd12faf04b455d53498ce24d22beac51f2f8d4cfe36f86e1267d5f4e83080e1040a5e9abe8c7050e06264abe7d0f30d41264e28c938513264bf2be6caf5025a29e2be5c497089d5f2628e86a8af8f08cc2f757c58e0a1b1c0698bdd9e7a1712560c6e115822f740968ca292bb1614259921d0d7a25722c2c673096616121c7c347054e0e3abe1c67d27ae5ec435157c1a0b212e2bdfc1ff21f95cfe1e696590e2e1c541d5973e873f0e7c07b9588ae7f5cfcad157bd813e0bf2bddc6fd24515ee637083b5083d3eae1309462947728ec7d546478da20da432353a5803a4e92bdbc18710c95cf612f9462a28f1a0430e50f38a0a5cf27e3c2051f8d22d6b6988b49e2b43cc78a8edea1e743cc147828b221143ce8798295228d3a5602f806100ca3a5277bc29705123bdabdac7090e160772846c52d0696068484643cf879e0f4438a8407046226babd9c6e10b421c3abd8c713278e1c52932c6e50b5e4992bd7c56b0ab55eb62cf85a703495e96384870d05f14dc629385f5086a04c42599370aa3f015c2a95279a4be149493c50798a52547a7ccd7a520f23e62bd5c5a90ab15ea604883212e915e9e383870503b55e960da8f989f0306d40d78f80af470c3c13f57a18c565dc2055c4ef01555e7e19082b8af3b13d4236513fa27e44548c6828922a544febce8297051a44fabced1010522439aa77d73b0e2d1ab637c86aca3cf10bc09851658bce041c2f451638db2217283dd07b22c6479431691faa0f741ec8ac862722c941ee315862923cd3e6e7cd8d89036a34a27cdc1b3035e34aa7c3cf87036606bc7cd4f879f0e06d483d5003a0063dba7fdcffb1ec54076a778976a01f4ebc00f8080a0133dd480481b12039400e80b81b120053fee7fd81b1201d3e667cc81af1f0941e60d99078af372d4c57f826115dd5e6612d825d17f55e5e02594ceaf2b2964499826112d55e2601d9788af270a6c03d5791807601d2bc7c24f050d5e361d981dcaf1713f43a15789852a01cabc3c2930c561c72bc2c48f08cd5e0e01b8074af0313ccaa656d78b4a5b5abbdc01b2ef55dfe3d88890aefb02240438f82aef700bc2235779809609c413597778d02186abbac4fb083611babb9c109092e0202427c6292b5e1e4c427865caee350f422c9465801a004c95c41d98cfe07628aec59f0b76165a2dcc5b922ba1652939d2732541518ea3286b128c55196a3286eaaedf1a2c31e5397868e4e5abb6c28304d53abe2d285191d5d5a4e28c9692aed71b2c2cb859b084658c21e7c21f079e101abb4c3ab074a10140fc9748a6570ec4995517580b245d2a27c85d2aa21f5ca2754ff8dae53fa745c3031d155d9e33b8cf2aecb103c0228014a67b017c99e546f8122023417988d6a7ff00e408881af01d649ae0c7973500e94766048831d01c14546273841108ad44a624793b29fef04440f2818e9d3b0fd43874e838942040c2ec96d0935326a43eb48b78b4222da3f5c80d0fd53806a8d92fa948719fc9284a3d8772589a51cc0ed00ed28d6075888300723a0a295c10f0a56158a4e4c19b075e0e8a4d6c5a928dd26a63e088f4930b1bf437c8996929f061c985491f8b5204ec9ff48f5868e0e2a44dc6772d0520ae23b91d88e5b16a49354631887657aa196c06d00d645242ae915081af1bf41a3872480bb23d402e8a430146) (ReplayFast.packedGroup 6 0x25dc944471b9176083448e88d5013252a2330c661121a16dc106950f1ffa3bfc38d88ef019e031411c88d50daa22e2477c95313d6282c45e89230a4a04b4a3e88ee8e373ff477f88d5041a16dcaaa8a210b5a0ebc3d38f910a0e1c6c8349491141541a636a95508e371b5438d89529f233ff4510870b2a323bfc068927d0d513bfe06780c52a0a08e41da8a209a7f19dc3398a529173083445c83d10e2e16b43d3955094430234047949e90673e4441949f18d965dba486c94d0b6e24344f888bb2a6a28141d783b50dca1e9c46a90d893e3243437086610b6e033c06281ad13e2541433f82390b4a135450287a70dca28b4507c6732a8127c60d6890d0cc208342db80cf018a247446a809913e208e45078eff0f4d283e51086d52aa227de2d6957893e325342db808d0ad628143728d3f21b124364a685b713ce24348b888ba921b19844a685b70daa08a4486915504ae51444bbc673145924362db86d5123a2354b3d9451144a095cb0596250f4e461451448ef813204b40de48a3944a195c4794661914628b42db808d011e075c45d8f9f1f2e198437c96831409231e32789c69147023404781d70b6e1b544f888a3115225947cb8f9f0cc21be4a8789431ffa254c4a48525118e24dc79484c123dd231ea82890d054e24d445cc3cd2a11228e45c85b7011a023c0eb950f114645c42db88ef0ca227da451c5b71146194446348b98b6e023404781d72a1e1b5400c80292c4a095c50786f904d625dc33988b892ef1be47cb8f9f26e61984096952b1cf225da507c5b72a1e232c89389fa917341a445c49f1811a023c0eb85b7275a543c2db8a0f200a04b44f85005a00a16da507c5b7141e40168028958941f53fc7cf8f972a1e16dc3308a0f13e327c432b88ee941f1be436a9163111621a443a881324e2521c8f18a0eaa13024c048808f074a0ea438686cf0b3553fe2db8a530cae240aa16c8af136e269ca16896ca97312cc79a4a478b6e5414523542d854e024c0468091011e02647dd8f830966061c4cd5009929a22a44b284b31f3d401632b88dc9cd739ac8044f9f812602340478f9f200a41fc0da8f8aa793159c97e53ad9182195c4515373a00a3e5c33e86f90cc2222c944886910261b041a3927106b6095c31184270a8223a44bb5005812602340478f9f2009488e2d2856713e9485e37d86fd130145e62db88d70cae19444939625125545560468091279143963d385b70daa439449b8959266e19241dc92ab12bd4396434928924e20d1c1ad8261131d418ea9685b69c7b09acb124a479356195c47245b7a0c6439452380d3019e024c2db950f14661bec5378673096628742e285af241238f491145b78b6e4554069802b2b0611ba8aac5b701a600ac8aa846ea2df12cc33996530b0145562db91550d1644a6739867d22521a828aad0e514de1be45008a590ce257b450e514d854e53fa8a5c02b249d44ee18592d8a1cb034c01585b7252e493a831c5b701a600ac83191d1249d418e2db90e5227624cc4748a6f13420a9c7fe8a330966560c89c85ad0cfa287483c906314b144161d59104a27743942db867f2273034c015868b0d42146492750978dae425a872c5b701a600ac237509d830e2342839c6cd0c79403637e86db011a0244bdd952b0652095c179479b88fa1e6a2dbd29b0b6d3fe6a978ff89f273e4c83981b320193bbe16f86a89dc70a4c14d829921c916de7778ee32a4616dcb0589a08b6f3b8ca8285b7121229bc14c829b21393f7e27395529dc716dc048808f1fbe4ef44d0890914de0a6437c8ee29fbf3bbc4848a6f0b6e0a6c149808d012200a41dc88e913423f7c1da91392f4a0bcc17c81df0d0250b289cc9bd01a203143c397b914021b6433997ba9fbf03440628091068624cc153913906c645ba777c5b712120a6414d829301a2031400c80910052023c77789a11dfe4ef473c834304d643941b191009dff0f3479c4eef91a2242453785b705320a6c77f8eef1fbd427649986752e2e1e8c938909c9fbf26f44b592f70f661ed493f87bf0fae3f7c89d88f507723ff438b8a1d146645262d685290b0544ee1c383e89fbf3f7c0c38ffd14653bfe4688a471dfe26f410783ef0fae1ed484ed2f712d53bfe5378eefaa163bbc33a950512653bbe53786fd2a0a485c4994ee98dfa1f3610794b88b6f03440148eff0b6e0a1c47487a72536299c48489a10f9a45e489f825714de3b8e4b58ecf8db65b1a3e6ceff0b6e4a6c533890911d22684537802901a20a1c049808d0122023c7718ecf054e0a444998eef0f9a12ccbd293731dd228cc3888598a00726041538a2c9f630d2c88245b7a53616da73cc091011e39e22dbc0d1018a02440479003068616dc4d08e798696494a2dbc5b712120ca477f9003137a03444b5913b14ce00a4143808f1cf2452484e828d070e4eb497b4e7981260234313862b1f62452c8aa869d098a45322dbc9091dfe400c2db80c501a20d0c533865313c229bc37c867d00520a1c013801922f219cca848e7902de55840a0550992d61b6c0468091076a0bec9d5c2572a5539e677f8a67019e03144688e7902ea5a2c11c4e79811a023c72f8e791df145e6046808f02e205ac0eb88d11df218aca848ffb035e3e560d98f94a2773bfc533802901a20a1c0468091011e3b8c89d817102d63e5c0eb88d0a277)) (q (ReplayFast.packedGroup 6 0xaec4f480750e621ce439e88091da636dc74d92d31a813b4e017801b0dbe1b8444992d3089634ac2678dac93d303bc6b28d4d1a96358c14c89e89d6b008401386c90d8e4904104820502513ace26281b51b613a3611c85752fa12a2e3648a47829e0de2516c0391a9928a6be68b1c81370cfc23889e71452026c5168e4b1c4a38bc23e88c11a2928b6514809b08e21b1436487070cfe1a7431e8a2d1c56388423e8e271a1e05dc2278161144a0dd2516c47113c92896a7594e505f5026e04d8a2913ce11c436f86e10886389204dca25145211c404d84671a1d026e71e8a8b066e073444084f5145211c419f93df040628b404d8a4725a2365271ec69d0e292a2e51484710dbe1b8452fc4431c5528a615d8a5f00de017c23b84831c9e38d4545816302de05d45148d651b72043c44194232496350c16d82e91be2374c8638089047e5d947204a8b94be29962418e1094bf279c23886c50d921c1c33f8a5f1c96347434e97e1089e289431e82fb29d6393c0bb816106e9297e23a89e708e21b1436487070cfe297c7178d111c621a740bb97e1089e058431e837529d60bea52fc9e708e2289468a869d14be33ec92184c91a25297e68f86df0dba0b6c1748d091a0a18248638d130cc62d4432d8cf294a700c400f8f12948f03749d44a2d8dbe1b842218d788137492c39a84710dba1b8415d809b145a0ba44f58dc51c4e00ec14c80730af603ac1108dac8137492c39a875b0e7a1b7c36e86e101ca00dc04d8073035a196432d829917f632ecbed8fa2945b1b7c37084431a6928a667f84831b09289623889e7067e403c72281771c15288600f93ae93cf279c23f84811417393c68e81771c2127ae029933e93cf11c436f86e1088638ac2428d0f1c4e05dc70249e58dbe1b8422149b19a6a388486384c51c4526ae18694a4931f004422b497792b244548a9828b1e4925664ac8293051a3b4a4acd0e705323b9a4a1cc75156e04b45e6492ba4a6080c1d04927844217b2491c2210bd1247678396be921b091c13648ff82ee20a247dc0fd2da123ce85782931d6523be14c828d1d69239609281a290533c544728ee31051239678a829705320a3477248e188f611cc79b48dd8202230602680808b6f11fc8f441cf9e9a11f48f541cd918207340e788e91329073e2db81cf0576231e00c80291c79073646385b70576073c46080190052073471e89b0839b031406888c70b6e0aec1a181cf11820734470832b11ba024c04882a7096645ca2dbc1cf118216dc470c1dd11fd16de0e788c10b6e238473c81dd1329238600c802904d645e22dbc8c1039e16dc33988dd83ba297a2dbc1cf039a16dc46086fb0daa237452f96252756259246ec8c71182073c0ee89b10b6e073446086fb0daa034404980910052023c143892b12be54ac80684b3051a44f41c3908a91af19ccab748c7aa0a073c33e88c706f6230400c8091005209acb12917911fe297c4af899504b63a32463c01900523bf488248c18b6e194448181cd096619cc2fb802901a2189414386fb0daa034c049802b110a2144332868308de41ea45dc20f254122e633e85f90d1644e431e41dd8bf21a2cac191290c79073e2db81cf0cae077446b88b90b6e073c0ee865700320244014900504c209cc472890306f6523474688e0917316dc0e7865711ba16dc0e786570122240c06280d103ba0f941a18029003209bc46b81cd0126023413084b31f51228e2d382292d3907760ee8a4691331b5491441dd8b6e19fc15d81cf0cae1b540468019012200a4138946f05f60ca41d6890311c219c40ee41cf92b2073437d85b700320244014827111f6294c0e79505124e549444c898f054e0dec87a489994a6541449386750daa44141a295f2839f024452985b711f6073437d86d5011e26ac0e7898f1cf24ef449383b927b9073e4ac88fb003200a413881cd011a02440e7948f124e455417988c10652061c4d483e88e3704b48f14661a85a24420eed7bb039f556c83141cd8cc207340e7871b011e024c00c80270282168c2cd86cb011a07741da978d2f6a16dc06880c511aa228c44c868b2cc5228e00c80270282023404785a303ba0ebc3d380930b361b2c29197b5025600ac213844b0c3a095c451835b0f76204c2a089e50dca2a2a451c6d514ca250a44cc61b20c51c6e33081cf025616dc4a6871b04ae0d6c3dd8813113253ec7398a290ca223ca44cc9e7025622e238dc94d0cc204ac38d835b0b6e228c3d987bf0f72215c3d2871b129a00640138661039e050404781cd011a5ed48aa891d113216dc04980910dbe586430e8a2d2592400c51485f10cea260484290b105a60b3c87b86510cce4ec40f7889101ce0c4ca1c87aa8e37253400c80270cc2073c0a0808f039a0234bda9155123a279c09582610e3628943dd8623102622e621385428e37073c4a6808f039a023400c80270cc20504bda812b22aa24741308a250dbe4b2497d8980839f16dca8788a32a1e1984095894d0b6e1b5451686f90ce6073c12b91a4839f19f4a8785b72c4a188c514843b118d0736330820d025616dc38d8229039e089c09d81cd117222ecaaa85ad28ae582c3d388d50b6e41a487289229177253482089e6917319fc8aa8f5529f51c6e330812b019e03140138019028253d4a87894d0e36541433f82390b4a13543d38981068e) (q (ReplayFast.packedGroup 6 0x1d439c8ddf1bcb13046e44ddf85d2372c00a88091126374427e92ed0afa16446c581e50dc201d49ff872f1a9a1d940278141035a063c6e6811302ae35b26c3c33d066e2cbc697803d1b0e34ec696848105ae294c03a87391012224c6a08dddac62130469c4d87802a0aec6c3848108ee38bc8638ddb899238e26c3cd87099e372a6c3c6e1110e06b40da8e77099e357a697cda11b664c142678d2a965f27a404d869d0d8a2cbc31f863d00d613d408c8d2f092a01bc6e68243283a0154b5d4d2f89ea1b7c92792430062007c1388dc51b9234bc16d84c91a5934be6ea86df0dc236f48638dc90cc6326421a8c76965f026c34e805f0dbe1b7419b8b2f00d6539414394eb1ba63754018823b1b7a34bc9f78dc70c4e361a697c69d1baa0c3404482bb0a2a43e408c8dc903c6198c27592f2965f27a404d869d066e0cf4597930505ae294c6ed8d2f0046005ca0e4ddba7de367c7158e571bc637c471a840d1baf13bc446862d25bd367e36f86dd100a361e64f8b270cae325a697c69d013627a459782d7067a0cdc9828a530d921c1c28a84b90232078c4958d2f1c56350c2648e409a5f34bc7168d470992390a697cd9f1b0e0a4c6ed8d2f0992377a6cfc05f0c5234bc6eb8ddf2f060c34b094d878da62bec5aa917d16152cbe36f86e11ba637546dd8dc50c520a4c5a78435165d27a604d869d0dbe1b1437083370886123c31e814b050e3fbc3c1cdd31baa371c6dd8311052602aa0a5c6df0dc200749b4413386220a4c3a241198dbe1c1c19f867f071a4d3c04694fc802b1b7c19f801b1d1e00540a5811902361e0c0b3813313d235b46c58da125a203ac925873501365e0c9698d2c93d300543c1814b0266059c00d833f13d228b607580e525a634aa4f4c783029605bc08d8119002a367404d8d8126425e424e7cd8525a2367a3c1c14b002a006c19f878301d603946d493891a651e0e0a58119002a1b7c7478dc10f060084013838d145a1374037802f00361b743708181139e382c6ee84491c0a27a42408de4945b05a4706478381ba052c08c8d750236364436f8e8f1b820054010802704b23a7c6d480eb264227a23afc1ed24961d7c3c1814527ca063a12cc6c906e5052e00a86df1d1e043436486c7145a078c0a5812903f209646a68d6d1b4200e40a18d7f81d61cf69258735013601d212cc337005a28b436486c7029604a4101801503f20de41438625040a043401d82590d3a026c39e872f2f2201e407582991b711cf60f187590fbe050c6c38d7725aa360a12cca2d0d921b1c0a581290dba00540fc820503c6096408687050dc2279c2f5857b08e21cf403a94e71afd2b06b9386a08e7b28b436486c7029604a400a81f9040a1c1c38296e7067e11c439e4a2d829a043436f8e8f002a09640108027071a273c4f3802f00361b8433f8a2d1b9635346b680391c6e11c456080751b8e1cbc3ac83bf1ba213f42258dc90982371271bc4dd0dbe1b7437084491b8a12046f28f10945b005412c8021004e0e344e789e709ba1b74370803b145a377404d80751bcb1ce4404932f0af5377600a806f005e006c36f86e10cfe2b0422584a4945b005408682590042009c1c689cf13ce0cfc33f8d7f145a1cbc3ac8ac11c5e0efc75a8e489583140c3504a2d802a27a604d979093cf03bc0758db302ea382a4e7c6dd0dc2145428b857a84b3005403786df1d1e04346e6803b029a05fc6c081210286492c39a809b00f20a647274121817a02bc0f993e31c360d8c6f04015867e04840108027066e19fc00a86a104b21a34070814b139e006c04086a10296008401387050d921c1c363863b13ce5f444f4837302d605c475a96e71c6239146c08d611c9a3cbc2ae8ac093d30d8c70649e782961b24363817702da0dcc1018128939f1b24363837906ea080c0b5812884b30cdc016828702421b2412c814d02ee0dd212cc3370cfe0cfc00d8121002a0964350802f093b140c237425981021b7c370936d0945011666986571671005600d80810dbe0084013802d0d8a1b8434e8497093a1454250863d01c20a1c0f1814b1c4e1b7c747810d1b9a1b1431e804504b2395c6c28e351bc601840a1840d047a18b4925822d002909663048259100b2014314862b1c6d20166f286271bb9096636f8b4f051a3782090c6df1d1e043401683371a0a053467f81211a2a1a7468e8d1f100a340c0f381430ec24aec12c89cf050e341c314828d2b5d273e362863d092a345a12cc10d0036053467f83370242345404d88051a06079c0a1924b1a3a1a7403086df1d1e341401786c50dba1b842248d0f0c122f2c64d8b25139e09643289765192e344c921863c900b1a74010802726ae1c4a090c6e10dbe4db40908507029a33fc03086df1d1e34140868021004e00b433f82bb1a1e011468e86a10c1243cc68d81f502861d6c3c284cf19f60b6c6848089047e1c7c132840d051a3444b938d068243279c19f812102662012403c16f1a152016017801b0dbe1b8422592d31a1e133c67d41218dbe0cfc00d802f0042009c37083370242112c68784c1099e344c67d84fd2fa64b4a090ccfd1a0603cc68d88930b922014403875d0f0607ac086801b042a06bc4f48d911a1604840408d7502fa0efc24c8e0693d305344418cff02ee360239ec6df1d1e1cf401d8a2c8e7b03bc36f8e8f0036) (ReplayFast.packedGroup 6 0x1c1436381b50366129c75981531b59129e0ba8d9d0122532c0fc8f7d0a220692175c1ad0e0a1b1c7028e0902a710544f240e5813619fc383814b04ae0bec04880150dc20cfc19e82bb01ca054c1758141002e007c02b84a7110e16c4a6585b9278e4ff22dccdb30362366a2d8c7050d8e38f44f28dba894f1b7c36e86e11a6a350c14c8609165a2d4c57c917114f90bae0d688871a6605a60b78d3c82a705a40b3815304b20bac0d688871a790bae3708141002e015c38281fd294608e428b8d3b0bce13f46dd40e5813619fc383814b04ae0bec02f8015067a0aec2538d5f1a461a7407288872f06359c0d6872f05d6352c497871285d706b404281b11a92532c6ab81e9062620dca1c84f11aba0bac6b144a7813619fc383814b04ae0bec048806f002a1c1419f833d057616c42dc84a703c21e0c0a796bb128628a46dc8d43284636124a1c7050e0e07843c1869d0136052c01d825700de1b1419f867f0936125402d8a2d0c7a01d4512872f15161d641018f9b139e0a644028a7e8f071a7404d867f0e0e052c12b82fb01221b14370833f066e220431e8a250f0614549a788c312570a641458de28f071b1431e86e11b3e250c72b8e350c5a378a253c69d01221b1438383370cfe05d40ad8783110218f451284a71b3e393a253c6df0dc2146428a84a728411e0e36481f903fa56c47c48a8a8b731b846998e11110e0a640d681b50366230c5148da91b2207e474645b1812234ec44381ad036a06cc6d98d9b299607e40d28f7d1c16144638286c90d8e05d40ad83790b724d2a0a5c92b0296141c28884810f0514460a5892b13620b5c52989e90dbe1b846ef80ef00be34d42608f111a721cbc39c8809165e1f8469880891a8e377486384e5061a350469b8511106e10342d88456965f13fc25c49e9829624ac4d882d714a6005438286c7057638dc26284cf13d2388a0a5c92b13620b5c52986df0dc2377c36f89b129f624ac0a58337013634bc5978d3b0d3a351c27884ef1a8239a49ab4b2f813634bc19e8015029626c449582d714a60aec44381ad165e36ec34e892f1b8e390c2788e3e9b8f13ac2648e2c9b77376c7124d2f925626c416b8a53029634bc69d8dbb21f234e26ddc69d1a8e0b5c3628d431a621b7ca7d83370cc636ec4408d370c7a189ca728a5b1b3e145408c4dbb83fa1c52697c0e5125626c416b8a530dbe53ec02f83371a5e34ec6988d350d3a022401e8d431a8e43e41868d39081e01d439787e1106e524c0f188811a6d34be49589b105ae294c0a58015067e0cf415d8b2f1a5e13247128de90d3a38b401b80750e5e1f7c4d54d2f806e021402f86e11c7237b434e8e411c860c3403a88870e5e06b441b8e7703c6357411c851914512cbe38286c713d327940d6888693cb12e4b1884bd01ba43a40d18596936324ac0a5805f0e0e0cfc19b833d0cfe0aec17d8d2d012202140728037013601d4443872f035a26c46e5869d13d224bc6ea8dc51ba213242788dc909e64dac6b681f5106e0c4c1888dc31b7607f403594a2936324ac69680370136039419e80750e72202415d8887035a052c36f86e1067e13142678dc91b8a10544d8844b1b8e015c2708d4d0a2206cc2e38f7d1b1526c64f284911b9924ae174892b165e26c4238848113d637124d8cb2f125626c4174814b067e0cdc33f8d2f0382072c6c58d4d007204440368507011a1a842818075286e4dac39781e32c0635b2697cb2f12560ba469780531b8a431c6f24d2f867e4b4a597c92b0a0e26c4174814b00de0054370833f1b8e11ec5978dd31a5e12947248a291a9a3ad6027814094531b7c37097d9150a195c5144e4985d2371c19f814b136224ac5978d2f1b8a103401e847b09c20b6c6de808d00be06b40e081cb1b16353408880751e321cc46e18ed903fa36ec348934a9a5f11ec174808d0dbe1b84029818f1b92112ca188025035a07040e590f31b1635346e88111007215fc0f8926a965f24ac2839354831f014c36f86e1031d24ae4d882e905b636f40a583371b961a744f4809b1baa0c344958dc709de2cba495c2e905b636f404687050d921c1c363892a93630ba416d8dbd011a052c38286c90e0e1b1c19f8337016202cc0778dcb0d3a026c6ea89b1165e24ae03684f51102431c9ab8e9f03f224ac6e485951ba2370c9988d8a965f371434e8dd51ba6371c20694930c4e1f9e9a387e69363023436f86e100a64b4c221844b0a2a0094830414b866e0cf40a580eb01ca36849828d2a82972cbc697814b08e21e0c1748dc51b9627acbf7478388e22794712847b1361052e6978b2f0dbe1b8419b833d0296372c712930505ae0164529844a829734bc00a86e10576052c3c18e491b5a34d444381ad036a39dc6ac4e4985ae294c71bc6df0dc2377e02c844a9b0f137410281188f071b846d08dc51a5a221c0d681b51a9a1dbe02b8140829734bc36f86e105d23714029814b031f1054225414b9a5e0ba46e2805305b636f40448da100be005436f86e1066e372426f8d8700ea000c01c8d4d0282070c0d68d8b1e32052c22581e51b86104c3c1876f0e9e063c186857f1baa1c446e847839b8e1fa44049341112618946e882870e221e0a6c3c72f0e721f8440488931ba23734764814b1b8e4d046e986250c560a1c6dd4d2f965e0cdc19e803d1a5e361c1748dcb0902)))) (q (q (ReplayFast.packedGroup 6 0x19fc31e94e5144a53ac143808d003a08ec0208373278e05a4b4e80811a3a347c67f8d111a36189c2ae8c80808305dc0b78cff1a223a546828d0919fa0104044810f11061d6c38f840d0822343c0c78d1282d30d8c3a384a11a15048670680e51a2e05ac6b0816b022a0d8c1b3806b057636040908e1b00c2079c087888305b60ba4227875b0ec637bc6e684710f122024044823f06160aac15480410e3e367420581691c8a03cc44982191b0e39320b4c69d21f2394c3318e3a82cf48ac00f97728297140c0a541538dbe4d9a0a5d7270c7600c4237411581ca04546838de102ee376208ac0e5022a052c0a9815582c6342a0a9c0e51a2d052e08a816102be383208ac2bb022a052c0a9815502ee35d4a11816d02ee35520aac1771a65054e0a5811505761b24090816b06e9052e08a80e50d920aec67f8cfb06ea508c67e816f1a2d048669e8d812846358208ac20d0d9204541ba86c905d20b6c04680e5066e19fc1bc812102961a8444082032f96054a0a5c0e505d2048403682db0a060464101814b02a733fc6848d1d1a020a34971414b82d65e9c48c41219a0a113c24c8dcc822b026c36486c505d20b6c12a80e5002a0aec32181150d3a04841bc814b02a60a3468281771b99054e34e815319fe342468a8d1103ce0c2407984e12f41054e34e808d0e0a1b1c0338047089e05dc5038033094638c420a862b1c7616546f7886709662d020a5cd1d1be236147258e3502d6022418481e701e6138408b8d6482431b241ba41158d8a026c36482e905b60954072833d0cfe1a8408a844f024212847064115822a1b1432186dd1a0a33fc6848d1f1a22347411e828d03ce0224277862d1b3e213c58b8b572572146410896728243023400a87050d8a1c1c363833f00ce011c227816b245a00cc28a842502324b4cb6092ec822f043c96c411586120c446f940e5824203ac08b811506ca0d8c07282db029600ec00a82bb01365e4439787310eb24b3c3c2815327c609f4188828b0c4a08f495b82651be218ac3048df31bd637a4281939c82a71b846b7888325a2353c6c681c31d69048608b811506c6048407282db029600ec6d28da305164adc967872f02d104560908117029600ec0a9816302de04546d58d4b1ad607cc087814324961cd404d8db9053201e208ac155022e054c0b181151aee0c2c0f480eb029608fc04486c906f201ac072803b0576026c6c2979105321cbc398933d0f2e1e1426e82a904ca04646b48609040a35e46c1818f09d235f208ac0eb0296055411f80890d92045c0a9816306f201ac0b7803b0da60aec0f3816719ee355c0e5830b1a92026c6b2979105321cbc39892b30f2e1d643c284dd2612050c0a3826304ca04641c2811525f6181c10287b31ac6157c392416781d6052c01d873d1105055608b815302c605bc09080e505b6052c01d8d711aa236946bf888282a7048408b80e505b6052c01d806f002a1b840b3815502f63ad40e1817f02a60a646f8417f81ca01bc08b812102960b6c0b3815502f61b8400a8eb503860aec11f817f01d607020bfcdab1ad605fc6c441c181ca01bc08b812102960b6c0b3815502f61b8400a8eb5038600ec0e08d771b264c9c14c8e1e8383052c11f80e500de04840bd86e1002a3ad40e182bb1b0236740bfc1c125a105560aa83671a9635446ab8d4f01d60c2c9f141678242045c07282db029601bc095817b06ce36d46f78de101d60c249f14121822e039416d808d02961b2419f816702ea056c0bf8221045235840f283792696137428b8d810242386c722810f01de37bc10cc0892275079637083631256230cba08e9e839708fc968875b0ec21e2495d82a9039505fe08b817502ce05fc6b041cb9aae0d8c9fc8d4e83831d6c3c482a882ff045c19e815b02ea039416d814b0076017c19f82bb1bde3604044823f021e04840a1875b0f121c7c0bf83ff1efa07f46ce82a91c3505fe20586df0dc202842258e27081a103c71890c71c75045e072811705b6023419f817f03820864706815d1aea36446f386c906ea4b44035934b0ec226bc26e93eb105a385427e89ab1c1105fe08b817f031b0574706417f8dc20054072811703960b6c6f3808d029601bc19f833d02fe06342f2823903fa09620c6cd551aea01bc0bf823f0112017c15d8e0b13ce063411c8f7d03c607fc0fe8d911c1e380c271830b0f320aa20c6c05f0bb6383c27181e50e5e06320f2ce0f03ea043c0448759106e5bd41df830b06120c341968e071c0638542818e9e8397072c75a41178296045c14c8e10831b1b7c37097911e2211c42218e04822f36a4075814b01ca0b6c6f3823f011a00ec19f83290cfe0aec039872f0e621e5c3b2878504ca098c25381ad05d604ac0e18d910552079497483e90fae1ed497d8357022e0632175c03b1b5203ac0398739101201bc0bc818300d25e9c10082eb0dbe1b84221849b08e2382c44992411c1d129ea1882eb9c0a18247084169813601e20a9cd8f1ae23694075932681cb052c01d809b01ca03bc03a872f0eb2054c69981691a4634f40ba81631a56220c693415381ca026c00a82bb110e133c26282eb067a0cfc04d82bb110e06b4072814b099e19fc383825705f6005437084a702a605040b780571c4d054e04d82bb110e06b407284c5099e005438286c71ab2054c6ae44a7835a) (q (ReplayFast.packedGroup 6 0x348c0588f7b07862b0414c8f611ed2090ca728a8b06be189431b8f6f0da211f43a48f77040a3d74a4e92d129d21d8c9258f6d0fd21cd43c480750a6a001c43684591ee6139ca504ac181623dec72c80eb03c603745608f6100764c9c0398f5d0e5e08143ac8f77028e15747b78f750c76530ca199775092a3db47b884c11ee52b060588f7b1cb203ac7b58a8b1ede11f43a4807b1eee1cbc10287590abd0f0e72c80eb1ed6078c7b38305078502c672c80eb01623d74102954e955f03ac1e1c3e705364b741e14a8b81b618eca6b474981d6078c23e855d09da1d2443c8313060a3dcc7bd8a538d3a3d9a058c0b11cb22a2c7b784ef14a52a2e08980b11cb2294c27284eb1ee63dc420d81e301ba3964a748f6d091e493a529c113010e078c39340b19cb202c41868313060e3d947b58f67040e080c7ad8f5d149a3d8401d8299264d29361ec94be945b017c188862908a34ae441b800508a1279603681cd01c2528c17f832306323d947b18f670482279413d87930fa64ee43318a29a18e3dc24fdc31109ba1a22398c40b1cb10c061258f6504863d84014802313f618ec18087311edd27ee018849d13f63dba512c30506263d9c7bd810909f24d2a510c1431eea079c0ba8f5e940f0c5c1438101062e3de40e6806b1ed20dec3c3975088d311c4241846908263db24f2c1cd0c5618a47b793831ef5273e3e986888017002400595d885030a0496195a48ecb27947ad4301811218ec7b780651ef2038c06680c9019603144e78e59020603fc4618f731ebe3d9c2708301057a0a5c3b292b4939f18ec7b78f7901c600ec23e829900ee1cbc39b89cf0f623d9c4f3c301057a0cba4e7c1091ee6273c27084e51ede18ec7bd49cf820a3d7c0848f7301c600ec3128089139e3dbc78189e706160c347b58f7b06de3d6c4fdc55d13d31c447bb42178b8e085a4f3c05f256620dc7ad81e913cb0dbc7b549cf82123dcc066803b1ef21214369862504ae1cdc4268f790532121432e8a4d28663dd24d8c7111ef5250e271933492575e4c7bc48c5873a3e22461c06702020382433c383035a068a427c1e9060a20da425c08906164b9a131c0b3017e138426f84e309ca3dbc7b88f771ef6024cbba90f304c63d9a3f3c30306123d9c9a88f648f330a4c7bc4797a57a01ea3c4c41929291e167b4878386ce3d6a3b2c1e7042b08547ad474b8c563de23a2c15d1ee91cf692780cd01011cc69e1929c8da703bc03b468f88f618262538e588c0f0d9c7b445b986c63da22d8d2431edd157e9688f5c8a23022499244a782e23da2212c2911ef1103e72c840d9eea102e0bb8f6881eb03d4188828f08f602aa1cbd3c3070b07347bc4331ab423dc2099c62905d604ca196c1f703de3ddc2c88f5c85d7000400593f484c718940ff850100da18ec7b18f7906060a440e6868f26ae03847b980ff1cb2121415582631ee10aae04584df0e89098e7bc80ff1cb218ec7b182910c4a1c447b582631eda5e8c95e941a84fb02bc0f98f5b02b2099603d8e5884c7104cb1842598f223d6a11fd4eb1ec9004e270806508f209640098f0905360a4472c8f691ec605c41b18f5f1ed607a413194930816003420883971ee2172411f426384b2004c784829b1cb23da40b88f5f05223d8c1b18f6b03d203d418383310576138403292e525ce0224131401380260a6c1488e591ed23d8c0b883631ebe0f9c7b540138c4e11e418384e100261f9c22c4013860e189c270801310be1a22009c40d1eda004c003830701ea096419782bb0c4e11e4399878d109601dc13d865d1cb23d8c302804d26c63d8415e8263912e3d9212cc627060e13843d587df0d1108feb188f7684333da40b18f74842b057c7b44211918a23d20f2c3b5013e07820e5c13b28fd070e2aa89ad28fd070607089af0e964faa08ac6f90229063e7cc8ffe82ff372c6e284cf1a5905a6075821282ab3154557812d178104862d196e2823314a48b741158df61bf461640e59f32404a04dd4b3206d011e023904509923dca023c4cf09823dc2020c8cb13f604b44b2401581ca00540208d03008e05d468b404781ca342c020c015008205c40bb8db4808300546d481731c19005610680e50576045403580410136011c68a8cff01e6079c00a817919fa0d8ca11810f1106343467d875b05b60ba43c48d091a0a08fc10c82a909ba138c6808119040a346a00ac0e5008e026c67f80411a2a048408a806b002a1b24383833f066e19fc0b7837302d205fc512828702aa00c426e846e82ff0a0c56041698d92026c0728047024205bc1b98cff0082345408a806b002a1c1c19f867f1a2213840aa8a25050605a402a941c82d3045433f8707144a0a0c020806b02fd05560f380f30dc2023416d8eb5038634240d68d010112044c96892d90eba0c343c08d1f042a4f0c2e48d1a808f04540aa812102ee026c020806b0d921c1c19f83370cfe0dcc0b4801d008e0a1c0bfc2fb0d421a34b9283d9023105a60bb820d0e0a0204b4e8499093e1a846e081691c2205fc70585c91c1d05fe36f8d751c0e3814707855d26dd05a69e1820b2f890556025815281370484072816102a90106090811501ca01040b083671a15010634e8121022a010438a80e501361254510409baee60d8c685404181361a74090811500d6083407287050d8a1b24383833f066e) (ReplayFast.packedGroup 6 0x3dc404592d883c700bc92784710c6a492c39a81e31cb207ec7b182791ece0f0c495430d891e3de49918f6c84f300b4031830d062e1db20fdc1e31cb218d492587350ec24aec23880b703f609e47b380b3061909e623880b70f3209e403b41fb851e07ec13cc00504f118d610c8f5b14ea3dac55780bf03ce07b41868f5f1eba3d9c2538125024e39643ce8f63051e02dc0178d2308de189431a827f1ef6273c3c9479d86461e72557c2191eb604340a14a7584323d6c0869406949b18ec353430d84323d6c086830d06360c5c18c83151ef63d8c7b58f651ef218a473e92bb0ec2501a51cd2c31cf90c3610c8f5b016e0434010802700c6038444088c301c604147b98e591ebe079c0a192d92496000439a830c8f3b009c010806301c208647ad802d1a4607d40f381ed1eee3d7c7ae9425024a1c84143476d88b63dec31d82868ed3506c7bc42a98eda1f443ce87690f1a0904154827906564dfa516c29b1ef104ce0998f7893cb018c4f28f7894533dc4312977493f73d8c43cc8791ef1250e149807a911f0644273857d097e3dc243cc06305220a4c7b388c31cb11f9e010802700c6038c16180e109f23dca3e9c6291ef11d2615c95b105691c8631c86d081773dcc08481031ece396423e9792816f02dc05d8f7b0626051a0a2c145249a4542207c47b081d0c2e4448f5a817702dc17f802d01760ae47b2830b028d02ee01382ff004202dc017801b005a348c1a880bb050e18dc36840bb85fe00b409380ba872356c444b83a881770f6cada93bc816f0bfc0108027005a018c7b1830306123d9c7b280b7071a0ad205bcf6306123d9417f802d05720c447bd84ff1ee2140c7b784110a0a3ddc01083091eca0c0c7b3830f1ed602ec05b810d005e006c013838306a20e741c88f5d1d521da472d8f61047a1c8401d840e8e630c447bd806309f21f9a303c1f503d63d6c3a28f5e893318a4188829304f61e4c3e989fa85030c442ae862d0501116e27284ef09d63dcc7b78f710126220222ccf5f03ce03147b3806300de042c7b483631ed628945578f78802307cc39980610586212c7b2872f0fc200240088837061e0c147b18f6708b23964a7586250c7621b47b744598496281a11fc1f300c20b0c00384590e5e1ccc3f0875902860024008824d1ef6052c7b784e110da212c312823e88b30b0c186c075060312147bc400783e601841618001000e000c01d81431ec21d8c3ae94e50fd218944368f6f0c763dec126c4e506264b9a0fdc28f147107e618d92f481631e4c96787e90e5e1164003807880c7103c058824d1ee6018c7b780dd09022be47ba40b1849a3dcc05880631ede137c51440b19eea02c439841e389323dd2058c1e31ebe09347b982c301623d8c7bc829308b63ddc03d87391012224a0f1c24d1ee60b0c0588f6303c607ec0fc81fd0c0e3d6a161c0ef01e60c3210ad4b31ee1018e1268f7301623d8c03181e305863d6c1038201041207ec7b58f5d1eee3d7c187808701e6085472c847b1285085610a82c3849a3dcc27080b11ec6078c1618f5f01e60c042ae8f7704160814303cf6b1eba52741878748860309347b982c31ebe13840798879081d0b0e1268f7309c202c47b184a703f207fc0fe8e591eba3ddc7b580ef0aba223a126c40f1ef202c47b18293060203ac7af81fb03f207f47ad8f5d1ed6093477d87612496001495d873505861894bd143018c0e02c47b1829303c628b47b7862b08fa5dc41878f6b06024afc03d4a2d949a3dc404580b11ec60a4c22d8f770c0e078c06e8a2d1ef63dd453a932315f350cc7b64a7581623d8c03181e30e5e29d4a684a4d81623d8c149860703c6490c238848f1eda00f40998f7b149a29d61818a52949b02c47b1806303c61dac0438f5d04020962099c293062204ca304d4db0571181e0588f6305260374059845b1eee13b42748f6f1ee2106c25c455f8e5e01ea22dc0b11ec6078c104820b1eb640b47b5440b8e121aa21e1c0f101da0c363048f5e8603078c103820304163d6ca4e939f1eed0b0e039807901de120c23e8f731eda48bc7b7424d83f607e42af8f5a8163181c20680b0828f16e47b540b19eb602c41808f7481633d7c0fe8f6b03fe3ddc0fc8f5d0162036c1268287028e18947bd92d10ec220b496a424d9ebe07f47b581f91eba02c406e80db01aa033c6908d25049a090c1258f611eca0ea41c39061043e29d458081bd0ef61de438087db05862b8483282f28603396405880eb061a3dec0a382431ec200ec039872f0eb20f0c0f18203060252740a2430d9cb203ac0f18ac108160004001803b25b23d84183830d07863d9c5268f64881702c407581e3081601cc00494e68817017c05881e301d64c9c3b58f5d0626080c7b540b1881a3de472c81e301b6348c205829905363ddc7b08f691ece0d9c1b1835f1eb63dac0588f5f03f2534c7ae949d05ae4b447b2875b0ec20e1c3b387d11d520644ad38f710afa59547bd4147ae4e3dbc0a38f748817082410581ff1eb602c47af41479ef2053c7ad81470aba3ddc10581ff1ebe102c058414781b6053c7ad8f79050e18940f181470ec6492c3f487350816396423e8079000e116a560c4ef09ca13ac7b78f731ee22a2e24a924288bb157422e4749810e4b62006c00d1eca117c31294ea87873de4058ce5901d63dac0f180d5019e))) (q (ReplayFast.packedGroup 6 0x9961b68f7b039a103472c806306220aac9a780e11eca02c439492cf0e5e09947b784ef083509962068e5908d2103413242ab862207342068e5900c6037c26e840f08363dbc440850109f63dcc7bb8f71090a0aac24c81f103ee09047ae8f6b1eca0e74a5f823d1ec1106e23e871c881f103405d8e5886db0734031831b06da03821e2c40d1cb20a4c14c8f6329ca3d821b6c063039a00847b9840d1cb213fc7b885031ede4d043f487390a0a3ddc24282c3078a3d8c03a830b881a39640058d23000600f401d8f6d1ec2090c3c4836d06150f1620689431cb10d9e270847327190aa67b383c30a0613ec7bd8f71050e090c1258f611eca0a5ca57428183ea07dc3b24217842e13ec7b884c11eda104c7ba849108d5085e10b80632b150966280821588de104c20d8214847f018c9a58217821207e67b981e39ed20d9c1b18f5b047e3daa0ccc28f07861ccc03d410d9eb607cc12c40bb81d63d7c059cf7502ea3da2058ce5907863d9c059831b062e0c547bd8f631eca18a4149872901763dbc23e80b0817739640758f5f0e8a3d6c1e18f67062e3d8c149831b1ef618a418a8f650e524b3c397878f24960b0c7b980af0286000c03c84710906119c7b640b788fa524a030c06300d647647b2872f0fbe073407083251ef613ac4d54021821207e2006cf5f1cb200840068a5280430e14031802106364d62006c06b001900867af8e591ece008426e806301c221c422c8f6280430c94006c8711ec5002e01781e31ede02ec7ae800b09ba13b427382171eed002e0308f6300163ddc0f18f6f00c63dd401082c3078600347b98f6701be176418d83150b8a3dec7b2862d1cfa1fcc229402183c63dbc10c8f5b1eea01847b1800b1eee02ec7ae810d0042009c05b81e703e63d7c7b584a70bb61c4472c84251ef63dc4316841103324d5c7b9886d0fca492c5108f688333176c06580df247a0f4c0cc8f7c816f08647ad80b7021a103c96c4217878a3dc2030c00b1eee0a0418e8f65064a3dec04480b7062e3d9c1e182191eb601841918f6b03e61d3c3fa8453106e1df406f806305523d7c1f381f3042e1712229c0bb1eba078c7b7857d0b2212d47b842a985020c747b28089016e0c5c7b383c304323d6c03083231ed607cc3a787f5064a3dec06f800b1eee02ec7ae81e31ede3dd42ed8425247a3dc42be84b485030a040058f77001a08647ad80b7021a114c72c84a71ebe079c22b8f7b05524b6222bc1e31ede00b47bc8a0700263d9a229c2191eb6002c7bb800d016e0434207872703e6051a212c4fd2fd1103e0058f7701763d74017808b1ee213f41e2c591097d0a060058f77001a02ec7ae82191eb602dc0868021004e018c7b9935709ee3d7c07081e7020639647ba85d90b8a16447b8808b0e4d0036010802700c6038c16180e109ee3dca005c00b1ec6003419182191eb607d40f18f6f0aba02ec7ae80b7021a0a040a48089118a3d92140c02d0e9a1894143400d9ed6078c7b7810d04323d6c1df87630fd21d740058f6303ea157403080b705020524425800c850302ec7ae81271a460f0c7b383172f1e18943a6400b85023d9c0f18f6f078a3dec316840f04323d6c0fa855d016e04343a6800b0291103e0f18f6f04323d6c08683151eca28e41df43c585023d9c10c8f5b03ea078c7b7855d016e043418d87e702920aa605d8f5d005e00b4044808b1eca0aa47b8428184323d6c0fa81e31ede157405b810d07860a0472c84a71ebe103c7bd8149005a02247b283c52f3d103e1e182191eb607d40f18f6f0aba02dc0c8c62d084a06421e2c0bb1eba078c7b782191eb604341c1839d1ed60efc3e7941e85030f0c10c8f5b03ea078c7b7855d01763d7405b802f005a0a3c0c8862d1ef60a04044808b1eca3dc419082a989fe0ae40d084be850308647ad80b703ea078c7b7855d021a05220c8d43d28ca117a05dc0bb03223dec10c8f5b03da021c0f18f6f016e0434010802700c60c6c3f3828101c204247b984e125b10a060c88f7b04323d6c0f6808703c63dbc03080b709ba13fc28284f90e9e3dc47bb8f730fd210442ae840f08ad02ee7b38281078602ec7b183c503c63dbc10c8f5b0042009c03184dd09c203847b98103296239644388f5e85030f0c0c88f7b01763d8c10c8f5b03da078c7b780b7021a00bc06f832706423dac7b283870552223c1e2419183223d9c1e1863483231db406f81e31ede02ec7b182191eb607b40868063062a0c647b28f6b04820e1c140888d0c6a3ddc7ba878b05861d9c7b98453032118d60f186351edd1db60f18f6f09de02ec7b1862d04323d6c0f68087016e043496c874d83c63dbc10c8f5b021a0084013806301c60b0c0708f7309ee13cc7bb88891ee102ee01680bb0e9a0f0c2858f668e9b1d341e2476189ee17642e2474d83c63dbc10c8f5b0042009c03184dd09de13b42708f7b1eee3dcc192974926b2038408184591cb102ee2dc80bb1ef118d627783c584323d6c04381ed021a02dc96c40bb9ed606140f18f6f04323d6c010802700c618d419287e7078a137427080e1264202ea1e2c21903c6061431a83250fce3d6c0f6808700c202dc3a687d11e020f147b283831f1118d6839863d0d9604a2198c4f51ee509e6066924e83f7130419841e383c614047bb82191eb613740fa84f51ee60b0c08680b709f6) (q (ReplayFast.packedGroup 6 0x3d8c181840d1cb20a3c1e1805f00c6104c05592e701163dc427d80e106423dec058862505d611c492140b180063d8c3e9822c8157004c7b780ab249e02ac0098f6f09f63dc4045846b0c4a02c205bc0771ee600940098f6f006a000c7b18303081a396414783c300be022428894d925ce1894416873300f23db420980ab28ea56b47b894a51ef502ae2068e59006a000c7b18471033101e601e84810da501de01280131ede01b401a80031ec60c0c2068e59051e0f0c02f806309ea01dc7bc81cd01c20c847b2808900f24b9c28887330c4a506c9178f6c80f301dc0098f6f00da13d40318f79039a03841938f6b06423d942068e59006a000c7b1828f015607a42388f5f256e4af413e407780f2004c7b780b700ee3dc47bd80131ede13d4031806d00f202ec05594a31eca198c0018f63004a00d4181840d1cb20a3c3428728817701dc7b8808b0162004c7b78079016f1894bce40b1804a00d40018f630606103472c828f0786017c22840ab9ed607dc7bb92ab276d01e67bd8025006a000c7b18303081a396423881991ef2217c314868880ef000c0098f6f006a3dec03b8f6b004a3d8c2068e59078601e42388133065a495a03cc0130b6101de0098f6f09ea00942068e59006a000c7b1828f13c900960098f6f00da00d40018f630606103472c828f0786018c26e8219021a3daca518f65004a3dcc03b80791ef648bc7b6803d00e61cbc7bc92cf0c521ca2012c0251eee00d40018f6306060f0c2068e59051e08640868f6b00263dbc03684e509be3dec7b88093278501e603180131ede01b403b8f7b09d63dc426e803500063d8c18183c3081a39641478219021a3daca518f650c4a1ca492192cf0e5e0c3203bc0251eee00d40018f6306060f0c2068e59051e08640868f6b00263dbc0368396804b00d40018f6306060f0c2068e59051e08640868f6b00263dbc036806309c613c42748f731ef63dc419392da8027009405f8219002500960018f630e96103472c8035051e0c0c1e1841b1ef1004e0098f73006a000c7b18303081a396414783c31eb63da4012862500ee3dec7bc841b09da3ddc00681751ee901de0128625081a396401a80031ec63d6c0098f7306060a3c1e18063015613bc0c880a30a2215747b28f7709ee528c9554025806a000c7b18303081a396414783c300be00947bd862d09de08b422840259eb6004c7b9803500063d8c181840d1cb20a3c1e180631ef218ac23e822d1d161c8c9608f711eee00340128f650f2e1ca2012d7a9004a58c2009c03500063d8c181840d1cb20a3c1e1847b09c21d2c38e400380060c9401a91ad000600d42068e59002628b417f83251ef60c747b283231ed601dc23883c3081a396403c855f0fbe1a1a03cc2ff064a3dec18e8f6506463dac03b840d1cb20f0c27784eb09e23dbc7b88f77091e3de47b6941b0e5e1cdc3d8889106663d7c1f285dd125e06b415684251eb901de2068e59078611c4044805f0cc63dc4bc08f6d007a01dc39787370f6222447b48f5f02b63d6c0f9883709de01868638f6e8027000c18e8f65064a3dec01a83c3081a39647bc829b00263d843d689e70cc61ebc7b887332f02506c7b64013806a000c7bc840d1cb20a6c17f80df00d60f0c0058243002645d47b6941b0e6e1ec419782bb255e12e2009c243006a103472c829b00060c747b283251ef6037c068806b00163dc4331806128363db402c803308263dbc23e8b28800701ac03180031ee64b6c7b8807900263dba03cc0031ee601ac03184f500f1004e0018f7300d6018c0098f7709ee01e61c280e08027000c7b9806b1ef200d42068e5900c6073407084f91ef6189c18386070e45000e03580350652103472c80631ef2073414d848501c202c41548f6f00263dec28284ff1eee3dc414087850aba05148a880030fd21ce403c40b19ef200d42838329016229347b740b18c4a103472c8485006a0f0c0098f7b09fe3dc49a087e90e725e4a01acf67006a3de203cc47b0da500d62068e59039a00d431283c500f23d8c11f94e5081e3d8401d80b11ede189c23e8f7b00ee13fc282872f1ee23ddc3f091511ed215743c140b1862e103472c8217066101e601a81cd00c618a43158f7b1ede0c6c17b4035881a396401a806b1ec60a4c47e803500f201b403586450e22560a03cc40d1cb201ac7b1829300d202ec7b5830f021900d60e6840d1cb2002c0318d23006a0a4c14c8f631ec23da49a5824309ba0d7c05d87891eda01e4a0a8f6e80f33db427d84f5008d00d61b68f7b039a103472c806304ca00d47b1864505564d3c0708f6501620c6404487291ed61e34967872f00f6103472c84831eda3dd47648ac11e0a3dda01ac26506da3dec0e68063269600d47b79073049a3dcc27984f71ee23ddc2068e59082202dc3f4873908fa07341858078849b103472c847d039a002c69182c308a63d8412187891eda0d9c01e87e90e721b4a01ac00b0a0213ec23284631eee3dc4126803505064922126c08b081a396418b81cd00c622047b984850586017c69186d309821cdc39c87331eda2134404865d112618147af84431eea1514390815d1eb607d412683691ed509960e6840d1cb2018c1328f63047e0c5ca728f61081e114c7b78881042e3dca229c40d1cb211f401d84dd285601dc7b8872f09fa1f847bb845d0f09) (ReplayFast.packedGroup 6 0x2fac5f18bfd0a524ce41c78873102e4a3c2ba8bce88370f1460085ad0b4a169c2cf85d30bae2f5c54c8beb0a4e2f8c3458bfd26720e3c43a880d103e497ca43945321ba160a207c96512c20e5c19885ee881b5854aa043c5872e25844b2975117c649ec2b48bd70a4a15cc5e785ad17fa4a3cba78818878717cc325862e872f0e5c2dd8be32b7219f45fc87090cde5a1460086e52d3a2f3c32a86ec872f16fc384896112ca176c1cb869300c50e5e11a820d0b7656e438a83b9177e19f45fc86d72e850e3e4a88be287134fdc9ca4079876201e21c2c12d0a8503a6367834b069a068c07441b7825a06da1b6c099242a0b521b3c6d70db231ca1acc60105710cce17e82f3075a5e7a198d7cf0d510cbe8cc8e76865b0dcc1ba83232f1d0c4e259958f0cc904ce2f9813284ff09fc38b424f849e5b3a188c3cd04fe43f2187c25f061b1b6c437870110821ef4bf1860e861705341bc4301ae7a2c0a17bc5a903c2075c1d7972885d749bc00242c384da09c433f931c857f00c4a6a42ad8a4a1b9406142ab8d9a0d3c1a684372bd50aa62de86950e250a3632486e325d50a063738817108e46d213fc403080243cc38a427d834606a4102859484f7025415f955884cb10749274263979610d45e14259a9c609642168b2484b310d4a71424dad8a1bba11fc37b29e508f60458fde847703140678238843321a435b860c842f199ca808388801b0ec40064215823606920fdc41d08d507e633d8677171507ce33d8b8e83db13fc3a140f584be03d41ad41e98cfe55ca0f1c20b2555066621184bc83231b6c914416982d2064447981990b9243b20ccd0f105263b720c8c8ef05320a3477a85c91de105a60b490bd226a1724897416982d2064414590c50b9245b20c8cecb0b923d5a0b4d5c122d1051e95595832ea2082c38485c50aaa118c4f841438cfe0cf43544133886a04c2086c6b7243502de37286e31406330c50280b72ea6330205bc6e5016e2f6cb9e8671198903d6a9b86108183468c8bd8387214502fe119940c817b3aec1d040bb8cfe1aa205bc6e51669000e0018fc91f5e0af47df40b38e161002058c34b293502ae367837280f30cf420040778ce612cca2f907880c75d04bea80e0806b01ac01a4061868e19c4130838f054e3ae40d98358804b04b4ae4854280270b3496b8354802310ec2ab86cb2bd5003633f97b280170ebc370841e80131b341b84007864e531a002c3b30809000e001917705824422001c2c5057e43fa000c001000a3d9a000c00b1ec6051c00181091ee6002c7b1800904323d6c2068e590002030405e80e30626001c7bd80730e5e0044b01400b881a39640598f5f0006038c0058f61265a1ce44048001061e3dac1888f7b018e1cc47b98f79090a224c4f4400b80020c0c7b383091eca000c06582d728a9002600180cd019603144fd8001000603142068e5900c616e47b58305144a07e47b3400580020c147b583030009000600180c70002002413194b080130004206800d0006042c0048f7100160182004c2191eb6103427584e90011003600080bf04323d6c00180e3019a032c062840d1cb2018c084845b1ee63dec271800d1eee3d8c3888f6b10f240b2006c00b1ede138c2728f771ef618ec12c400b84323d6c001840d09c213bc2768f73296200267bd800d1eed00060048001000b16e47b140018026002c7b0823d27c2004c00180e3081a3964039807900020012005c0251ece004c00482191eb6000c2068e5900ee00140fa81e71eee3d7ca5880790e5e4b3c0058f6f01ea26c2005c00304323d6c0f38f5f296207d47bb81ed1eba004c06680c7018a002c05581fb1ed902ae02c8413006608ec13d8625273901e600182191eb6079c7af94b103ea3ddc071840d1cb23c4403d8f6d0d1e3dbc7648f74800b00947b3801304323d6c00180e3019a103472c805f106e4b9c3b5918b0e5e1e34002807b04f611c422a862508da3dba03bc2191eb6000c071840d1cb202d43c84025802608647ad800301c6103472c81051ebe079c3c840138006033406580c510f1002610c8f5b1ed607cc00180e3018e103472c800b00263d8c03b8089011600247b28f71049601e47b691751ec200947b981090155009600580891eca092c0458f710006031c8ba8f61001208647ad81f301c6103472c802501573d9c0a192bf2f1101e603b8009000208647ad81f30006038c2068e5900f23d9c0848f730902539c03a407980ee002410c8f5b03e608647ad9603081a3964397876880ef08647ad81f30006038c2068e5900be20dc973872f0efa1d7403c802500ee3d9c3b48f6c80f308647ad81f30006038c2068e5900be002c0318f73296204247af8f6725a20f9ca0c8f5d10ce05a203bc2191eb607cc2068e590006038c06380c50016348c0128f671ed20d7c01a8f6100760a54180933c806b090c3c44025881a078c72c401384323d6c7b581f30006038c2068e590f3240b2001c0131ede009400185010c0e3dda001c0771ee6004c7b7803500063d8c181840d1cb20a3c03c872f259e09fc312821480f301dc7b980131ede103472c803500063d8c14783c300f201ec7b684712751009603b8f73004a004c7b7803500063d8c181840d1cb20a3c1e180ab1eda00f4240933d05d6022c51440ab816e3d94048802500263dbc03680350006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122624484ef876a1c2c46881ee89130ed456e8489076a2a6c1d68aa7068e1bf494484db8ce62b7a244c3b515a60eb45538a9b15921c3409584ef076a2b240958a5d0ade2aec22a870d0a5a156421383ad154e1bf454d86db0576143456f867310d2136c3f692050912194c43144ef8dce2b4c1a386fd159e14a42d7881b157613bc56c884b8cee555a40dd28f10364a92423c6fb0dfa2e9a419c6d7269120b610281a690335d1445d47f58daa40f23f9c717106a1f9e2d697368fbf03fc9b047af8f5e2f3432d8afa8fa71b8c32886ea8fa32adc3288a788f9f26a41f547af8ca25af23d6c68706651e760d880008f330234179478f8f1e186a3cbc25f2a4d1e4e33b830e8f2300bc00f81408f1f164c13486228f1b061cb3492fa8e9b1d34601478ba4ba1dba3c2d747195d06de096945d036d1e0e37e8f30865b1b34196477d91ca49d40d1476d868e097c3164769841e55423b3c6cd069e58da3b2c70d0e165dac310476397de2a5c1078bba8eab03cc552812d18391d46bbd85588e9f565c2ca474da2e22a72268cab5179645c464d44c7898e13342688fe28e971b2436786088e8b09f42cd47438b5e14a42b090788e6716bc2868076827b04d409e80328e63053445a44538b42114a207c107081d1ca623c88e08e4f0ecca8347238cea5c5a38ec2951ded1b4e07697928ba300b42e8459187663f820f7c5912555003e0f7800e88cb15bc23241fb8d8a07ea05fc51b017d1b0e2ea88fa8d2b02349a641d9867a0762347c0cf2f891a260d78ff68ac719fc2b142d18b420b42100c0852ef906ae10081aa8d0f03f4a1846858cf25022331c0672969197612297208c831b6436146358cfe5c6a316c671202118a636d94508c4f19dcb2546118daa519a306c6d921d5181e372923e8ba3006c9da45b98b4e5c622d8c6791d711646ae196748ac70ec4b79455f875649da2a1c5c324a914ae2d191928a23195484844fb8daa1b6c5f644eb80aa4a62248c3471d090e3eafb91b083f71b340fd412f886a28ea079c41f180203cc097867d219504be079841f180225844b29751267503ce20f8c0117c61b941c78bf3025e03cc5df9087084b16b420d959a828f1b041c5412f825e2fe420f8c01219212440a38bd7025e2fe420f8c01086a1092248c12f0cee2fe20a3c12f17f2107c6008be30dca051c5e786550dd621d441e86d52aee19dc35b885c828f03cc5df838f17e6083c54c841f18022f8c372813b025e2fe44b089650ade119c0a395b917fa19dc8ea412f871e2fcc0798bbf025e2f5c1078a990b5204ec2778bcf17c619f420f8c0112c22594ba98bfd09d621ec43987ef102e124427d97ab084e481a27dc38f17e6148c296928f0b5e2faa277c56f13e904be5f184ef0cfa03cc5df838f17e6083c54c841f18021b5429c812f0b5a16bc5f585a32326515c5d683b52c2a2172277c96112ca21d4275975317f913ae20f8c010dc61bba212d0210de1107e1c78bf3083e143494b8bce883f49ecb288bd7084a2a6420f9644884b59445eb838f17e61b7421284ef17d615e42758bce884b1094b2244ebab6e4a4a212d65117ae13ac216842523dd13be2d1866f244e585220fc38f17e603cc5df820f0ba220c4406841e89d710b41c78bf301e62efc37f86b92b722eb4b11853d095a203441892850ba216b4107891b1531139e33f97b889cb1b6491091ef0be258b2271c6cf21fa163c48744bf9066172a140c3ab2eb503ce74b84bf17f20a0426f80f32c72300226fc34109b903ce5f1896512c212fc5fc975317fa1b9c0798afd0ca21bac43a86d51532137c19e8b61015202646a2970a89bf1a444b2896117c612fc5fc975317fa1b9c1c78bf315fa1944375887d106a19f435485070b9616b4a77428192ca258425f8bf92ea62ff45f18683179e11549548c010c9e4a8c43989f70501137633e97c8897f55e45f192a918020e3c5f9896112ca226c2d695b9175a170c2e083ab079a49bc202820d094d12f61c0973e81e727dc0798be2896b1a2c74b40f3835a0f941c78bf3096a4aa460083cd175a5a0c33796152f7203cc5eb44b58766089c2018381071e089c995960b175a3004372840c894f4bfc76344998b824faa097cbd717c61494372838f17e62efc377942710ea21cc107880d102e521c92f85630a56010c09787510eb2220a079c5250dca1bbca13887510e621f44068817106a521c92f85630a56172c02181e7025e03cc3aa9376892325844b2864f2ea22ff2236c4ab273a12a2234c5f323cd119e296891e847f0ecc11f4465827a10f42ab445f9d264ca4983445d8ad626b222dc1872c751166293951d0b06115e095965e88a751e4bc082d088a31b7caf1441b87721c5a207c4f9000d0e3e228838f24f630021c7c451071e560c5fe840f179e106c32785e717c65e74b204451871e560c5fe840f179e15dc2b58c0117c62f5c7e2962e884b14945f144238dae192c2f98677248e479a20fd62f17c5106e2078bcf071e16942cf8bd717d610b43ab881310fa4a8cac18bfc881f0e3c8e88c012b06103c5fe866f0cfa19045fc8bd717c619242f9843521a2415c306440f8aea14641c7896112ca17b49c286a1020a08844d743c58b4a461a1cbc6e129050e3e2df838f0a3e25844b29447135e0f8438a438f872e1a8420d840f078a30042d685bb0d16) (ReplayFast.packedGroup 6 0x27f42b78429030204ec1069239027623344b3812b01aa01ac0348e892b8e072c4ce915d25f649cc517405d8dea01744b3805d00d2019c3db820d02f2251409587fa8f6f01a4035837707720174471947712890176471806900ce273c0958179041a01742cbc06b00d2019c1bb837507720d141f587b72b361f6412b895910ee3b1c478405d91c61bd445889cf13ca01740348067025605e410688390b5a0354063823900d628642d78a2f0b460ddc74495c70772165c40d899c907301ac03485cd10721f741f583b906ed279609585750851273e37a9041143238044e1d5c7133926fe45889b980da019cb4548b193723aac09586f513be24e44589041137d22c647189b90dea277c4e7805d1d56028c0368069027622c44e1820f094e41442ae90cc939f01a4033856b030126e6034806b06ee0ee410688e30dea277c0519477138526ce2b594809357146435249a38b4a179a471c9a31356238c4d986f9136319cc79848e39346238c4d5d2971371238eae188e293530a5477949938b4a4f224b2c25721050c461d583cd2b520c424b0d73b04fd20ae415895119e2196464f49518ca6193464d482b96562d4c3258b568e531ca47a7882b23d910a6033842892873264a6e8b74923f0c7c3a547299cc61ca47a0460d8c1a0d5c35d86c12065246e2d4855a802315bc008411f8dc2047c2a484ea90d717f4121861c90070d1c3da92f710d6095c2f896f8863b55fca38969a85bb2b5c8b88cb884f345c462740e58c76493c915850101ca1a8494a870902e617aa072d24f019a18ec91586a70102012422793fb01be246c18e922b249e037c06680dd0a02247c31d86a7010201249218279089e4a6c0a9832929321a8438482dd0cfe250c2cc80e5100624ac39e817312c924ae5748b908e7b1cf47fc4803a0de200c5508acb1512486456840e584f2113c0a994991256258407288031f4e25448874961889e05cc9f4902f12c125967d6911f099e44b24b0c8032045254626790b50b9244823cec79d036606c480d479d800206bc7d040e59f321e74072492b9f0a426c267909e923f18ec040804900364a6c227924304f2247c0d282d10af624aa4a1c2dd291a1e1a495d1ab1fa2133c8df491fa7f61a9c48dc6a10e124d143c348e58e061a82462c08f1f651cf67c981b5035e3dfa390c1b1001d1b1e86f8fed2846412a31bcfd3036a433a1afc7a90e450c7618e86cf0e7a00741b1807d089e18ec0a9828506f60d7c31b83a10c6a0d0c9d786a68c6f4ebc9fd435f863a18ec1af8709275e1a8230cd07121c63fcca11904e86bf3e243639461112d0c7618e835f0e410c7639e836300fa006c00c844f02ee05c40b5815304f2526403387030e0e1b2438281e1063a18dc17d83a124ae06a430c8f9b1006373231bc44f112e1c1c3818153002a0bf218ec7050d921c1c31b831d24861d142ca8fc71d3118de1d092430e8918666ae800109923562285c1d72c164ab215ec2bd1f4d09e602684930102104c249827882a7012c121850b0102032c06694d702a64ea447245b788ea16da244d1dd23e211cc8fe415380ce012c12181530a16020406280cb29ae231431b937b020609c4472891b0c3209ac22793f10696122248dc4392e591226244972e918b012c285808101962314a6b490f810a022c7c540b1816202f495648e1875a0e82285c24311c25b3c02582710a1609ac34086a2828b15740a248fb8ace16942ad4557827a155a1c3c387181123ce36888ef8a6a14cc01948e191c2090c472c04b04e217e4bbc48e1a45a090c470850b2d9e1a9a470c04b09261a2c462c2431cba09c245dc7170bd2103c2f348b58e1619bc1ed94c92ce21c52447c05104e1042e119810a911b147c35246898cee3d12039c6892e6a01ca444c6db025a469205ec0bd0751220e0d08535025121e60488ed090e3080c1cd88e490db54a4375486787560e82431c8631506192453f48638c9a195c56e485f83d607d482a484b8e2a43cc38b47f783ae07842d196fa80e700e407580728fd713b423b93c1007a4d4a3c7c6810f1e537c21b44ef8d9a18fa272d679173619d467944db84be550c326945889131c2cb1282e70d51121e92f87eb090d11ae1da8ac908d62afc1d68aa71536122456c84ef15ba1b9c29283470dfa136c27244d38e1a1c2c2ba899289130ed456484ef15ba1b9c2358abf0a4a2a6c1d68aa7068e1bf4425446b876a2a6c1d68aa7068e1bf4386846b091215642968acf0db62b2456f86730fed1226244846b0e1a134c2b585528fef218c44244d3876a14b4567812b15360eb455383470dfa1b6c56492fb0f66218c56f446b876a122446688d10e1a1c2c2358567132511ae1da8a9b1506109c24483ad154e0d1c37e86db1592217c567852908d60b9c56f88630f66550c56c962515ba1b9c2fb856b09a511ae1da8adf076a0eb4553848910be2b3c386886715762a6c5418427068e1bf436d8ac90ce612cc43187b30fee550c1aa84d915b2095c04a84392c4a0bcc2358add29d611548ac82892321218e294927f20f216b4ac18fdb15b9217e54d886d0f66218c42f486d95365c3c97d4867af1612dca3944698c9611a2431c3b910c316ec38b485f8f7e14b447a818522b9134e25986730e1a1c9443087f71042134c8a190788d2f0f8434b481b830a1f3a3f6c34f26c9)) (q (ReplayFast.packedGroup 6 0x20e22a1c67912cd116600b85bb0a8627520edc7fb002e326c4e884d1075e169c1148c7f17964104763812b10ea575c0ed880d103e321c0ca968708b125be2dd90e892cf0984444495b802e445a268d29b09a1255663e8525192619c44aa49598b764574b53859892ab10d44a2c35123dd24fe5b8967b178913462688c730cee31e41a8968318dd1ede372867306a25502268c3670f6e1344473c4350cee0d4443491ef101e1accaa088e69137434464047fb993631fc54287fa8f6f244c3db8367086a226a3dbc7b7127e244c2d1867f076a1c3c221857b086a389a49fc7b70b763ff449cc0170e2e0f8c4ea49139936241664c86730261226e44d867906a221a48f7975d107e149429d82611789226e1a88b7b11362dc2480c2a7042d23f6a02859891ef47bc359954091cf4344642413186a2239a063c435018e1ac4359939b02610c061808ba2828f22143df81872b064aac2d683b9028e58ea478c2b92f3e0c7c38a48e7ad0631fa1afc35f2c3522c62d6845a86bf0d7c42247b786ce1edc6388c7318ee23c4b3f84b311ce1c4a3dbc01706ce23dc21a87b71162271c64588fd19125d44955867f07722dcc480853d0d825372480c81110825a5c73748fd9162322c21a8b210c9a4d223dbcc0d0f6e305247bcc870a4e23dcac185ad244a326247bcc870a4e325c64c85f711ee59fc38948f7896619cc1a891da91e314a463748eb8cae192459348e78d06425a18ec4b30639233600b97b0916310d441cc67726311ede25984350a4e1d5c408880b10ae49fcb4d963f0b0112f637186ec883f105c2ca43518f6e1be425e883906a223346258c7711ce1c5c2d685bb1926582c55c88b1083d239e1ed87b691bf0ebcae548b18d7204b445848cd91d620e42dd85ad0df232841a88c770f6e03cc46f812d0256239c46648eba1d21eda473cab9041a575a471cc79086a326a1a8c8e3107229742b888e706a21eda473c6f91932328441c85a10dc21edc37f946116f259ec0794351802e14b42d085592a1e1b84b8684412a7e0d4401986d103425daa471d6510256237e37c86ff01e63f0c65048d9afae31e2469c5bb0e2522c629f92912e6d12f637c86fb116212f42dd8c8a897b1bec25e86f9191512f600b87b7079a3ce425e86f91942005c45885c30b8216b43db83cd1e720eac9378405041a233637c8c93094e320a458d0fd0f6d20e637c86fb1915206e2dd85e88fa716ec8ae892303851ede37e86f918291e5e084934a81871abc35c80c28e570614a344725907e035238ec67701a9165e3399520892342fc0794429a166444c2e4910e802f56ec00b40a38df61bb2036d37d265501ae326960c80d316845094067875e579a02ec6812f71008e0ed89db03ad005e00b806d2b86028c02e837f0ade571c01180671492298c0358a1080cf01741bf95c300da028c2b795c7004641ac033896714aa28644fe899d0be6149437386fd2a860d1c9c7406780ba0dfcae1806d014615bcae380230ca2019c4aa8a0d13da262c292834720b6293a033c05d06fe570c03680a30ade571c01186e30ca2019c063893e80cf01741bf95c300da028c2b795c7004619dcb9e4023a0d6241446c88f711fa23ac47888df22ce1b8c2f985250dfa124200bc06d2b8601741bf906b00d2019c00b890511b223dc47e91670dc619242f98fab10ea21cc46987b50cfe165cae388df0dfa0d1c97d8725025605ec91c88f12f721494475401780da01741bf80170046570c508402380da570c02e837f00462924531806b8cae10a2011c06d00ba0dfc00bc0170ca2193452a40178046005c036827100d6019cb8e45979372028a214c06d2b8601741bf8a4912b6298c37286eb2b8e21d43cb8990825f0ed417a406dab8601741bf806d120a23f437189010df2283a036c06b00d204bc21483790772165c12b806c8b2f238c02e837f20d601ac033882914d60ca4860406d80ba0dfc051806d025e27f4ae18a6312ce41ac00b802304d6165c2f88a6b14321be437385252b8e4e5c4ce45978d0204bc02e837f014601b430d842712ce28642cb88150f7a4bdc4e14597a4be27f2214c05d06fe259c051806d13fa005c01183450d9a1c7450c825704d60d5434087bb0c36204c213925e825f570c0358069025e0ee41bc83450d9a0d2c214871d04ae0d543de887f0fa6165c4c8471d80d6019c41491472e01165e37e80a300da570c02e837f20d627cc50886e50a4a1bbc40188748853028c0358069025e0ee41bc834500da570c4ad893f128a1944292905b01e504be09795c312b61b8c32895c7130a072e07981818ce61bb2097c0a32b8601ac033812f0e3a01b4ae3898503021f4c43a87b525ee25e4b958996830326144f989912d92296a097c8e32b860fa43ec88770fa63b1c50840a380ba0dfc05189df11ce24e409780a304be273412d89130d02095c471806b00d2019c38e91472c321b344e983790ca21b8c395412f80ba24e41bf89df0146239c09789d30fa621d43da92f72b8e25ba097c0a32b7e27344ec8657216d035637d886880db01b4033856f2ac102be0578074818f19dc097405d80ba238c0e587b7018e278c372806900ce03540bc812b127e54f4ae3897281ab08342cb893e818f22c406a80c700d2019c2b78429030204ec11c47b7916215d44df41cb80ba22c437a806900ce) (q (ReplayFast.packedGroup 6 0x21a43df87a524e21f4c3fd80612a1e0f3a030cbc700c2322a3fdc915079e2dca3e9c971079e30322c2c14711660f3c55941e580421b540a3835103ca0f44abc8e97255616b4341845d243e1f4c0c3886f08b6210435e86c10b0a540c0798c9d04c259f22c2c6bd0b0a2de23e9c14708ba3a5c34183510e5a2a1c8a68ab88e5b3a5c349869107a201ac37085a907665004002821b12f2270c13681cd0006245222ece970d260f44abc867f2a0a4cac180c96706610796180802183ca00821e2c6e10e59008660889d10daa051c1a88bcb0042323c1e28ab5110a49fc22e8c87079f55e41bd84990b86244c1e7445d929e31fa1e2c6d5078a2dd41a3806b06a216a464c82a71e8a250c0c283b92556325c371902b0bee12b425992212c66321a1e2c34700d60d44006867f07620cf42738c87156a061c4428f450f7e0a841c581d905f20ee49cc80f9080900864e8814700d6169411a83c50ad616fc01085ee828f051c098c7d30262326c36b8c4d00d60d443fd960b192a2aec107886f1082248c22e83db21d21c542d686831942173c84b84c1146d248e3fd86d706a2221493f867f075a5ecc6468c95190a16bc83c8ca08ff727842d28a248fa704c42adcc9b0cee2f4460b86d706a21c043de9543165504c62ad8131028f19dc0f24131828e248c09886d513ae28b43e9973d0daa0d443fd917f07724aac59349d7ac1628823e9c35117921f4c5e64923828e01ac5148a2d2cde16942b5890513ae248a516c3510c9212f2514c06b028e16944e88a258ad6283e4828923ad1e018a482c5bf124513461d784d0828f051c2adcc470cee2ec4b9e8b10828f241433b8905028e0c041a88a0f2aca0984b418b70828f241403581470ab61b541a8888b10ba20d443a9167141e5cf445895830b5a5cdc5914a0f86a25a0c5e248b186a25a0c64047d3aab645fa2adc4e71441051e48283510daa217443a87010f7a01ac2b587d309ce459c51083010ab604ac97d8bc7028e2f322adc06b0ad61f4c2d284e70dc20d44733855b0a461b3c298974111620ee499b9229041a0ca42f485ef0b7e147c34393a51e8626445074a2195265cf453c48b186a24aac38b8c131162322240ec651192d101e40e858680430f4474b837b0042101a50cc37b04fd20ee41d88512cb9284ebe380e0917722ec38947d38b4a14b43e94a118a5a4572507c78905e528360659236828b471c81891b7028a46f2503d79f05f128167e991c1099e46ba501c1b3110d27f6115821b247a21e40cd8f1c93eb1d044fa43f987f2212a4fdc9fb13fa13142608fca93fb469c2678fcc93f73f3c8dc84c9235127d64fa871693ef16fc38b49f585a25bea2dcd2ad2f19134609d85a9045215ac0f085ef2daa246a22ecbd104c22dea0a2c1f5021e0512146c5a90b72117409d856b0452246c2f785e900a61d04011406b80d613441e68f39051a1c6e1c089f4851b134403583cd0e3631cc63c92ab18ea2c745e1825f051a0d1443394eb27a5256e1d583cd1e72256c1a0895492b7101411889af0e325b44353489b8682226a4aac9af0e29226e48989af2d111f8e1e68b8d21f90e1607b81a506a656221b3c5bb21f9098e2d3895a83b71b94376406ba53601aa054c0fb015101ae268806b18e631e40ed887506ce0d4498641dba2ce59bc63a406b83b601ac62384d117620d4433b84352c162aa4096975c80d7076c1b3835113f61f8c131867710d21c0441f880f0fba0e14035889b25560ee44fb895484c71f8c1b383510cfe19dc4aa886910ba20fc4078831070a01ac44d958303de16b4b9b88b280d71934035948904be098a1c2ca7904b20e1457a47e386ce0d4463f8a850a4a07943f149fb83b6582c26849f7abde0d448bf8a86823f0334b2481c0802f005c08f4879802e21e2462c0171189258600b896091e7005c47948ef802e23ba188c017062122ee00b88ba8aaf005c2ab44eb802e13aa425c017109504f600b813c8f1f005c3c744d3802e134a398c0170e611d9e00b876693eb005cb9f40e9802e03a2207c017081d09fe00b827e8663005c19842ab802e0aaa44fc017113d0bae00b82ea80c7005c0314789802e1e22010c0170041001e00b80068383005c0e049f3802e5b822c9c0170b250f3e00b83ce93e3005ca7749ed802e5d4a4f4c0172f85279e00b97a893cb005caed4335802e0cd24f1c0172e75277e00b9748935f005c4d749db802e5da24ecc01720c1275600b89d493a7005cb5049cf802e5b4a4e6c0171e45270e00b9666937f005cb4049b9802e56aa21bc017086d267600b9574932f005ca624991802e528a4c5c017296d261600b8e9e871b005c1c64979802e50da10ec017043925ce00b944692cf005c9ab4945802e4f1a49fc01726b1244e00b926e91cf005c92040e1802e0382289c0170a2500ce00b803291b3005c90647fbacde324238dc36711ce244a22cc67f03dd019e1ed90e900ce2e320f2c6731931076eb4281e503b62f4446c8c8509a2238c2928541101649fc87485ad0b76328483c8c8c83b707940ed836706a219dc42e886910ea49c440784590e3643445e24459a1a22ac20f2c1db09a20ebca78845903ca4e4c33b88e31289079600b84d1075e53c422c85a704520d443fd88390d925a44b47974101c2410409581e50cee5a0c49f48398aa250ea3fdcbc704c6) (ReplayFast.packedGroup 6 0x193c53a43e187c25a322acc1cd0c3e188c36585fb0bfa1c2409e855895571b342fd8aa7add64e2a154c5f9039a5264220843929c20aa254ec13d1ccd2a661fe85ea9527327433a8b76942744c436f81cd0c361b2c5094a8d9df211f423c8e5f1d011eb6a6f87ad0c452a2614396cf28912a1e21d856f13e500262fe828700112a163398cac923b073448e814d0b2529f633980f294f3083c8a74a758cf62a32535c67d14c757ac9df861c94b715143684a55ac6243a2529d39905f128366248b10913f060c5068239050e041c082889e945b4bbca2d49f78a1a1cc2475c67d0d9a23aa4f9d131039a186c36585fd0aad247636683728e67196c327873116aa2ce43998b4092370734311861d0882164a473c6cd11cd0ce636f81cd0b261e24af540b386e20a1cb6783390165245633e886b2d9e5d8c13548eb8bfa0de4b6794e50d45239e123861c913f24745398657963e2c7453c8fd515e90dce1ba865706e520762fe813c8e9b0c5cbc747318cb6193c5a4465790d64f2a324c3e313ed18e62d286e1027608a42b5828d123617bc1d794612daa0782055c6830e290116b9b8a3d2519008601086d50e6202ac1ed90e90e2a16b42dd8683008a18e4324865119de4d6c66d464996a24d6c59f40458c92195c0228b55168217d408c468d8b3e1c3a055c7310042144405581cd07b643a438a968f0b5a14140f28a4f135e582c03f874d0d1a227c40e88e70ca22452473cb4f14fa1b8c1079426903b15bc236474d8e6243a4010960b0b5a02ac36a86490cae59cc40e8b550df219c4aa8473180421cc4473865118721d3467748e780422c245a8874d8dfa19cc3a647318042192432b8b0b16aa1bf43388730913f31943288b1484df00c400f826e903b1ba4324865710c6083c58b40a78036029a152c6fd05491d36b4186388e635a0c022468d8d1a2d1a31ccb370ca23332055c3d10e620dec74b81cd01561d3431c8341135d1d360e68693149d02ae010837b01b6087c0a7840301560ddc383978e8e6300842884695916e13f414240458dd21924022468d8ca23392288c51111d6144440e8b24816702cc3514021896a008231cd3a1080118069ed978c850b14b42d082838e8a046c2cd427987c60f8452742658dc214b4368402184f2008495595830d160734300820b0ade0a14353828303de18f438482648c03145428e8a2c88cb05ec1b28182850b07342b78285149e1a9c370868d0c7e261446186cb0c0217fc25584650e6204f40bd4285839a0a1418c863f0b0a0992230c18711ad10f63398c3485070a0c142846108c618e409e838d0d2a230c154826d087a016a1b4c1cd071a02ea154c6e111b227ca13cc68b039a00843a682852b064aac1058a4f06d20ee49fd86a711ca0ca40f783db0cde1c2433f87870552592493e80fb0b8a09e438497b5113e1d0436847718f0e239a3a6c68b2b064aac10583b914a6008434681cd0c7e4fec3538329130a0c641c680e103de0f6c07d866f0e120aa42e2889f04f318443ee87bd07d21dc413c8ae325ee1d3244fc5ff03c2174409c889e94a700843469583039a147451692aa949f145428e80e084f31dc413c8aaa949b4d7c1b84a4982ea05741ba4a3b8cfe1a8a517c05103ad28b61058a2987c20382199c38d0665288638586a287af0f5c1ec80e08f2f1c0c354477195e6195c5dd44ef8e12175435040218d160082132c6011441008601084ef06d24aaa010c7710042560c3228285145a191414182850dc207343cb82650c7a1b2c2ff813d0ab259bc95583e306c60dbc25c85c501c25dec223874500fa28a2516c0cd09ee4f3a510c6cb0bfe04f42aa4797839a1c242c286a12c861e5a3b8c0210ad600843b8868b145e0a1431e8a2d0a5e104ca4047718b4a1b2c2ff8a21088e5202010c68b00410e3e07097ad0ee10086374838f0af6560c32292ab06c6008432d844304b246aa322c6450c7e1404bac488f85ea223c17c438f8dd20734ac18a2f08860a14955820b06d20d8c4b986a711ca5d0401088c304ca3af41c74a398a2e0382516d3af145a493a517c64509de18fc36285ff04ca4ebc06f8a2d819a4f3a514c9d9027205e2512c01525891fde00d80a10fed2886a8f855494332e6442e440b9cca147c2059164942713ac2ac468d8d1a118c32243898a5a0e224ebc4f504c91a5e10580e085530aa434b851293a355e42828e9693870d2c1e39053231d259e119800686db19ec1b645138aea24142898a1292b70d3c98d42638b4e15d413189050a25250e1e88a1887131b841c44923a4160fa2152c6f918750a8e15182a4922b32dc5fb917115a91fee12b930e8fa7149ca8892fa8ea319dc380472d8ad616942f445858e121a8a202c22f00090e7e1e690fd0fc648f4102932b0abd0d9ebc7837883cb0d2c104820507220de20a3d04306f101ae010965100d5008603586e1028e00841b381e52c1608562af83cd075655e410a8e9686cf11740a340218042156a030c5b1099219aa010c14700d61b8401083ab079a01840f2960b2af23a5c8c78215873e52320f2c3cd1e720eac37085a50e1e0d9c2af81e511364be490881a5042a1d420f2c3cd075616fcbdf871928021012030c06b028e00841e6932b2f7e0eac33f839712b50086010867700421b540a3806b06a2079474b845d243e1cb42c2888510de)))) (q (q (ReplayFast.packedGroup 6 0x19411e411382261d7a427c47d2f0d0c4e3398312821b1bfc086427b865209ea078c0f1109d23fe47f913e83875ca40e14a138dfa5592506c67f072d27de0048f31018657d24f9d1df23ea11dc7ab4695850a12e406e947f0d29279600489be898f1b3c263915c937f0454798498b8da210642a4974a87bb0f7c1ee898a93731bf437c889f1a8a0264552411b845e169cb99811b2f19248e27b84f90e25247621d961e87830f9c1e048878362221a103c63503aa1b2c36681290412081c38b491b8ce6339a0cec3ad005e006c4f289b9055e067407043a98cfe07341c689af0d4507a606483d5043607a400282050d361c621a9c35307be06741d449159df218ac47bcffb1f023e5483a48eb8dfa1be4586488386a6220a231c4630b892336b358b7d0cea32e2458c18511ad21c6b2189de8e9f167c3a747af94a60bd23cdc12d24d11ccea2b806a8cc7096c58f40f981f20be225fc4bf2d9915661428a5c8a7b19ec3398b78898f16ec4388716870b08141c244bf81fa0be21ffc79b1d7a3cb423f8f3a86733c6c78f847d23610c2e8d9847d1e410aa647b82478d7214f20a6c1cd08b1008e11889be8043036caca40098012008433e8a87039a002408f80210cfa44c44f682a90dbe008ca6f826909ce2a2446c813d139e0ce4368814d0c2e0c2c094806907c60f6c0d3411f87c21694324856b00c5008e0108009055219f48cc824707fe131c348913107c207344f686df0ab20ee41e883e307b65bec08f84bf13e6110430b80170da2151ca2b83b703ae008c98286a8897f008412391990f5e095c0048663142616a43148b93155e52ec10784be8cc71b7c30b8a5a8ab3198c38b814f0b890ffe2d082650c2e284a154c009004207342ac8427088210ec21c82a9139e1ebc33e96f9098e246c36585fd2b2e5b3c0a68135153a0de409483e307b61c441688733034e139c1ff489f8dfa1be45b4474f8d9616ec3a788d28fa30ed4228474b8dca1b8c5f04731893a4eec389441384ae18a21b8d199255e09ac29b824886670dec1b8432f80a201540f0424d93b20782091c5130b7a22ea074c5f92b7a104ca6a4009804219f42638691039a27b419982570012109c02c80e9065e048c1dc83e307b609e4354836906521cc45d6961504991cc64918aaf0c51048e36f8617039a0aac368867d098e1a441f089ed0e2e198c0918209006a293c52696eb08d9198ea6b8378865f0734155867d098e1a444f689150c3d03a6199800900b2008430b867d098e1a440e686df0dd2105cb0793f104d603a438b83e306d60d744d783690a3e040c977972281d30ccc0048059039a0084b07826b0cfa131c34883e101d219244b9836881d3002401086df066601640e689ed27e2583c135867d24ba57e4374857b01d20324460832e81d30d2c1f0874b098e1a440e689af06d20e342e280fd2f4a3b34074432f839a00844f687af041207fc94f904080130ccc010867d098e1a441f081cd13da1b7caf586cd2c9a0cbc00483e304f21aa446184a4801319f4af585fd15120024475815f15550cbe01095eb0d960ccc33e84c7065e1c4444f44c7839a0dce35088cd0d450cbe19981cd004227b426387af0cfa105c44f83e3077257ac0fd86cd0dbe0924544825707c21c4c9f589af0cc6102c49c851f14921aa41b485eb06524dec9829199065e5eb449183728cc70ccc0e6802113da57e43d7867d082e227c1f18713135e4fac1f083db04a657ac0fd86e90af6198c8cc8369071a040c07e8eb705f20ed48b887d08cc7073401089ed2bd607ec2fd86cd0dbe092419c866304d23adc1ffc73107fd227e0e6802113da57ac0fd85fb0d9a19f436f824915121ebc12b83e1001223ac18583390cc6058c1348eb70c521cc654986730cf6194457644c787c207344f683d1098e29ac95786578762250a263c37b00110cce01081cd13da0f84b7c867d0bfa2a24b0f8333086e58ac18582790d520f8c070810101f60da41ed83b9087e008433e962b039a27b423686a906521b342fe8a890c3e17ec25c86cb123a05bc0a68129030a131a30fc3e109be0f44abc80e104120de2199c1cd004227b419987ae86171b341854333804229d40e689ed2c3e4ac4afc867d2df217f454485fb0d9a0f8419986492e82038428f86a90d420da408280fb02020ad4b9c911b2e96497430f873106ca1c444bb893922e2195c3278a7e8e634ac405896eb2d8639ac53987d08c3f19241f081cd2e82038428f80210cfa1aa407d81052e72040419483690d4227b42fe8a890d9a0de41dc83db0e220454b7d893906e645c444c84bf8c3e1f421b9ca0d0cb62a3453b4333804229d40e689ed2c3e4ac4b7c85fd0bf60f8433e86e90af6446cba5804d00a60dcc19983e307b60d9444f8183023e0ed431a4333839a00844f696f90bfa19f438a87170d2216b410484bf07fe19ec339833316f112fe32d864f0e6227dc25f8b3887ff0d448c288b086e719f40e689ed2df217f454486cd07c20dcc1bc817b07c60f6c129811f0c6a0bcc1da83fe823f19f40e6811f24fa28b253ac1cd13da02ceb7c85fd0d9a0f441bd80b2849b1b54445885d2a82204c43a86e3049a2f52263ca752c2e2abc1f487d70fb2203443b84c704992abe33d867316dd29d630887dd0f920fa453a95410dfa1be46034a758d6a1b8c1c58c048c3f) (ReplayFast.packedGroup 6 0x16d62da80c2899746ec26584c31fa21a1c8df45b5801202cc2b5811f0122023447488d505e60ca4339808d011e1bc443f87dd01e6266c4db88cb1d4216d41f7404f809e2fe2022c04517251d568a78c4b008a2ae22abc6210e7a1b2c2fd8556834316840d046118ad6046a156c13d00d106860d08ae8848f1b5412388750dd61abcafe4247901a091a154c6fd0df23072061c6df05525c7c1f08287174a002415686110dfa1be43aa80c2855b0ab4059800911061bc443e887f106a1f743c1802f0ce632cc0228abc8f071b5415680090de221d456286e50dbe0aa4b8f83e1050e2e944fb8a850a521bfc339880301e50ab636f82a92e3e0f841438ba500120ab43c186e50dd621d440694871e621bf437c87548f071e0c4dc42ad8dbe0aa4b8f83e1050e2e943408009055a1bc443a8873101a2ab4372852524be109c31085f101ae29f25d2c34b075a0f6ca6690e928c216340a34ac5a17e329a556c67301e6319456342ad93720ab454fc6730ea927de3398c1c93732a7c6328ba4910719cc0798aad18ca314a308c6ed0dca1b8c5f08ac518923292154c2a92e3e587c00486108fe3466c5e746118c22559c3f88f311ca226e4709816302de23a444184368c23585cb0a8c6518e90aa64fb86e90af6002405982a90de23cc4308887510fa1be46e787dd101a20d40798acb04b62d2c58c8045150127de017800905521fc64fb8f310df61be4adc90272be90aa6b0b96150a7a1bc46328875151e2034154428988aa1fc41448ed4826f1b2c09b97aa865b1b2c1964c8786f601e22acc4410065046e2ac8a5d28f2105434a40a7814e046a300c22f0b4e0ecc30040b3ac4a02ca63ac67b151d31ceb07873c98e31e9c79845b983fe25e2200c3ab078e100208dc22f0b4e046c2dc427f87a209fa5a1c6f916853196096957d1ea21baa547c673151d312609687f4987730ec57b4c478a1a499261dc3d9169530e636a86f110ea304c42e4c358dda304e37c80f298230ec42284237844608da604d6212339301e1a88d191c6611ec7234c058e1a0bf2600c20501c12b8e1078ae297fb1abc7564247848e21725fccb2f279a032c15c4147828e56c25f9c67d0bfa2a24b8e49518ce625425f5c09917012f8e04f905e97af0ffc252806a979f01fc23648d981222362479c59311e523660e6808d11b120be861882f2175095612a86d091b3000c414946e84ab095446c4bcd8cfa4e12231c68b08c52f2e345919494530f8c514415187c605441bc4bc3a6ba5e925dfc7cb0b8a0d0c06981c0972313e427b8718971b2a0c04c8aee85131fc477682891e192e1666f84b319e520ee41d961a966f5a0c59b4b69854e5374aa389da954b2da4679463d8cfe2a92231c7130e2a18f4105846296ff19ccbb34b7da9b623c24b0c1870a520c4a011c27f07aa1264011896096f302645c340c380121bf437c80c318392dde6748ad9041e31a25bac1090a412dbe4d789130b092da667a864d16b12d86a438cc696ab4e4c2a04b51ad4a11b2307c4550c1d238e59688e2969f1b5c9c04b498e161d94310808f0b25048e2ba81228c5f18bc6794b478dfa1be46204275a43e09d438a4b41834e080c10287168243170c0904b3f8c9226ba59cc6e50dc63332592c6b116490e9e06d82b50742080c1d345b7965a10b42db4b239646472a317cc3d054e2e6a307c5f30c5e5214307453b90de5d748f788410a75195600f8031012623cc97641cf839e1214af28f3e8b6f193c32a8cb6891312242db91d708f2474a597d7f105e92cb6217842d19752c9e49982a713412c9636b90a896473cac23b91cc96431bec37e8c2e963b5a6ca218664962f4e445394b15885a32c2159cf4f056639c2588c0992dbd0a2e1458e7495e72bcc5ac4b0ba1be11ec86d4b0394e64e9c23f463b8ca62a0a04dcef91cea11dc7c380010c7606c48004047808e026c81a463ba02a11dc80b447f8c762c0c23f84811ea52c0e7a5848323f92c067de8aee95fb2bbc32c8b9a8e7b19f42fe862085171cf414588f6935316949284729899e3f4a31dd1dd23ae121479944498892577c76d828f220d11268a289a921dd015e02b844885af18eca614237846e26ba01cc2d72c5100de01c803700010ffe1ff872886730ce479291c108f646da57cd3b729861c4a579c4b3168925662cf8958890f10b424349f58b46114209fc441027e01a20d1c53113e900be324859f12de16ec46988fd09fe12e44ac802f03452ba62968a8d082a166a3b5c2950ed5130626084cf1fc92b8e8a79261241d2b2e5bf8b852c5e2de2560c6eb10ea21dc41e82189037167c40d4ab7889e0bf255ac6bd0a812ace048808d05f52aae33f953a954b45541c697bd01c10e66bcf83990e29059621d81652445131e26386d082cb16942b592fd02ca5a4a54ec3d917752a4e2d09460951b14b4b7288b694eb21dc53a4a8787b221d209bc13f026e164a2d4c5a928ad29de259959310210aa633d842d055129d633886f90daa21a2535c4552301254633d8b68923f11548db419d804e06721ecc6db217d07961ec81e481af1b6c06b482b8ca22542288c51110550436357810c917322e44f645d1805e1742487c087121d0e661cc891e94b71b6ca7b4a538db65f7a516c6db292d116e37e845a93b71be4a7c42198dae08623b5c05f0ed51d7e79c89da847b)) (q (ReplayFast.packedGroup 6 0x115c47a40a78c02029c956436f814618140a7c2ad084a53ec19e836f029e582c1e983d50cfe0cf40e096a9048a23c2212c26d05590b660ec82d90ac50b8e0968a8085bb097c540425595ce518a051c0090cee00bc12b8192805f0b8c05182ad008a00bc0048255084a0e6409584a70dca1bb437586f910fa20d467382dd2cb62b5c53c8a5d0ade3262253c045055a028c171802f04aa002412e8cc915864a341dc8ccf0df21bb49558b38884b00245ef8c1303b509560048c5703b61be4633402f84aa002417181db005d095605180450dfa0954b2d402f80120b8c05180450daa333c37c88850dda2144358802e84ab0024051804512de131c12a42e3808a0ab4051800905c619cc6338ad7199e246c1078425094d0b8e02280a30ce629f46678d3f15ae3f5408f8cb884ab09545d5404f809e5c6a154c4350a81097636a87d70fb22ff442e417d825a0d6c3058f488263097416940a382fa0aa41ed834b0cee002415680450dd216a4213842f026216ccb9e8399025601a447d80a305c656c40c285b92d06512c5a145b98cee00242d48427073204ac03485b90df61be466245b98cee00242d48427073204ac034973d0daa1bb444286b324fe2cec9098b3485c719dc00482e2814719dc0048fab2e7a0f6c1a586d52c0e028c37695b10d661b9405b88b11675028e5c18b890dca028a2d9c67700120aa41ed80f30df21bb4955874a82fb05f400486772e7a16a421a8b310df216ca0bec2a907b619dc00485a901e61be437686e3255605f2154c2a90b7219dc00486d52e7a0e642d4812b084e01a408a86ed0d661b9459d8b0514f6118459a42a9801219dc2d4843505523cc2017c6b30daa00bc05b84b3238648922dccbad0b6b19dc2d944c78dc214b43a784c68b67002479845a98daa2b0435886af20ed155e04c84b31fcd0e663fa86af0d7648c2128c251073115262d08ae88a3716845464151869e05421c7c08f071d134628289fc80c72414031424d8d021eb20efc1df04990cce1e8833289970ed43fb434d869a1d9a224c74d06f10ab600482ad0ac60f44abc89d107c216e4995436faa0a5d8c34882372656278c28f814285b30f34157932b2f7e25e43488b9127a10ab602282d9096a2e64156836f11d611247d58a5315d5112625e8afa86df2e6425a973d175a0dbc25e8b5e86df09740c942e3ae7a3eac5728aed0df2076a16cc045055a12d45cc82a5166e2e6416c82a50daa1bb438086b50dc61ef4a768b9685b330d43718bf6855b0eac7d8894284cb17dc08c42559546319460d4227886a499a103c37b2b45065e1e38c868327043459286ec82fb10d45ea414f844e001209fc42f1629042e28d807f021504e61d995ca80b70ed44fa4045ac4a011409c805b2e3e5be436691550f1e0ed434083e128ae58ac31e96910326081a09cc05b123a587c02d843f084e011400496f92e3e1b2c366813f0cfa1b7c9648138827f1b7c2e885a31e7a23ca050c4390882543c4e785d10b26099202dc2ad008a016c273971f076a27d433e96050c6a028488d40b38f9621e202dc67d055a0114004960b00b602cc3108197026d02ce02d8045027610e422082ad2c1616a409f811507c20adc059867d00121b7c37888750f82065c4e7814f0d9617f42c989ad050e4d94b75818507723cc4b0a88f512a1053e09d83e104aa1b442a2814f177e1c5c9f5836f06c627640be419791aa31c209fc5d12a1e04fc2c98b4904ca10e44e7405b855a0114b05800900b61bc416c867313c904e637885b313c9016e1f0867d008a1b7c2e884992b960b8c5a48765003204e40cb81c701c201f402d42e38dd20ab4022857b2c160f8415b867d035a0024b7c911b22664624029804d1fe22fcc8448f52855b0ab44518044851b134414642ad855a18e402242ad855a587a16cc875101a045436a8acb0cf64c02156c04504521b7c33e97110c920ab492e92ad2d86446a156cffd0b762752061c6e50dc62852022c00901860114171878318e219f416c873d0c4217ec15689be85b3002405980c3008a0b8c3c18c710cfa112416c80c3008a002408d89be889319f41db97b3137d0b8e0618045001200bc08f88e9137d0b661f08441087218242a2854f07c21b7c4e786d10bfa164c143815126ca2d0424c838d28b61eb45104045818624742da878300121bc443f87dd10fa20d443a87c1016619ec33980f3008a0b64224961f088210e42a2854f05c5112652089b713ba240c57188ca85c70f8436f89cf0da217f42c9828702a24d94b75818516820ee424c88f5071a23fc58642d981660024378887f0fba16d433980c3123a1e0c1f0866f02360b8c22482d90aad1126014823b148226dc4818287041e20ba16cc0c30cde0f8448e85b50f0602cc00486f110fa20d443f87dd0cf60114304870d02365bdc2658439088219cc1718b41139e200c3658549029e0b62171cad1159a2ae46238ac6829f032406e814f07c623040bd923d0e2d0b662da80c30dbe0b6412a83630e2a1c5c3e589ae85b302cc00486f110fa20d443f87dd0b6a19ec022867307c2030c48e88750cde0b6417194eb038239ac10680ff0eaa112461d48038dbe1b4440e85548c13110436f9457165e151c3044045955e011454747838dbe0d2c47483db21d21c540f285050b8a14b484682652a7e23cc2fd84410559) (q (ReplayFast.packedGroup 6 0x6f690181b3946e32fa0aac00f02ca095c2f3859f13462fb45ec81550a4e183c079400f82ca042c2f3859f0b4e268c2f6820d001e2fec54d8bed17b22f44293842d02aa561c1b48b6282ab268c5ec810b17a210b42f3859f17da149c37d85a715363edc07986730966235c44581b30ffe1362007c9a302ca095c08585e70b3e169c2f682fb001e05544938541025a10b455d415582ca095c08585e70b4e268c2f6820d037a042c0aa89e1046b17b44938233135d0556216800f82ca179c2cf85a71346003c6578acf025a0c7440a8b54801f1bec4d18fb702ca042c2f385a70bda08343418493046a249c0aa8541025a149c359867309662174442886f11ae1f5c42887fd07de0fac334800f09b115061198a01135d124e12b85a7041a0c7440a9731037b2afc63c835b0f761de40de8beb06d309a43ef8b02863b095c73d42fb91c62b6466f8cbb0a4e04b47ce41658216179c2cf85a70e1a1c244d185ed041a1a0c0b2927b11c60c7456c8bfb19be32ec293812d2ada1504ac3809510222e6c17d885705424874679431d9346179c2d3810b02ca49ec1b488e30b3e1a0c2498aff17da196418e80f2892717b44d185e70b4e042c0b2927b06d2238c2cf870d0e12083434184930cb2097c3b3449396662a0c5a2812d0a4e55b41548095171a204417d88572ec22d621b4cbd119362cac1a88abb18f219dc12f888882cb49ec4d1810b0bce167c2d387092c4a1a0c354961f0c3a109c46e93910be229cc9c38bd1157631e46468ca1025a15043398a768217179c2f68233046a1c240b285ed0bce08cc493810b0e1a1c2455989ae82cb4f649c241418032009c468896b140205040a2c12d008d042e2f3859f028a07b449385ed046a05140858e650bce169c4d192e1063649f40b284a902e25adc0e689ae82cb0aec2388503092623140708369004e39dc7f88165209642ac5018f4e82cb13148fc41458216179c2d392e1063617b425184ab0a0605c411a892724fa0da4502410b8bce1c249c240bf8a3215d408585e70b3e1c24451802f017e249cac18eaf23e658ac070800925da009c73b85750a32249c05f85e70e1247cc070802b250211c4236846f02b205c40a2905c8217228c01782570aea14642df85bb0b7a042c36f945b0cfa07740b28b5123e61a84a72807f11861c440048343004e030c52682e71cee0d1438785d725d64022085c5bd0b7616fc451802f29f60f8408f812301c21c144f2827104da014419f810a8d2f13dc34b41298d961b34094412f8cfe04ba3ecc6d70fb123ae29488ea88f32854542847d08f23b12542d0d7090a3b021fac70d07ea17aa175ca332f6e25aa0d8c1b11fa508ae175822b01c1270e1bd89c294ff09b46e98a6baf36294cbcc944116c5294e5a997991735290612b8044938b1c0498a86ec80f320343da817d22c501765e2805d188a3a5c34183d11482320464185f7163e271403c831116e2198c60549c580ba0dec62246638cea5c5202eca5318fe1b6c1a88c830cc62dc45358c6f00ba2ac44e28c7d041e19cca2749c594d631bc4e2811e94f71b8c0c04a6b94d62ac48b8929b190929ae535866316e229046408c830bee294c63f86db00b631ec29392250ce612cc8e14a6b99060d4442b867324b1295633a82a72e264bea331cc830cc6302c58f8783865628e2331cc830cea294c63f867d0dbe0d449648ab10f0631bc33188888f07294c63f89c5023e1e0a529c60500d529064e289ed00d528e612d872325ae5b6a3bfc89514a901d6087877e806f00dc03a4a1596163b2a449c89320a91126366844893fb058c25444ff8cfa27f4350959709fe5534af549fd8cfa27da149c29313fa3d041488eec93fb0a6c147915e8527465c786829322810c0e276830293ef43e4bc094a693eb03ac03d46af8cfa416425c96312815064e00484e70c0a2e640c986af0df23cc2357c0f32e7a1aba15bd60b056d2776ad693ef0d41263e4ee847509063b02427c2a70e4624a4b2e430381da0c0c427439b8736526a3f0c7590fc21574276898f077d2796b1a8248883b107439849d788fe275c75b49dda1a611f475f49db8c9629fa4ecc7cb2da10e9e1d381a5285d275606593d48f3b39d43ce847b1df126fe1a79274937342841ad496381a600ac23781cd0122299c50e89e114d625865938a6e920b1b6cb6e49038a22000a47fcabb16f60cac1b6479d8f3a42043ce8f8d200d013e3408e77009d1b1e363906c8c431a042fe82670c4103e607c87ae842f0d1c10b48fb8db620ba475c5af22dd232e33d962f085a3022458c5f712c120762fb916e8c6319f4318801122622072441c6750db60d1c15394dd2a8e199a417c5f713b503a6739962501d20164bb641cf839e47fa401c52d0dc24fdca6747f783f64ac430d47f5850e58d4bc747d98db21b6c5e947ad884e2d3a3ccc185075a53323b3c8e30886448a3b2c6d726191d563df86830e9f55149d846b395be04b465f46b1997a04b456e427f876209fa29dc6d7086214ea357c0f304c22bb2320c9d10b8a55e2305c2610c150f0e21883c28c1f5994154460b8c96183a304c97905f10f0e22a86e724be49e440885ad10920f0c38946018a4a1b9c320453b8a761adc35c939b0c2516e60848a3887871a0c1e145b3a16e03ca2d4c3db12c5131e0488798894f00c47f54457a5f6) (ReplayFast.packedGroup 6 0x52aa346c67d0dbe48ca334c00f0d41114e22985e524f5114e93d867d0bc2176c354810527ae088436f93a315320efe17393d884435a141104233876e515a110c3bf044208cc33e84530b5a16ec350865fac4a1a0c4d7804500ae29bc51982651439114e1df8229008a1c5c38993eb12ce003c00c802b011a024c2ba856b088a05021dfc221046608a42f285dd0bc6011428b87170e2622ec4c8869d049a02340e683be883f114c4fb841e842f1a0c10e871712d629bc4d089610772085a243cabf15921424243428b8516182477c46579576305c5e897b71919184e1e595ce8c234664b7c460f8bc2175c007460da346428c867917b231a1c847e9460982162cf422a8b2a8bcf0f5c9de4245848a3e3a2dbca6b1b8116ce9788c9487bb19fc0cd85a328c21b2400a84990a5627241ee871117c61a922c2c0dd019a037c06987708a83083cacd86f107721fcc43e40bd87b60d2c05e453982061aa2287d22d06d914265648455157507fe94d81fe89ab12cc8f244d3867a0ec4228932b0462087c4d7858483ff32cc37c8cb5001257fc2694159867a19fc1d883d113a255e41f0932b03fe056430444d38dda1b9465144bb949e0e34a2d4493861a16ca230cb4d18c633b45ca8c370f062fd222bc5bb2eaa234a14ccaef16b22c3c535943515fd093e414824f0532115c7ac8295226d115e14d82971dc10a668d08f170532442a1dfc00312650ef68f08ff5099247ea1cec2490c3904a60678205025200ca057c39d2de1010e02193c10fca1fa49258739015e5bd2078c89101e21eaa1ddc10f077d0db6a2d937b2df10da631280090cbd098e0da92c7282506ce6b2870e82cb1c8ca9887a2828b5cf45834025995230940128be48217042c63581b3187e07b456e816504c632f402b8ceb041e2ffc0a28799036d015e02b816484c706cc61f8165075a2ffc36d826319c21bec1b485a5072e11443378cf519e222142fa885111690da6675826319c21bec5ff86db19ea19cc259888524fe419a131c6e102ca06cc5498c3e82cb2e740f68add04c632f45ff86b106d233d433a816511110da635c86bb2a290aa62d297ae84c72d5c5ff86db173a07b456e810b18d60cac12d8263260e08341078ceb0ad6206c67086fb06d9098e5ce8bff04b6042c635832b03da2b743eb87a1162107b60f681b32c1630fa0f6cbff03da0aa467086fb0db6169c0d98c3f075e299c66985290696533487481852b3a16b42c18821104a203c445866f00161c3c65e86df19e23f641318c9e85530ee40d98c3f2baa27220f6c2a919c2169c0d98c3f075e042c635805728ae2e742728cf104c207b436d93370e0208343de8eb12bad0aa60858c6b0db61bec1548cf10cee4cdc3808869041a1ef441f80572d460d5435f861314e210bc4c98c9e8553169c0d99513187d06ce67a867303662b7415482bb17fe0d1c36d810b18d61bf4530822d14ce015c675820f22fe3ba4380928907720eec1de87bd0d621c5c2d685cf0a1a14242878c9f256a18c4aa18cf0836733d433982a9076a2ffc36d810b18d61bf41f08a13110a095c93f831d07721c5438b86910b5a18f42e181b2863b1b6c37e87010f92284c12b819127620ca4150812e85532e745ff810b18d62d5c3c18cf480af0da467a82a9075a1a0c02b83b912de56cc38b94c919c206142d682a112b90aa61b480570772299c61f88610d261a443248ce117fe33d466989cd0a521b6c2308adc80af19fc18e82a900ae1c4487444018db21832154c401197a1b6461f86fd05520ed42d387d117fe33c41148677110a1c043df87bd08ad0aa62008cbd15ba2ffc1548c3e88032ffc33f86e10b4a135461f855115ba334c200861119c110060c3852911ea1f1c412921319e9015e33f840100ae32f437085a509aa2ffc61f8add09261ecc97d812b0ad655a47338ce10a62061c0d490a689271efc47a8185030e284467040578926327c2008add06d214e45ff812d055230fc25d86df1c06355c3c8816b02de015cad68b2289770eb4096867f0d1a33842169731101656cc93f961119e9124e2498cf10dae042c635867f270a0ca400a84bb0d1a338437d8677245112ee53384d28927299c5e6833f167e0da2200c3b50b4e515c4518c9f0aa21b8470f84430b6e385a1b4c67f063b1a8c533831d0c920e3218ec5bd0e250bee0ce80e1034a0abc78e42a9825a38046694235949e050a0f6c6f919e906f64098ab4828b19cc67a410b828a30fc5ff86db037a2e7433d86fd248a06f45ce8145187e2ffc1a3810a837b299c32b41b399c241e4669416584b62d5a0accf8907c209444e8957911e209d41bc8209048a4cac4bc8562828b0dec103948d29d6100401c83c706ee2d5c0ae81592221042ea768b56814b2ec462181451551011e29e9300801f179c2cf84bb0bda268c2f385a7001e00bc05281b302ca042c20580471cee249c01389ae821706cc0b285ed0bce169c007802f014a042c2cf89a30f1607b40009049098a411a0d9c5ed0bce042c2d3800f005e1f7c4d181b300b22c0a0d9c10b0bda179c2d3800f005e1f7c23f41658216179c2d389a3046a24f44e0812d1165003e93d800e82ab2c5c23f400f82aa268c085800f0c0a238c7db816504ae179c2cf85a7037a06cc31386b2836719dc6578725036506f633b946d037a0aa435e91570c25))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4413540a58bf217f433e8a890162062405286cd009e5bac10190e9034d0626058816f02ae1b7c2fc832c814b02c42b5867d017e015c88d82570dbe1b349f885fd0bf6105c2bb804b03a202943f68032814b17e40fd81990d9a07340c480c30de221d43da9009039a0244052886d06b6494c80e88ac831302344f0809b11a1029604688d50c52155a02bc0a500ae19f431180550032014402787170096013c0e8867d03120fc41fa83f302f2147c9bc86a2831319f405881990dbe3bbc16f83f713f502960e8804b016215dc36685fd0036015c33e862304d201542fc8a890032014402c81891f1e095c05f81fb033215ac02786df031604541db8eef05be0ca41ff853d014a1c5c1dc88990cad062e02781d124b61c342f585170a3e179a0c4d043035205e41d383932dd10166027893880af00640278939016215dc2fc8059008a015c02985fb017e15acba581fb033217f402581d10cfa06240bc904315120a2c0c5418980b2011402985fb017e02c42b5974b003617e433e84170aee012c02781d10dbe058c0c485eb0d521d3402b81fb033211240c5828b04065eb20c5ca8315be2b3c55d85090ca613520c4c0b10aee17e402c804500ae014c2fd80bf0ad65d2c00d804b009e074433e86df0bbe1c3c0cc867d082e062413e83930e2d062628380450bf207ec2fe867d15120a2c5418abb0ca6121a058c0b1009e02fc00f81d10bd21694025818b2c3e5d2c0c4418b8162013c0e8804b00aa06260bd818306ca1c5a0a3d6fd0c3902c605f867d009e07442f485a50b4e012c36f80b10c3611143c5817b03060d8420c40b183a202fc025804f0bd2169c2d2867d223617ec2fe927b0bf2277430b8eb700ba17b44fb8a890162015c5958c8d194212cc83d869d1e8d02c600487b70161012e05f804f03a219f436f804b0c3a587c366804d0e5a4fc2025c0bf0cfa4dec02586a90a3e02020a0d0a30362433a05fc04f03a24a02058c0f318ee319455c40778696051a027c077009e19f42df85bd071a1a8c35480978a3e26ba03bd685017e02c402783310b5a074433e86df117216fc02b814103b61a4c4d7897301c601dc5a28b8f17da338c3c1825b065630bcb888acf16221e8c938835b025a5b5c65740779172015c13285292a6619f436f881d01e629b45348b59173e096c195828928a6160c25784b105d61ee43d28b11059e0b5456f84c50992025cb8880770312062c15142eb81e6096c0e8867d0dbe0d6cb6d8c412e225b5c359428984b619f436f8821104649c43d296db16223104b888ade84cb54cc8b08cc7167a2f9466a8b87103a17dc36086652b1a53b20edc0b11172015c02783310b5a076c6638cd5103a047c9c341db8b5a0cc405880bf1172015c0a081db0bee04645a28b8f17da1e0cb4f8c2e83b722e422993b7066202c402b8ca116b2115432991f6828331b4630826518b502c602280b10ba6175438680090cfa091427786a90a0a02fc9ec810111725324236811502aa14f40ed805c817f013c05f40b1809e02c405fc67d0b7e0ff4354851f017d02c633e8045048a013c0e886df117216fc38782eb07c21a842f794d70e224abc8cc80b1277a5bac1db86cf139e13ac51740bf935e3a5a027c04f1d2e013c22983bf1172006401480bf2e0609ac14440bf877e013c33e86a308a622e42d681d1017e0eb42f140bf8dbe19f420f404f819e0efc01488b9018a009c00c83312c7a16b40e8867d0dbe197c388825704d64cac793855107f6176c34e82e7072e013c8048141017e299c5198a1d14de268445888d0828302340158019088a05042b985688bb7074479381cd0122023c5e695390bba15cc2b496cb126915ce06181cd214115a61aa92f70d7e25c44be860713290fee06783bf03a200a400c85ad018a197c13587111e4e1b7c12b80d111720a1c0e6867d0ba61c3c1738bcd0bba1bc443a96eb0f6a207c1a283550bc10efe06780c5003219f436f927b0dea174c3b085690ae61c3c9eb86a922360fec1df43318d060cc49eb85d924f50cc62ed88e90bb60cc434186611d2e5c0a330c5db066222e434184530b5a074433e86df083e178e17380450bb91786079894920f225322eec02b01a6493c046808f14ce28cc50e89e112d611ac4d0852908aa41f43c6428981a200a4143802b01a6493c0628019010201145338a1d12120a244f045db85d61a0c9eb44538cfa465220fc4ef0e1d102e8cd86a087fb16f42df891286631a0c75240779882309403b8c2e85d716fc1f089728443305c6508b7b17a22cac10bc5f70cc507b6372886c83a3088433e86df03a217942f086a923e607b493e82e70e1d07b633e81d10bca1aa42f085db0dbe2a620e8c2210cfa1b7c0e885dd0bae0cc435486a107fa5004173970283a3114c1108257041a19f436f86690a32145c2f189f7083e1a3438b83b91d3a102c341840f064e07340e89711076a235445c81ed04ba1b8c10b9303136d09764af8a131329085e0e686e30bee4c0c488896d126e0d1c48041ed83da29bc2fb821683a31b7c33e8e9d077208840e8845304ae083412e946111721984358846b05d62682358c1cd01864c0a330c96d115e269cbdb893684bb073446a85570cc209741f54661a1d219822abc1cd1266234453785571465102e33e86690bc61b7c34687171d3a088420586a305ce) (ReplayFast.packedGroup 6 0x3a9c3e287c70ffa1de413b88cf28d606ec04e89ff025601a418886e10b4249444984311884e022c1b8427792d204844cf8ea70f8a215c13b828194ae292c536427787661b7c246412187560f342718a1b04ee233c0cd889d02420e9438a8879065a0a0213bc969010e021404e97b313fe04b4849946a8047020c011831104ee242a188c6dd0ada04e445386f701164a9c2bc89471282232c49d4023804612441c08087010a4a9c188848b1d4e0d1c3e187c724e21de4a3594ed11d9122e9538087010a25d4096946b2506122a1c0c4af11560c461c08310895f3a9c1a387c324e253b445044918dba0ecc246c09d2b95008e04e86dd010604e42468023114912369538087010a12440dd848d0ee91246041812d122e008e1c083b100451236407927101060d5c360853f04ee245a245c381062225d4a43897a890f168ca224463acee002433c8c3884572afc3c28bd8831f0014115404f831e013c55d8ad30a1a46e217ed31d05f9115e58d8a83041e2d32229c1b50e290fc61f881da846716ac1194451850e535c39e4449a5e21182110c221021510f6004810b0cae245431d44338bf2118a12ed217039a011412b86ed0dc6097210dc8e9039a26544d08a7b1335001610d800488134c4420441bd886206f2215c9851095107e025826c883353ec08f44018cee246a059c3ad299a0f6ca6490e9040a02cc38a43fd96322a041078b4a87f710d430043f78cfe0fd619b86930d450fc697b8052877f10bc5a743a7a88a43a42d1963c873719e430543978ba20eda0dec12d01eb097c1ad80f5037a1eea1c9c6db0322284c380832904ae1f24b8282f480db537c33e804b00d90e3e130867914250e164358a888363263c0d8437d825a29e421695f086e319ec8ce436b8dc226a208ec11d1ced0d7e101839a86930e14416403b80761daa198c6df11e50cb611784d08657002455242eb876a18f216fc6732c9d08460968527030e1e3451e8210858f0b1416394ac85ab4a6c57a82df04ae2ca43398b2b00120d4416a42df9656011403542d58daa2712167c04b00d5067634084510d860be200dc01b09f20cf41d8932b033a2484503406daec6050c27c92ef00da0742151c2572f6d0a7e2fb859684ff152c221427786fa09fa0edc95303b609dc22c8bf084ef09dc151829f17e90a8e13b8af7252e194c5e4429f8ca22bda13bd29b04ed0a761f0878f02a212ea13bcbf50daa1b8c13b86ea851719cca8b42898df242e213bc49110e9076e0ed929b17e909960f285c483b72d7433d81db17e21b8ca1480f283b700240ed8bef16ba2bdc49584b525562ee41ed832b00a60d7c07941db92a627b20dac3db06965624a0794cc80c309842fa8675068e0a9c97b95dd0f721e9442b8060828b0a9c096974d14aa1d543d94133ab2241e208bd04d233e45ac7a98ff1239e43840da8e7e80a7014c08b9297186d045e5d489890012045c0998c311f5611645b341338516045e0048c330dc61bac43a883d022e07fc0a28257008a04ca0a2c0090dd621d43da8ba906aa1aec21e86ec822f2ea402986f3186e045c0a28c3103b62ea40048fab16ce26248b384591865051602986f3186e00245d4975f123a30cc12b86e31371045e0298989022e18c4618411780a61bcc61b8009025615bc52e8c270cee1bec798407184ae00ba029d29b186e01c460782a31866193c37186eb10e6205c43a880d00a607fc610948708aa57a492f8e6d085610cc0878983130e01d43ad871f17520d2481f40539752045c12b8277028a19f403883b52e3e188c88d80530c69045e5d4828904ae099408b42898cfa0512132c145181e58646198653160d045e5508257022e30dc0a282892c320992144c1450d0209deb838b6684cb01c40ff8c0f085a0dfc132411780e207fc0048c65175101c60a29651186e29046078b072ca230dc32d82a318661b8c375887b0f2a0a2414f8071053a09dc5d48873102e21d43da835506b61afc36086e3130e308422a928f022e181a144cba92ca230dc6078b070cb60a8c61986e30dd621ec42488750f6a0d5435f86bb0512594461b8c0f160e196c1518c330dc61bac43d87ef18423cc422a848d099a122a144c28f051218ca08bc56509e207d408b42a3828a0a2e4c489ec83b721d40ed9608851311546104145828a30dc6078c31085e19dc5d48b070cb2097c30a884310265944610925f03fd05165d48c310cee0512132cc33181e46bc61092b1123d076e12f8b0683a30ec419e84bf028504ce0998c30812f025c0e8973904ca25640cf81da812f234c0e897391ffa025a135cb791591099627c88d283b707442dd871708ae076a131ce3503f711dc71541db84060e3a0e8c8d310c23ff434889668363436c86a84771d9506a652786a6817f2fb405f8be4834f337c0ccc25f1689062e067864083131a444d785c313e102fe83c80f2814b051c1b8404b83a2012c2cf969d014a012c2cf867d016216ec2ca40a58cfa416405240b18a5a105a052c04b0b3e0744b1890f90bd50166096840080af1574131404f95be12cc567404b816202fc33e80570096013c2b584170dbe0d74368404f809e1c5a025c04f0e2e19f402b861b016215ac05f8147088a187420b80bf24ba012c0e886df00b239dc1b5817880b300ac02c4057816215ac05f867d0bfa015c88d80a50b4e)) (q (ReplayFast.packedGroup 6 0x992087c00907b64aac5cc810f2cb612f466d410f821e118c5ad410f80120952071c0e301660eb41ed94c911d21164a7588a300ed038e035804b016502e6a758076816b002437588750f6a4bdc03ec3d918590196aac827b0582440202bc2492c8d012602480570206113c92196b680af46dc8e28013009201f408191c109c2019407f90cf02024634071844f1fa605840b6905d2062079c02b91c7017202d474d83e70e76468c41b8711060e472205cd18d1fa60aec162955d262e445202bc1e70b92015a024c013089e3f4c04093610092445481880b9238e06548db84ed02421cfc3c091c502c205cc82e885f219e18dc087855d01ce113474d82130292463415d83e505fe0d0a0cac081003e065492740b98172470474191c4832b23048d7844f1fa602e48e084f3099246f2090c75d238a05841dd905c817323048d7844f0e5102d6227816d1fa652f434f9030815703cc12f8cf2813b17044cb408baa360d6a044caf30169021e27b8c00810b012c5bf4083ab520bea033c64d223100e66468ca111d63252009c067010606e443a87f90026066c4fc401380ce19dc04580850ff251ec40f80391366004a01cc083010e022c291852d0b0e28aa009c083002600e40048a3f0de221d43b987c1103e513450b88c92cda06ea041c06700260024525885510ee1bc2033c08b011206e443a87c110a6020c116806707b606ec2fb86730cd5019e041822d037221d442987c100ce06ec05580b880cf0274041822d037221d442980130072002402587170e2a07943418067017223242a08a3e8173022c04481c6813b020c11681b910ea214c3e0808b011229440e485f707b602ac3364083837221d43e0808325560f6c4f681c88073004c0048039032a12d4ac0822c8073065443a8039040a1e840428089013a003405c8957124a2e6409082d28173214c3d080850112292c49685b10cf2236c169409d8f821dcc05c809c8337022c51340b986de004a04ec083010e022c042808912ae07244f7946b117e168c0cd809d2b0a34a429586c91b32363c27e89c901720f5c1708590840b21d440f885300260dbc04380891446294490986bd051507264ab8ea7131900e601c81c88403012c2d54039802601141e3948d075600e488141c990ea1f04429808b01123a5c25a8683037608b40e3c5f70cd906ee0798ea7133106560ca8875037304c4009419580261b5485f89b482630024378412184b623e205ac5af241214a437384550ac102b61f583b9015902bea66858d21d1004e94d8012815b1f9c38b40238dae1d42009c023119e004c4dd80af148a51343bb88570ef6022c0448a6d0df219cc05640af815e025c51840af8046233c04380850afa0484413877b037606e4095820d015e09dc4ff40af8b4a5b5c2b582a91cce1a1c25b85e901ee243a011c023016a02bc3cf885100960a02057c023015e24c405a8013137602140258a572ad6241a090c0870116286c2948586816b008c536802312d2291405a8a310df61b6c09088250ce6222a090c0872616286a05ac023016a59b44cf40b5804625a4043808902423d12057c023035a11ac043808b011229b479a8a570ce61ab451885a328ad008eb42960b004502b633586ab0e01008e0568023010e022413a837f211d02b60118275016a1b740e381c9013a1c3a011c08b010a02240118487015e02b40988fbb121e1c5cbab96fb005a0ae2098d28b015a121c01186dd0262080438b835f084104c605680af090e200438940ad815e121c0118087010a022405682050416243c7c188010e2902b624380af0046595c36e890f255a526c3a0802d0da21714042808b01123eec06f85050a020d64056822c815f008c042808b074e02247dd82b1121e02bc0ca84872cc102d6042808906fe3ee2056cfdd050e3ed2011c487015a008c043808b011202d409897b905ca571484a4131810e022409882cd12fe1a244a542cd810e022c9ba4131810e02244ba8689128102d60568087011602d44c68a2312ae3a9c04e87c72f722094a1f89ee816b02b401194df010e022c04495c511e24252056c0230706027c1da82bb0dba02b405a8083010e022c04483dd0cfe0fdcae29333212a41fc16d909903820f7c1e090a480470724a2240138046004c2bb86f68027008c166809d14da008c5258859026224c4009836b13fd04c6525885b0f5219c44838085011204c2009c013119e021c042877904ef51ac4b4401394da25a413b80130046169c11783b30622295c525885b0f923a9c4cf83cb0792290c33f833d0d92274cabd87110d490c46025802284ef24c45368969004609dc166c04b14ad09de0428089149624a42d8401392d2008c117932b04ee267c0118405065208bc1d98083010e022c04280891262241c12d82cd00261e7c360834524fe0e8c43389c9032a0c5451885b92b32162213bcea70f8649c413b89312db6241a13bc023045e4caa011c0832552008c4cf82078756250a011c08b010e008c9548a31040e27fca1f88270f923a9c4b4420780464aa451880870116021404e83c5119e081c20385291435081e13b8023255228c4045820d040e482450d4207a55225a441387c91d4e081c4cf42778046291450f8a090a52020c043808b0b0e076c41387c91d4e1c6c02941218ce629b2011c087010a008c4b48121133e) (q (ReplayFast.packedGroup 6 0x1712005c00b009e19f40589703002f44c409e85fd002d022602e83510a7a5a0c02bc18b0215002e09d800a802f5be400b861a8017015c33e80390016075a01cd3c501f6500c311400b8cfa04d489884b900ae00e40278089001606ac0d1817911ba3b0a044c0a100d1013e05896510cfa44c409a84b900ae022402785a10a5a5ecc2cd806902520edc1ca84412a7e0cc2027c67d009604d45ba86a10d16594489884b9249e015c01c80a9033e042c0448683031619f489881350972012c5ba80a9033e1a848f9804f06722d049bd836d1186188c2fe926d06a615620cfc0092d6d0226047808d2a1e235404481d7008a104c80440578cfa012c09a8b750d421a2cb2880b10856543c46a823b001609744b140398cfa012c09a8b7523e602c402b927d0071015e9bd88dd0c4500e633e91312ca207744ee804b026a2dd4350868300ae0ffc30d806900ba0d4429e85f12d0600e202bc057033d04d634881348113023c0eb855680af0774b288057008a042cb7c86cd0a96515c36f85450e9a1104058867d0096044cb2492c507c25bac2c98b7501c20f6c09486a10f961184341816904422cf40448b4480af151402b419f8162012c52e817b2c924b141b295cc80af1b7c02b418b80ba32842fb8038825306841cb40b1850202c433e83c50872012c36f818b13da04a42d097b30a361264ac28283282209f40cf891305a2049435186930e220d9a094c3d1025104d649186a082530a04025818b016210e422086df0e2a1c5c34885c50412533cb7c85fd0b2604d4094418baa1e062a142c3f90d461aa43498870816310ec33e804b0dbe1b2c36780b10a6218740c5803506650a0e33e8fe907e61aba140c67d078a1b7c14085a10a5a01a4ac28283112a1a5202ac055299d0a061e8804b01b639cc228867d0e2e3a5c34885c50412587c486837884f72d145ac8b3d0c121d0c5a64277881a21b44a88f3084cb011412b810f12a1036e06d80df07a61a4caa5425584da00ba116c14313be5d8a113cb0f1612118c57040f18ede5aaa009c01301e100ee009803a842f004c99e4213802620da0f3c70b0c3a58942fe8a88835f3f5c1434113ae06236206cc1af0225009602583ad004a515a008cb870dbe012c0088c2524765184012c0af016500460258ccb170e2f940128cc708ba004440c8c5a804b2f941a38cd5004a316c006801b1952036402e402597ca1bf40258ccb0db6460c1dc8a1d13da0094085401197ca04b4654812b042e2e1c50e821319a227b4008810b00ba11740f38c5a8427084c5f24217943a047c04b8cc7009633445c38be5035a32a409684350fa6309491d83db299201dc95594ea8427084c12f8b3c84272f94509867119a900965f28b3d0e2a1c5c3418cd5004a334412f864d0ce218b441d84db068a0a844708c24804b1a4459e8a1d0096084c2e189af071a137402e86530049084e025862517ca287466380b3184a0524108805d03ce32a2102c25b2869079e5f2867f2f722b2466586db0a1a335410786fb0ce645fc43785cf0772215c2d6954f053d0096665805d0a1a335433986f90cfe2f9436d80252f7200345648f2918b50096665805d0a1a2cf433f8be5195215ec21681e718b608145648fa5004a095c16c42059c9e04e20f3c6db1e521e4c564805b19a1078e31096f083970a140344181a5561bd41b1818083931b9c1cd41b9a25644bc0bb847b1dbd0606ac1868b0c890366216879a80db0364036806b01324a5c33f8a3317da338c66f8b8f04c206040dc8519039215bc4c98eaf0b7a10ac353868b135e03fc23641c9995e089c4518ace83732fb433f8b8f04c2338c0dc8ce30cfe2e3c337856f17da09842fa959f03921a4428a87130a021eb425141c98ade33640c085c50e26560c0858a330d3226bc23680ff168a1934af041818302071e0f195828377599486841b98c4e32ba04cc0d900da01ac94b809919bd066ebdf95d0832b33643e68c608303042c671867117da2d1412f8067108a1ef497b8c2f02e707948744099946607bc0858ce30ce2567c5f684fb10de21040338b4480db01b404c929b19190266025818102e610cc94b84fb17da33640858b8f19c631842fb8631195e4c7c3bc8195185e582c04c8ace832b19d41a38b688133026481d4181a52e28ca0b9c04b086605220b6d4df0cfa094cbcf83370d450526a6f867d2c560296544829c80db01b400d804b0316052433e962b09be0f4405297f316de0014194963917da2e3c6718c2f14722d12052c6310096052421980a50be24a5c0b0cbed02162b3c6638c2f195e4e1c373812d01ae202c5b040a58cfa1b7c05296f8829319f4b15804b073d01b602586df138e2f1c4f689e919120b54341806d19162dcc10b8c0d079a0eacb05855f069243f200dc67d2c56137c60895052ec6050ca6f89e300361e3a071c15904d9036607180b7816e2f1c0358c0d008a095c5098673191502de06c80b7129a2f9c42389ed17d21b8c00481ca816f036405b8c29009610cc61586e3001204540c08c2c816f036437e80b704ae011400489b119b902de97b87bd10fe02dc377410f868e002481f40d98012043c5d389811f565f945b2825708b200bc61584e701b210d460c410f80121bf433b80b70dd9038e071810f06a22dcc33d968300b9043e087812187b619f402587172c56) (ReplayFast.packedGroup 6 0x940b6870d00ae537c0478027019e03440e685c50d16543c79e82870c1a39dc3659777245a07341bc8163022d015e02586810d9e1b3430e80570e1a0b9c9d084f7023a033c5ee411d80ae1a04366861d05ce4e8427b804b0e1a5ddcbc086a30e224aac1da8025014a1b3c1a7874513b10296a6f86810149015e094811d004a094409480570d0204d410482ab071a0674a2d411da9be1b3434083f513da0a1c09a9777053a143a02bc6cd2eee04a44f68681026a4e741fa830106e61a0ca2b861d00960aec09e8145002e04740ea81ad00b6276494d857b14e65ad40048056828b1b34bbb9457009605e40bd854b06fe15ea09ed4df0d020fd44f68287026a0a72094c6cd0d0204d40129777084e187412b8147009600ac06785c52a1e016c22287a7039a077494b821b0252030c09bc86d136203ca094c96b14023e9446841278ce618a2090cba115e22a445718ba28227170c38b40f1811a08ec77c40e9968e31345e88ca1182e19cc1c940db8f5e5e7c00e92d305f9006ea8281432c8608b2006d50500961a04006932b00360a12006c0db079a003206dd50509a60f340a1950501d2012c36f8a430d020f1426980db01e24b342b1868703c503a608981430096036c19e950501d22e440c740e9aa0a012c06d83d5046a582c074804b0d020742089c6df0402290a006d50507a60f5411a86df1486003402d814301d203c619e8bc303b103a6b7892cd18e5032e00485408163139c00540a988ba00d2028cb1300a2313c01a929b18aa2c4c0288c4f026221d43da8bb3004a300c050ca4125ed0146050805118a202a43268b12815342dc62940a184be2eca044c875026101465d992ab07b6300c4d289ed189e07bc629867f00c22db201cc13501c226bc35183190e2900d694d80350cfa00e4473805100ab0f8c5234051811202c433e813507c2038402888c30a71014633e80890226002c02892af14c60224054811300a2095c33e83e10196239c0748af90dbe185c4eb80a100ba0024372805480a319f41f080cb011202c409a80a901d2002c31196f9008a109cacb8b472a6601449c391ef01e1044e058804b01d2002c36f8136816300e400c80c52a1a020408996f88153012c04486df2c1608543bf88e921d20f6c0f28715135e1a4402887ca81130f8433e962b00720224474812121d20f6c1a585a913da170c1bc8a4f02be11b2044c03904ea02a404480b10cfa0d34b15861e81630f8433e80b10197102c35140b18152012c2309533001609d404489ed168e19f4b158fb707c2032c3f893d88153002409881dd10ea1ed4022825700660152044c1cd12c2462201cc67d10d602c45444035816219f41c286df0096002c058857b025204dc33e834d083a58acb7f83e114925bac13c83db07c6516c35088c30e22129421f8039011200d423086d1299e5acc0b485f116662d645778aff161e051454140398162002c025857b0cfa04a41a696eb04f21a84388868307c60f84b15945b118600e41ed8a490dbe04dc2388233013204f40b781d70a1606143088127233217c4054938708c205a41898b58827b29241ba895b02ae142a09bc3e1079e55e474b837b0fea5ac43204129816219f4014950d1512188cb7c849f02271b34199811281e33edc437885d10ae21d40988b81021632fc5ec8c1f0bee220a065c67d0d52141c13c962725e100d60449533006902c646389ec806b1b7c367867d0d961874a8689ed083a14d4af58035084e148c00580b1077209e41ed945b06522d1c7db922923de3152058c3e10e2e3a44b5c85c302be058c52784a8811319f402280090262077412b824510ea1ed40198055015243a41ed80888153011436f824903ba095c09888750f6a00cc1f080090cfa54348cc92af121a535c02a9797086e0f6c5534051801619f402586df082e15ec0548045001246644868249299e47e43c4805123ba13247f840a9809619f4054800b0af6105c4f68af91f6e1b7ca99810b01621c5438b8693135e16b4bc780cb28b600e44618c0714e631e402e8c950a4a4bc426091ee81971c5c2d695331f6e141c5ba92ef01fa040c06583510b65032e38b85ad2a6615ec7db8eb72c1e0ad406588df168e1122065d60f24ba15ec3c580f10306045c1b086530f122c02058d533015215ec1dc80b1019604a435186a90e22141c97781032d6604dc75b878b08c904de63c805d189a2f4464a8753157504a6194919b1186301c5398c4d03222f42058d4ab2d9902a606492c52d9902863418eb7044102262c793bc80ab09dc37f804f8c522eb2019c6b506aa1d2a005c00b123a5434318800b801602c433e804b0dbe44c4b6680c5009e14b4bd9801700d211040948593073a00ca027c00b0cfa1aa402596cd02061a8c34586832ca21b7c02796f9008a1b2c085824f04f61b9c59e404f8cfa091400586a900965b3407e80c9026a4bbc05886df2332243402784410c2e262ca6782f70a8e515c05e83b6809f19f400586a30d161a4ca6b890d23325944058825700961aa44ec871707725b3408180fd01920314341813525de44c492786df0c361b2c2fe81370b2601549f981a50e1a0224a17809b087a013c4f98461159216bc567404f822a3cc41329614801719f40259131026a002cab8843b0e62013c2b784a2809f1a7408487150e26082c18c86972a1e)))) (q (q (ReplayFast.packedGroup 6 0x1dc0798605252e01ac32c80b480ef49ec302857900d61964540404180ee1bfc0798037008233b46368adf041e01e43eb88310159010603b866f01e6181405b812d008207bc94b8adb158e0f0c03540b781e6181494b806b086203d454080b596960df458c409f886a016203bc0f3013e01dc12f95fb061d01de079807715020ff435d83470a8606dc586879915d9027e3dc9271108210d410c407785c60d5a01bc009026221d43da880d006e027c03b80b501e604b40be8398816b00dc53a813080ef011401b80b50df201dc16e80f2816b16d401b409f806e04c443a80450daa02dc1448abc806f011401b8001800200d201bc13110ea011436a80b5008a00dc04f9171016f005c004803703fe150402840b5a17e2b5a04fc0170012076c54b85411775020e551807125ed01de37f86f90c5203ca022c09f00ee01141338257076a04c443a88530f6a002401b80170dd20f84041802103ba016c47881150e2e4fac38983b907c61a0c05b953904360ca497b82f1016a2ef205bc38d013102d6079829f0bee02dc3038bda814b0a9442e409f80ee04c443e883510ea207c01b86d50106027c1f187170b5a170c08a80b50b9616d442e84c30ce632e49f38cdc813f01dc1da8aab002e00dc041867f07c2027c17580cd093259640e083b90652029205ac05303b6100452d40a58daa04c443a887f0fba0454052800905e2031c02840a590ba0fa43398c66813f01dc1da8aab006e020c33f83e1026221f441a88750f6a095c96683f1013200541c68e8f094e572c4f2965927d614dc13884eb0b5a522c26540998cfe0ed4b5681c081070ed41ee80b280ef1b5401b813110ea582c01a8a1900cb227c23182a4806f00dc098887500ca01d61f086492e82012c2d383b505d615445558015043a0384197809f0585019603280090096025c5cc86d510ba091c21a965a80cb002402580970daa20f4466885d0df61adc65591e700d900de0178037083d01260bb8048806f04c443a86d500ca23a43d3803680cb19fc1f09741026221d432480970daa0e34070888d0d1600bca6b807500ee019203ac13110ea025c36a83db00cb045401bc85d14fa00bc12b813110ea1ed401b405d8be617dc6794057a44a33ca027c3cd2f7e3ce41188954804f556403282bd1f81005e00b800d004d005e0a78016807f498c378401b92560fc200bc01701c600ba00bc4250036005c01f83cd1e720cf49e8932b033608dc3f1403f879a0eac5c8833d0a3a066c041401b884a0ec433f814315560cf4bb183f509f200cc00d932b13c6147c017865d22b5006e21297630cfe0fd41d88aab046e006a019c3cd0ebe57440cd89e6802f005c0ac80278152109200bc0a9084a0f34a8490fd0b86170438a83352b9e08c40c44001804a1b54098804510ee095c000804f10d10006025800d004a011412b813110ea1ed41f880090dd20084a6f86810dfe0fd4ac1871727d623c4000803307c65f0425d8039071a009c07e85072f4a587447e8137026221d43da8033024202d409385af1845004602580250042537c00686810576560c38b871327d623c4544810b00020ee41f197c1053a00e41c687f7004e040c07e8107049a0be4bd2825708d623f4a028657002211541498ef920fa2c3c5a68aff1636115c1be8017045500de97b8a9f06b5009e19f945a8003015c0108025001a012c15d80190056031406981cd047611bc0138081006e00042908a732bc2272a000c1cd01a60314049808d011e15ec2a785212d6e00040b1879d039e11e436385c9117900de01580d308de0314025961f04ae00dc29083fe806f07344b8805d13c207b449e402780ae00ac069846f29be009c00c81af0096003411d81cd01260234048808f0042009434082bb006e587cbbb86cb0d9a167403a84a30e261a74bd285531cee00fa03ac4710ade095c11d87a7039a009c73b90092dd60ee410d8099068e219481f909c806f11c40e68093011a009c048808f08761dbc01f849b2d6e00060bb81630002186436382b301de00dc39787390eb2202403a8892807f45ac8f88ff1231242b490090e123f24134073803f061209040f881110479015eac1802183ba00940b680210d02029402b8ab305ea04d41c64057814a0084a2b868107ea015c04682e90d52293c3614057814a00940b68021001a012c34082f90186015c2e284f70b09015e010945700ae1b7c2c586d081871a04012816d00420be419f8257014a537c5448057001a012c30b8135007217141d4808f004e1e9ca87805b1cee08e4067929b0436034446888a9018621b2068c14102c639aa067c04b0472009c73b8093011e1b7c20e85ad019e141c34e96d108e20ef494b80d11f2e3e7c47b80f10822375a068c8d10186587445e400180023a1c8058887203d033e730871106f10296a6f86811512015c02a4021804a012c340870d076a05b401091470c461b2c068868705e60cfc34e80a5019e0dca068c6810042451c025870d0d96079c02b93a1067e0154052c13517ba00e2010c4ff0d020b9c35484f7004217e406880a529be2a2402b86cb00961a8c38883b50e1a00944ec859b28220de2010c0570dbe5ddc368868105ce1aa406884f70d4609a402b94df00961b7c477878900421714345828702a10346025868105ce1a8c388800d076a1aa449784f705de) (q (ReplayFast.packedGroup 6 0x54381801f0d4638d412c828f052a378cbf58dd2803f00546ff40138dba1b842bd8043002613a48638e22802705d46d680430a2e147c00a8df700be007c7168e2b039a0a6c0098e17064e03841018d951516388c2bf807302de356200fc1eb002a37dc07686df060e00ec00f8dc48087039c023403d800e027c72a80470dbe1b8424180e2800f030c04f8081002a11c4003849b007a37f47148e5528360a6c39b87b10086360c0b781751ac628d46db4043802a37f41b28e1d112205746db403d802a1c0c351849b092a11c40b1816f02ea010c076803d0da6073414d87350e6e1ec403d8d7b1ab636bc4488e19064e293c10180d91b2d01ee36987370f621cbc14d83030fc235bc6b5889106c635da01ec7050e0e1c0c71a8e2b1b0a00f40d94043802a37dc6fc8d731aa600f6276855d0085001e003803d08e2027c02f80151c9a37ec70d8e3101da0c140fb84ed04261cbc3698e4e800f393c01e80810a2a1474238809f002a1c0c0e686a326f2001c6c08e4d1bf636d4718829b13ea1f84397403d813e0204247803d0e2e389c72780150e061a8c19381cd149e080c6fd941b0e5e1d646c092d11b3900f600a8081091e030c04f8365007a37f47148e551c3a0a6ca0d87370f6222440ad8db6807b020404f80c30a3a005438186a300f600f40ad8daa807b020404f80c30a3a005438186a300f6033c061803d02b636e201ec09f002a11c4061803d02b6369a01ec03d03ee03b414d83052836085c39b84e9109a0da40ad97751b61033e247815b1b5901ee2478471002a03ac06797dd1bee073414d937900f6385cbbf8736819f00546fd8e4f05360734a0d93790e6e5dfc70d40c3813e02040618e0f01ca36a40678e0d0a3a00546fa805f0e0612543518e111c0e073414d84ed26f2004c70140cf813e1b7c37080ce81cb0634061c0c31c1d038e2218e28818735d404f808101c615747068e07092a5e1406140e38102027c07180150dba1b847068df50af6125424d8e111c0e381414d87ea81c71b7c3708519019f110c061c04714ca381204fcd171a36027c67f81f501020284238849509363444687855d09da4f043f2924b2dea201c67e40a18dc21b7436f844301ba343a04fcd0b02c6345a04ace211c4a11ec6874081802a1e5a035c0150dbe1c1c381824300d501de083899c80df18ac085406b911e09b200fc4a7249d005600f80a100d6011c36f86dd002a002457e401f80d601dc00f82d70101007e037806b0d8a0254a6a8d1d003e48d204ac07700d6530c040ce350d3a038a03bc06f00d61b7c36e80770a22282a03bc06f00d61b7c36286dd0c7e4b2c03b8d1d001200541368a6b1a0901de0808081003e0392037c0e9013e01ac36f86c500de5e7427a80150d3a18fc18b919b084a033a037c0150dc201ac36e804700de1b7c221847f0af609b403b809502fe29ac01780c30e0a1c1c1149695282d03a603580470dbe1b8422180e780de031c13140a18dbe0aec13680a0819b389c2418e4e818f031c1768d10818f11d423e8d0e8143028415d80c700ef01ac02380cd1c96350c22797ed1a3a27ac03b40cd80d6011c36f86dd001229ac6968dcb089e5a62063c0a1057601ac02386df0dba0334073869d00124b2c535978502ce031a073c2bb00d602840238d43089e5b5468e8e2b08ee38d49d7801f2685033603580470dbe1b74bce85111c6a350c22796d503f63472050c0cd0576028407386df0dba33e46e682cb1e6229aa066c2bb0142025437080e9006e0332074c06b0dba1b8418a87050dbe1c1ca69816f03c2110c0178a6b11c63712073c06b0dbe1b1436e85112982225c15f40e3808e1b7c3708e4b08e6297a050c06b0dbe1b8422180a100d6037e36f86dd0dc2037601b88e2814337141608de880d701ac04fc08d003202440148f132e060dec00c80910052023478997030dbe53ec15680cc80d711c404f80d10142040408281090952005436f86dd04da29ac0668d051b4205bc0b1806a8143028406880df01ba033a06fc70300710286068809f0dba289405080152c924f649a592cb100a042a050c015014103463708036819f1c1c1bd80cd06760cd44f1821f0805027e37080370e0e250c04f810901f6431c36f86dd002a09b45358dcb1b921314696409f813e2894070831906361c5204fca2501be027a066c6df0dba09b42db40c79a0a120c6e240c39c22382c2428d0a816f00dc53540b5820a08e2050c6df0dba29fa04fc8810a06239203bc4811c5501ae6b68a351a99011e94d807700d61b541a88047026101ae03b806b0daa0d4409888750f6a2174339802501e6028460a408b8276077a03cc3db21d219242294077811601dc1e3823f011601dc03c89c280ef0b3c03b8b7b189a027c5e886db06a20b5412d88fe813f582c045407780ee022e0458b7b182e01e46468bd10ab6012c0068c95189a027c55d8187041e1f3c1dc80ad80421c5a04fc55b01162dec006867f076a008420d80e881170aec045407980f2022e01a806a80f301e42d183b50e6501e6008806a80ef00940354041808201dc03c92a90c0a01ac218803715be03cc5ac80ab1f4901e603c8077006e03cc3598cd52032022a03cd639008101de0208037255232fa020c03700824a6c65f404180ee03cc01b8adf00820734302809f0cde07bc19540778082) (ReplayFast.packedGroup 6 0x1d92053d43b0c0a0952021c13110ee010a051d7e71535021e02395ad0d3a1222034c47508fa3bac1488f0a80b315240344057a0de029c674805901d6005466885290b5e015a02cc0a700b230f437e80870772028a043c08715b233a4634906f01cf2dfc8bf40a395b2029c674906f00b230f437e808718d21c5c5bf85ad0ed101660438c69014e33a402c8ad917f633cc1ec883101d241bc5bf86f922fe0ee45bb80ed0076028c5cd812b01cd03a62b78a79008d028e2aa8a5d0a46037c00a4059814e016456c80a31976016456c80eb002a149c37d906f14b233cc5bf8b85244a49642d6885708b21c4c3418b1c80b32dfc65d8bfb025a021c63480a719d20164a2e9039099e1d4c66840a7814e2b640748097002a03bc61e8cbb0a4e33cc1ed80de81d3296408f40a7835a029c074828c814f296404b8cbb014e2e141d785a7012e005450788a32e82238c22192ed20521cac8d340a7814e30f2073c0e7145a52b2077cbfb042232ea043c45d09ca03bc61e862f010e03c456c408788ba021a078cbfb068e2e6c5a98a5329da1ee43d2954881df296410340ed99a216842d2801519d216bc6798cd10a5241bc91240eb835a0364b3680ea8147028cb058c3c81d7028c61e40e989ce2b62073c2c920721dd43bc92710fb60d6c16383ee81c74a4c02340a7814e01d407140a780ea2fec5cd890519e5028e2728bfb14a6284a043c3e518d20ecc52c80a3045e021c0f480e7014e30f2073c3cd11365742053cc690766028c04381e9012e2fec6798b9b0706029c1a0872707722412051cce92c1630f43178cd101461c24b05862f187a2fec1d98cf3173609d45a98a5304da081487a872b21f5028e5fd8cf3014600545c285af28a604cc41386830f921d3a072c6db1109038e27283b907061c54341906f255633cc317882f0215037e95587170e2a042c2d686831039036623580958cfe0252068c709180901ce29785ff00e501e694d8c5b176a04c443a83d918b1001e0038078819f001c0da40cd800e093a063c00713ad030e00389be816f001cbc740a3800e04e2050c00716f9027e0038654812b001cae54087800e5aba040c007042901f6003877c80f7001ca004073800e191a037c007266501b6003923280d7001c387405f800e1b42022c1db15362ebc4a78be48087005436a871c803f0c2c8e24015a536007c00a86d5008a02c42738043026221dc0fc965b10d1010e03680150086193c37186eb10ea20f42344043803e00540228193003e005402284e70162010c5f38c5d1716336c09892ab10ea21fc1dc83db0f6a1f043ee83e92e1230a2021c017002b2fb40218cdf033201b400a801f09ce010c66f86770a7632ba00acbed0086337c33b801f171e098400a8a132c1630ba00acb8f00be30bc5f680430029017e00f8055800e20e2021c035004a01546178bed006a007c006802118c2106c18e403d8cf2558a00fc01f009600f4021968519bd010e01e804325362fb2021c03d00864a6c5a2404380da4a6c01e8a33003e047c32c803d159e06f4657403d806e028c00f8043003e012c00f85a5000e04c443a87b5003e00bc12b862925ee07e4a30803c8087012c5f3403b800e518200fd29b003e00ec630801f176e010c62f403b8076076c66c8cd700872a1c098403b80d600ec5678043185e007c27d959f19c600945c7867500bd01ae01d959f19be338c27d8acf0ce245fc1dc92ab00da108c085405fadde065201dc03b0086017c0358025006901ae098807d10e9017e0988875008613ec0098115185a42e4614403b808613ec5d380f32b7204c443a885d007619c40128be68087010c54a80cb17d9010e0218257021e284c02ac67319c5010e01780550086284c66f867119c5015601781a700870e0cb12810b19c617dc0b0803f8022002a01ec04b185100ee079867516b5007e95480170076056400f403b832e007e4e18c2f171e2fb45a2825b03e6284a00ac38f19bd004e01b83db0e2e1c540f28691005e004c2e280070b4251841c4401391d2047a003c0070026005400f817702a6034404084970079005600f8007002a1c0c01d84a10d5100ee72780d10026001c00a86dd007e37ec6e6803d052e0d8c0b8837b00762c6a01fc01f000e125c040403d9bc2393c36286dd1c62190c037401f800e00543838703007a2adc00f403dafc2001a00fc007002605dc00f8dcc8077005470d8dfb07ce36d2009c007002a004c70684a10f2d004e00986dd0dc215ec70640138dbe1b7437080810a32011c70884431c0a00245964007802600ec00386c90102147428c868f007a1c5402a89ae807b001c00980810a321a3c13c403b802a1c0c35180130102147400386c9064a1c4401d80910496021c3a4403b800e0204009851d0e220c9400a86df0d921c1c36e870300d60e8417a803b039a0024180808714d610246d08d8b1b7e36f46e183e7070d00ee6e9801f8dbe1b7437080b680270284003801301be007c9d98e26803f001c00a87470bb21e5a009c047000e16b436f86dd0dc2110c06390250026120423b8b2d1c5e176401f813e8027011c36f86e10886409400386dd012a17642bd40078dbe1b8404f8007008e004c00f84432049007e0098007008e027c06697850101004e00386df0dc2110c04080c3000e00f404f80130dc21b7c023848308ee))) (q (ReplayFast.packedGroup 6 0x208c41f880f0ffa215c145803f008e037423491e709b228dc07982c1029a1d5c052403f812e0054b42800709660014075800f0e2616b42c08821107e037cba0804b00ae01349b8961b007e02aa026c519039a13bc35383190a25003eb428097002a001c00284b301d6037c02580570d061a2c388969b01e6215441f8469008e14642ba800e807f097c01f4005812e0054b42804b00ae169400286830d261a2c07980070be612ccb4d8855107e11a40238eaf0ace16b408c80b900c500162d296850096015c33b8097002a1bec83780050cfe001c2fa804d1d5e16b44459225104a148c3608529017e1a14038404dad0a012c02b8047085e001433f8097002a001c25986770df641bc31c87130b5a222c91287ff0a52042426c4005ad0a001c0028097002a5a1438a804d00a2264c9f489aa80a303cc2598050809b1c5404b95c52e820054b42804b1796015c023842f096609b4078911d146e4ea44218073224a1ffc22382df009a11ec76b4005812e0054b4280070966012c02b8715000a264c0238077085e0534419407781e601460258057008e4a1c787400f801e1c4a01bc1ff00a245fc01b406d8df22d3a00fc4b30029005e9148042800b19fc0fe8017003e0eb401d800500da183c2eb8712800b0014b0580b480df010c028807904be06ea00fc017067e07f400f804b2e82015c003838d0752030404180538eda029a00fc00503fa005c19f8329041a0ee433f80b5076a01bc00f85ad00a6030401c4053800a19fc02980b10071014e33f83ed0fae1f6c41a80770b9a014a03bc7c10f6a4bdc3fd93b0803f06b406c80e7066e4fac1c682eb000e030404182571d9d005e00b835d00ee007c0b880a30cfe02ec08385190a2e17944ce80470f5e28840638f43081d02ee352871102ea003a00fc3b52a7208940fe867f003d028e025807783fa001433f86a9020e08e41da9539081e1a8a00bc67f002e1aa203ac5310185007e03782f9063e070200bc1fd000a005c0838239076a54e42078a3a802f02ec00b80ff0a32145c03b936105e604bc48c40178cfe02ec28c85170bca1a8c023840f2296007a002c67f0762001403a9505067a050cbb1915b0a2e147c19080e10446184c06d4005867a19fc35480a3001a001406e8057067a19fc00380170bea5d8c0e896cd0d060a8407e866712ca158a051c3b1141a0cf433f86a90146001419e867f079a0744b66865d01fa158a051d32b000a08c419e867f2d9900ce1868a130c9a0202002d7630cfe0cf435483b12a0a0cf433f85150a3a278c995800501f2036c1578032800b0ec4035800503a6279cbd240018002028a02bc00100ad037e00080de81b3000406c40458002011202ec00100b900460008010817f000405f4109800209aa082c00108c103de0008b7681eb000414c40f38002042a078c00114d503be0008b8c81db0004b6c40eb80024e1a074c001168d039e0008b2081c7000427240d5800211aa065c0012f290306000896a8173000450e40b1800226f2057c001178102b60008bae815700045ec40a980022d32053c001121102960008b80812b0004499408580022daa041c001134102060008b0e80e300045c3406780022d8a032c00115dd01560008afe8087000458d403f80022cca01bc001157d005e000800d16fd001e000800b000e02a4636400b80022d640558057000e31b407980170016310497b87b91082019c25a810a801700040038c6d00160f34027932b0101005e0008b7e800f00040058adf000e33b4107801707b64aac085802f173e00d402b845f16b100be1ed871703ca4aac1a583ad2b62009401d80f7015e030c0d24007802e0f6c1a5800b012e4aac00380b911c1001e00080f3002e0f6c955810b0096015cb4787150d0633540058a6f173e001c0e4870d0246011a00bc001188203cc0058017197e1acc7008cd4802f005c0058023800200fa00bc001002e33b40008097002a335429480850002002c56f8097002a31040c380f3068e2d1c36d80e508b61efc2d6841b0715005e00080f300162b7c1078b470db6005c1dc80e6802f00045a387170b5a000407986db16fe5542005c00101e6006c5a38c41068e008c676802f18da005c0058057077200f49558b9f0216139c02e8cbf07f63352017c00114de0ecc4a140238096000400d8c4101e601d45cf805704c24bdc3de8b470045006e02a960a802f006c0008c410096005c1dc80ad0069006e00d800116fe0094009401b800259b4acf8015075e53340c283db01e6039493f80010e2e452466a4017800233b4005c001035a29bc005801301b2139c66a8b7f002a32fc4f685af0292038a009c0012a65002e00080f3063a284c5cf803504c2015a004c001011e073406089a0800300dc09888750f6a0024000800b09ce004cb05801a802700dc31c800b800200dc0058419005d002e0008013001204c443a87b500e20fc2004c009000300dc0588000801300dc005813110ea005c004804309ce01940418a9c811328a408980e08107004c021813110ea1ed42a08083152d0196021801715ae032c633400b806a002c2e3960b026221d402186d517320292005c13110ee00dc36a8065002a03540058b9880cb00dc401802e8087002409888750086095c04440438086019401783b501290226086876480cb0224053860500ca) (q (ReplayFast.packedGroup 6 0x15c00980f10066003c85b40018002002400a800b0cfe0cfc09a929b000e03ac00d8a2901bd000600b800b000a056427383290012000c94d801501e6015c83780070ce20004326801910c5000633886fb216e00044458825008a0c3c00cc04301523ba4040401780164a6c0098057000603cc00480150df603c40198493001f193402a400980160f840018499001214b42d0950f004e0324007801d002e0ca434e88c312260cfc03d80b7076e00641bf83890a5a03c423389ad008e2be428881b8803b4a6c01a805b0045005e00580092a1e000c03a80270b4214b424c8005002e19fc0ac84e70d52046c3a285070a3a041c08193ed095a12e420a80470362594407b8f0f01e5005e00e800b00120e24a878027001e1a0c29680a10006147407e8103019a005a00ec3e1001214b400180b7003a1684012854900b2166c2a981572eea0ddc0b58bd6804b002c1f080090a5a000c05b950f004e03241c4818500fa00941bf81850b4203cc07a8467038620a44158048804b1bd489f80f4803b002c004800f2a1e009c06485a1093200141e88711116e0b4425c959709ae027c0e281bf06ba01ac34c8024801f002c004852d2a1e028401383e100060dcc33f867d0712003c353851d01fa040c05b8829002f4a6c00b400f80160024a8783730cfa19fc3858715004e03242d0852d09320f840018329118603ec05b801906ba017cbb5808b00f900260058499001219bc33e87d9003a009c064929b01d2001c02b800f06521a6c4898715077248a403780ae801f002433e801d004e4a6c014800f0d4d00a600180050a3a040c023979d088615ec75b400f801219f4001929b01e6017400580e9003a009c33f87090cde0014341869900565dd4a61849d04de14cc2cd8185005201fc00740298052033407a402b80ae0014015842701e22d3a015cbd70052128c2448046805301fc2bd402789320f84044401d8cfa19fc005929b000e015c04a808300c20302004c009253600d402d80108013002c004929b00370734041800700ae014c060401792060192004c00909320f84001800500361c5c2e18a4f002e00e200dc003000a28a413c80178206011cbce84432c023ada004c49907c2000c35086a9003600d400480170b86230c01396cf02960074018844b17ad009e35086a90016006c01a83290d06000c01380f301d2001c009805701e200cc056884f00cd009e00586a90652006c01a80090932005c2e183e111860dfc00c40178016126435480090856006c01a80052af21c5c0128363002d009613686f5020a03c421440178d520f8424c80090e2e0f8c461801b08560ca4005803500321f641bf800b006a09b438b83b9000a55e40748013020a05a400b401984da1bd44bb8227000e03c402a816500c90026005801b04ea00d435486a10932000c00c802b08de112c5eb8025001255e4b8140098e224a6c0bb800880371aa4350849907c2000c00d808f005200640158093050e11bc01385990b36008438896b91d22112c0b18024804f1c342d18aab2536004200dc33f093228a4089838c8017002c00d867f1cf21a84354869102e60e32007c0030d22003a012c4a3010d006e002800b2c16000c1f0803507b60d2c874871503ca033c9d0801b005a009444b8391016e163c05e4025801623a41f083db2cb243a40f280e10062040438a834b000616a41bc849d17ae27f49d2401b87b6596400590e903ca23a438a80052c16033c9d083e101c204041a58003050e16a41bc8163001f11b40aa80468017000c002800b00360f8401a83db069643a41c8960b03ca003c2c780b6803700bc01d80050b4602ca005c1732d1e000c00288e9149e011c01f80270cfe009401d80412d9a1a8c08380fd02061a0c75180d10542095c1ed800b01e6001c02b864b1075002e12b80470006001493d86f50e2e4edc00d827f0016012c2c6800e801700dc33981b100161d8c47d8ad48017002c41d404b808e012c221816f0135012e2a6854b0135010649f869d07b61c6201fc3cd009e57445c88912804f4a6c013403795ae15c4020400f834a4844092800e804f23a45278047000603cc003803500ae192c07890b6801f180c02f400b93b601a414940038d16003c7528a3b001e1a2c353800b0052006413981cd01a603140468091001e00142908003252e0252005c00f2556071c345826d006e1bd4078802703525a3c191831f227e43d40058065054e0202013c037008e1bd4078805704da003cac1868b000a1a9cb6889d501fa3e9c88a865900ca03bc15b8026806f003c95595830d161a9c13c83630c89003e007929706524aac1dc80370182001c36d86f90ce60f4491480b0806f4aac1e892ab2b0607bc18c8005006e1f2c3c34037801e116400281ef0e1227b4071868b2556560c4a293fb06320ee40e3809d0b82230c13680f1262659bc13a800700ae012c00386f920de015c2138435094a12ac8638037221a05bc0f04037839600da007c1c72b06011c00789ed007e17041c6818101c6015c078800b085e012e2fa806c807f003c4f68047002a1bec01f866f0cfe060400580f100ae17d41df403fa556560c00789452abd003e3458005018a034c29086a1039a19fc33e8181000e015c06590b6800b0014b42804b00ae19dc04b8015000e17d425980eb001e1c4c2d685811042) (ReplayFast.packedGroup 3 0x129b0012005437d800b000603cc003800500ae41bc3388001001a003c042803d01ca1b04428829f2c7e4892007c007000a015c000800d00c219c400180f309b60192006c009002a000400580ed000a001ca5c80568003000433f86a30d06001c0028057212e002400f8006800b00040048015001600d401087170772003400280c0801b002c01a80210e2e0f8c1f0867d04a6000404c8010800b54e4263808305460352000c009002a002c0018329000219f494d80350042003409a80f3000e0cfc38b85f7077228a40588083018202e41f485290dce035c3ea4001a536000400480150df6002c00180f3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37963 : (runProg 6 (evenMask 217) (s37963,get4 s37963 0) p37963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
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
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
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
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h46 h64 h76 h84 h90 h91 h102 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,Z7060,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4584,(R (R Z7849 u44 44) u116 116),(R u71 Z742 71)⟩,⟨(R Z1654 u128 128),(R (R Z5413 u90 90) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2548 121),(R Z6527 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,Z7302,(R Z190 u84 84)⟩,⟨(R Z943 u27 27),(R (R Z4917 u84 84) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1831,(R Z5675 u107 107),Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6743,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4174 u84 84) u117 117),(R Z7512 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z5102 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6823,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4392,(R Z7671 u116 116),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),Z5275,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2316 u46 46),(R Z6218 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z7089,(R u65 Z25 65)⟩,⟨(R u76 Z791 76),Z4624,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),(R Z5552 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6602,Z2611,Z2611⟩⟩,⟨⟨Z290,(R Z4051 u84 84),(R (R Z7358 u28 28) u44 44),Z290⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨Z1862,(R Z5703 u117 117),Z1862,Z1862⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6764,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,Z7543,(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5130 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u102 102),Z6029,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3321,(R (R Z6844 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨Z644,Z4416,(R Z7732 u116 116),Z644⟩,⟨(R Z1495 u125 125),(R Z5327 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2380 126),Z6294,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,Z6941,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7155,(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R Z4660 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5582 u117 117),Z1758,Z1758⟩,⟨(R Z2662 u116 116),(R Z6666 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4100,Z7417,(R u7 Z316 7)⟩,⟨Z1082,(R Z5022 u107 107),Z1082,Z1082⟩,⟨(R u38 Z1925 38),(R Z5790 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4275 u90 90),Z7581,(R Z491 u90 90)⟩,⟨(R u120 Z1228 120),(R Z5167 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2161 u46 46),Z6090,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3376,(R Z6867 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z680,Z4476,(R (R Z7761 u28 28) u116 116),Z680⟩,⟨(R Z1577 u63 63),(R Z5350 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2441 127),(R Z6362 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3591,(R Z6982 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R Z7270 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4701,Z882,Z882⟩,⟨Z1794,Z5630,Z1794,Z1794⟩,⟨Z2729,Z6718,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),(R Z4136 u84 84),(R (R Z7484 u44 44) u116 116),(R u71 Z333 71)⟩,⟨Z1108,(R Z5059 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6805,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4298 u90 90) u117 117),(R Z7619 u44 44),(R u76 Z581 76)⟩,⟨(R u91 Z1370 91),(R (R Z5204 u90 90) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2210 u44 44),(R Z6154 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3428,Z6887,Z3428,Z3428⟩⟩,⟨⟨Z704,Z4508,(R Z7817 u116 116),Z704⟩,⟨(R u127 (R u91 Z1597 91) 127),(R (R Z5385 u90 90) u107 107),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2493,(R Z6434 u44 44),Z2493,Z2493⟩,⟨Z3642,(R Z7020 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z7064 u44 44),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R Z4595 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1658 u128 128),Z5519,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2576,(R Z6546 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7316 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,Z4930,Z971,Z971⟩,⟨(R Z1840 u44 44),Z5682,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6749,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4184 u84 84),(R Z7520 u116 116),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5109 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z2032 38),Z5982,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u126 Z3207 126),Z6830,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,Z4396,(R (R Z7683 u44 44) u116 116),Z615⟩,⟨(R Z1469 u30 30),Z5285,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,Z6234,Z2321,Z2321⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R Z7103 u44 44),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z4632,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u38 Z1713 38),Z5560,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2620,Z6618,Z2620,Z2620⟩⟩,⟨⟨(R Z297 u102 102),(R Z4060 u90 90),Z7378,(R Z297 u102 102)⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨(R Z1869 u116 116),(R Z5759 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6771,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z436,Z4235,(R Z7548 u44 44),Z436⟩,⟨Z1182,(R (R Z5134 u84 84) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z6851,Z3326,Z3326⟩⟩,⟨⟨Z650,Z4442,(R Z7743 u28 28),Z650⟩,⟨(R Z1499 u125 125),(R Z5333 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2393 126),(R Z6310 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z6953,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R Z7163 u44 44),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4674,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5593,Z1762,Z1762⟩,⟨Z2668,Z6678,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4107 u117 117),Z7428,(R u71 Z320 71)⟩,⟨Z1092,(R Z5027 u107 107),Z1092,Z1092⟩,⟨(R u38 Z1931 38),(R Z5796 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2953 121),Z6790,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4280 u90 90) u107 107),(R Z7590 u28 28),(R Z519 u27 27)⟩,⟨(R u57 Z1244 57),(R Z5173 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨Z3385,(R Z6872 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z687,Z4486,(R (R Z7768 u28 28) u116 116),Z687⟩,⟨Z1581,(R Z5356 u90 90),Z1581,Z1581⟩,⟨Z2463,Z6378,Z2463,Z2463⟩,⟨Z3596,(R Z6990 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R Z7276 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z4713 u117 117),Z909,Z909⟩,⟨Z1814,Z5641,Z1814,Z1814⟩,⟨Z2743,Z6724,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z337 7),(R Z4144 u84 84),Z7494,(R u7 Z337 7)⟩,⟨Z1114,(R Z5066 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z585 76),(R Z4307 u90 90),(R Z7625 u116 116),(R u76 Z585 76)⟩,⟨(R u91 Z1378 91),(R Z5231 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2280,Z6170,Z2280,Z2280⟩,⟨Z3445,(R Z6891 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z4563,(R Z7823 u44 44),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5392 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z6462,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3651,Z7026,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7070,(R u1 Z16 1)⟩,⟨Z778,(R Z4602 u107 107),Z778,Z778⟩,⟨(R u1 Z1672 1),Z5526,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R (R Z6562 u28 28) u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,Z7335,(R u71 (R u65 Z232 65) 71)⟩,⟨Z977,(R Z4938 u90 90),Z977,Z977⟩,⟨Z1846,Z5688,Z1846,Z1846⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6754 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4204,(R (R Z7527 u28 28) u44 44),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5115 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),Z6002,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3257 127),Z6834,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z625,Z4402,Z7712,Z625⟩,⟨Z1475,Z5292,Z1475,Z1475⟩,⟨Z2336,(R Z6254 u28 28),Z2336,Z2336⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R (R Z7135 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),Z4643,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1726,Z5566,Z1726,Z1726⟩,⟨Z2635,(R Z6638 u44 44),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z4074,Z7399,(R u7 Z305 7)⟩,⟨Z1054,(R Z4993 u107 107),Z1054,Z1054⟩,⟨(R u38 Z1876 38),Z5768,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z2939 57),(R Z6775 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4247,(R Z7561 u44 44),(R Z462 u12 12)⟩,⟨(R Z1206 u56 56),(R (R Z5153 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),Z6054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩,⟨⟨Z654,Z4452,(R Z7749 u28 28),Z654⟩,⟨(R u126 Z1541 126),(R Z5340 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2408,Z6326,Z2408,Z2408⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R Z7192 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4679 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z5612,Z1768,Z1768⟩,⟨Z2675,(R (R Z6695 u44 44) u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z325 71),Z4116,Z7454,(R u71 Z325 71)⟩,⟨(R Z1100 u30 30),(R Z5038 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1943 38),(R Z5805 u107 107),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6795,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4287 u90 90),(R Z7594 u28 28),(R u91 Z531 91)⟩,⟨(R u121 Z1279 121),(R (R Z5179 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨Z3412,(R Z6878 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z692,Z4492,Z7798,Z692⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5361 u90 90),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6390,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3611,(R (R Z6997 u28 28) u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R Z7290 u116 116),Z160⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4904 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1818,Z5664,Z1818,Z1818⟩,⟨(R u62 Z2777 62),(R Z6729 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4154 u84 84) u107 107),Z7498,(R u7 Z342 7)⟩,⟨Z1121,(R (R Z5074 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6813,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4376,Z7636,(R u76 Z589 76)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5249 u107 107),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u76 Z2284 76),Z6186,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),Z4568,(R (R Z7828 u44 44) u116 116),(R u7 Z720 7)⟩,⟨Z1633,(R Z5398 u90 90),Z1633,Z1633⟩,⟨Z2507,(R Z6486 u116 116),Z2507,Z2507⟩,⟨Z3658,(R (R Z7032 u44 44) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7076,(R u65 Z20 65)⟩,⟨(R u76 Z785 76),(R Z4614 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),Z5543,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6574,Z2605,Z2605⟩⟩,⟨⟨(R u38 Z267 38),Z3942,Z7347,(R u38 Z267 38)⟩,⟨Z986,(R (R Z4948 u90 90) u117 117),Z986,Z986⟩,⟨Z1853,(R Z5694 u117 117),Z1853,Z1853⟩,⟨(R u120 Z2907 120),(R Z6760 u44 44),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4218 u107 107),Z7533,(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2073 120),(R Z6015 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6840 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R Z4407 u117 117),(R Z7719 u44 44),Z632⟩,⟨Z1484,(R Z5299 u117 117),Z1484,Z1484⟩,⟨(R Z2345 u125 125),Z6270,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R Z6936 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R Z7148 u44 44),(R u1 Z37 1)⟩,⟨Z808,Z4654,Z808,Z808⟩,⟨Z1746,Z5572,Z1746,Z1746⟩,⟨Z2655,Z6654,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),(R Z4088 u107 107),Z7405,(R u7 Z310 7)⟩,⟨(R Z1075 u117 117),(R Z4998 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5775 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2943 57),Z6782,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4266 u90 90),Z7567,(R u76 Z477 76)⟩,⟨(R u120 Z1217 120),(R (R Z5160 u84 84) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4462,(R Z7754 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R Z5345 u90 90),Z1553,Z1553⟩,⟨Z2429,(R Z6342 u116 116),Z2429,Z2429⟩,⟨Z3568,(R Z6972 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3808,Z7240,(R u65 Z71 65)⟩,⟨Z866,Z4688,Z866,Z866⟩,⟨Z1788,(R (R Z5621 u107 107) u117 117),Z1788,Z1788⟩,⟨Z2682,Z6713,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4126 u84 84) u90 90),(R Z7470 u44 44),(R u71 Z329 71)⟩,⟨Z1104,Z5045,Z1104,Z1104⟩,⟨(R (R u38 Z1949 38) u46 46),Z5821,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6801,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4292 u90 90),Z7612,(R u76 Z577 76)⟩,⟨(R Z1312 u28 28),(R (R Z5188 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3422,(R Z6883 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z700,(R Z4498 u117 117),(R Z7810 u116 116),Z700⟩,⟨(R u91 Z1591 91),(R Z5380 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2485,(R Z6410 u28 28),Z2485,Z2485⟩,⟨Z3616,Z7009,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,(R Z7297 u28 28),(R Z165 u12 12)⟩,⟨(R Z938 u27 27),(R Z4909 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1824,Z5670,Z1824,Z1824⟩,⟨(R u62 Z2790 62),Z6735,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4167 u84 84),Z7507,(R u71 Z362 71)⟩,⟨Z1126,(R (R Z5082 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u71 Z2013 71),(R Z5939 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6817,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4386 u107 107),(R Z7645 u28 28),(R u76 Z593 76)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5254 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u76 Z2288 76),Z6202,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3456,(R Z6899 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),(R Z4575 u117 117),(R (R Z7838 u44 44) u116 116),(R u71 Z733 71)⟩,⟨Z1640,(R (R Z5404 u90 90) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3672,Z7054,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7061,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z4590 u107 107),(R (R Z7851 u44 44) u116 116),(R u71 Z745 71)⟩,⟨(R Z1655 u128 128),Z5511,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2556 u117 117),(R Z6534 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z194,Z3868,(R Z7303 u44 44),Z194⟩,⟨(R u91 Z958 91),(R Z4919 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1834,(R (R Z5676 u107 107) u117 117),Z1834,Z1834⟩,⟨Z2825,(R Z6744 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4176 u84 84) u117 117),Z7515,(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5103 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5970,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z6824,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4393,Z7673,(R u76 Z598 76)⟩,⟨Z1447,(R Z5278 u107 107),Z1447,Z1447⟩,⟨(R Z2318 u46 46),Z6222,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7091 u44 44),(R u65 Z26 65)⟩,⟨Z794,Z4627,Z794,Z794⟩,⟨(R u65 Z1704 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6606,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z294,(R Z4052 u84 84),(R (R Z7360 u28 28) u116 116),Z294⟩,⟨Z1025,Z4973,Z1025,Z1025⟩,⟨(R Z1865 u116 116),(R Z5754 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6765,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R Z7544 u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5131 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3322,(R Z6845 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z646,Z4422,(R (R Z7739 u28 28) u116 116),Z646⟩,⟨(R Z1496 u125 125),(R Z5328 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),Z6298,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,(R Z6942 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R Z7156 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u102 102),Z5588,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6670,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z4102,(R Z7419 u44 44),(R u7 Z317 7)⟩,⟨Z1083,(R Z5023 u107 107),Z1083,Z1083⟩,⟨(R u38 Z1927 38),(R Z5791 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z2948 57),Z6787,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4276 u90 90),Z7582,(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1229 u84 84),(R (R Z5168 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6094 u116 116),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3378,Z6868,Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z4478 u107 107),(R (R Z7763 u28 28) u44 44),Z683⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5353 u90 90),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u127 Z2443 127),Z6366,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3593,Z6985,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,Z7273,(R u7 (R u1 Z100 1) 7)⟩,⟨Z885,Z4702,Z885,Z885⟩,⟨Z1797,Z5636,Z1797,Z1797⟩,⟨Z2735,Z6719,Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4138 u84 84),(R Z7486 u116 116),Z334⟩,⟨Z1110,(R Z5060 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1986 7),(R Z5833 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6806,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4299 u90 90) u117 117),(R Z7621 u116 116),(R u76 Z582 76)⟩,⟨(R u91 Z1372 91),(R Z5206 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2212 u44 44),Z6158,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3430,Z6888,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z4554 u107 107),(R Z7819 u44 44),Z705⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2495,(R Z6442 u116 116),Z2495,Z2495⟩,⟨Z3645,Z7022,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z7066 u116 116),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z4596 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5523 u107 107),Z1659,Z1659⟩,⟨Z2579,(R Z6550 u28 28),Z2579,Z2579⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,Z7326,(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,Z4931,Z973,Z973⟩,⟨(R Z1842 u44 44),(R Z5683 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6750,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z386,(R Z4191 u90 90),Z7521,Z386⟩,⟨(R u7 Z1143 7),(R Z5110 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z5990 u28 28),Z2035,Z2035⟩,⟨(R u126 Z3208 126),Z6831,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z618,Z4398,(R (R Z7693 u28 28) u44 44),Z618⟩,⟨(R Z1470 u30 30),Z5286,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2322,Z6238,Z2322,Z2322⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7124 u44 44),(R u65 Z30 65)⟩,⟨Z798,(R Z4635 u117 117),Z798,Z798⟩,⟨Z1714,Z5561,Z1714,Z1714⟩,⟨Z2623,(R Z6622 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u102 102),Z4067,(R Z7390 u116 116),(R Z298 u102 102)⟩,⟨Z1046,Z4985,Z1046,Z1046⟩,⟨(R Z1870 u116 116),Z5762,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2935 57),Z6772,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,Z4236,(R Z7550 u116 116),Z440⟩,⟨Z1193,(R Z5136 u84 84),Z1193,Z1193⟩,⟨(R u57 Z2099 57),Z6042,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3333,(R Z6852 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z651,Z4448,(R (R Z7744 u28 28) u44 44),Z651⟩,⟨(R u126 Z1530 126),(R Z5334 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u102 102),Z6314,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3545,Z6954,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R Z7165 u116 116),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4675,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u102 102),(R Z5594 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,(R Z6682 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),(R Z4108 u117 117),Z7437,(R u71 Z321 71)⟩,⟨Z1095,Z5029,Z1095,Z1095⟩,⟨(R u38 Z1934 38),(R Z5800 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2961 121),(R Z6791 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4283 u90 90),(R Z7591 u28 28),(R u76 Z520 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5174 u84 84) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2173,Z6110,Z2173,Z2173⟩,⟨Z3386,(R Z6874 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z689,Z4488,(R Z7772 u44 44),Z689⟩,⟨Z1582,(R Z5357 u90 90),Z1582,Z1582⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6382,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3606,(R Z6993 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R Z7283 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4714 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5645,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2744,Z6725,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),(R Z4150 u84 84),Z7495,(R u7 Z339 7)⟩,⟨Z1116,(R Z5068 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6810,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4308 u90 90),(R (R Z7628 u44 44) u116 116),(R u76 Z586 76)⟩,⟨(R u91 Z1379 91),Z5233,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u76 Z2281 76),Z6174,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4564,Z7824,(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5393 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z6466,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3653,Z7028,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R Z7072 u28 28),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R Z4603 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R (R Z6563 u28 28) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7336,(R u71 (R u65 Z233 65) 71)⟩,⟨Z980,(R Z4940 u90 90),Z980,Z980⟩,⟨Z1848,(R Z5689 u117 117),Z1848,Z1848⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6756,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R Z7528 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5117 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6835 u44 44),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z626,Z4403,Z7713,Z626⟩,⟨Z1476,(R Z5294 u117 117),Z1476,Z1476⟩,⟨Z2339,Z6258,Z2339,Z2339⟩,⟨Z3506,Z6932,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7145,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),Z4644,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1727,Z5567,Z1727,Z1727⟩,⟨Z2637,(R Z6639 u44 44),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z306 7),Z4076,(R Z7401 u28 28),(R u7 Z306 7)⟩,⟨Z1070,Z4994,Z1070,Z1070⟩,⟨(R u38 Z1879 38),(R Z5770 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2940 57),Z6779,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4248,(R (R Z7562 u44 44) u116 116),(R u76 Z467 76)⟩,⟨(R Z1207 u56 56),(R Z5155 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),(R Z6062 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z6859 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4454 u117 117),(R (R Z7750 u28 28) u44 44),Z657⟩,⟨(R u126 Z1542 126),(R Z5342 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z6330,Z2423,Z2423⟩,⟨Z3563,Z6964,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,Z7195,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z4680 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R Z5613 u117 117),Z1770,Z1770⟩,⟨Z2676,(R Z6698 u44 44),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z326 71),(R Z4122 u84 84),Z7461,(R u71 Z326 71)⟩,⟨(R Z1101 u30 30),Z5040,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5809 u107 107),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2965,(R Z6796 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z573 76),(R Z4288 u90 90),(R (R Z7595 u28 28) u116 116),(R u76 Z573 76)⟩,⟨(R u121 Z1280 121),(R Z5181 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨Z3413,(R (R Z6879 u44 44) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z693,Z4494,(R Z7799 u44 44),Z693⟩,⟨(R u127 Z1588 127),(R Z5376 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2481,(R Z6394 u116 116),Z2481,Z2481⟩,⟨Z3613,(R (R Z6999 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,Z7293,(R Z162 u12 12)⟩,⟨(R Z915 u90 90),(R (R Z4905 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6731,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4160 u84 84),(R Z7499 u116 116),(R u7 Z343 7)⟩,⟨Z1123,(R (R Z5075 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2007 71),(R Z5858 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z6814 u44 44),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),Z4382,Z7637,(R u76 Z590 76)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5250,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2285,Z6190,Z2285,Z2285⟩,⟨Z3452,Z6896,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R Z7829 u44 44),(R u7 Z722 7)⟩,⟨Z1634,(R (R Z5399 u90 90) u117 117),Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z6490,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7034 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7077,(R u65 Z21 65)⟩,⟨Z787,(R Z4615 u107 107),Z787,Z787⟩,⟨(R u65 Z1698 65),Z5545,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),(R Z6586 u44 44),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z3947,(R Z7354 u28 28),Z268⟩,⟨Z989,(R Z4950 u90 90),Z989,Z989⟩,⟨Z1855,Z5696,Z1855,Z1855⟩,⟨(R u120 Z2908 120),Z6761,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R Z7535 u44 44),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,Z6018,Z2074,Z2074⟩,⟨Z3317,(R Z6841 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z635,(R Z4408 u117 117),(R Z7723 u44 44),Z635⟩,⟨Z1485,Z5301,Z1485,Z1485⟩,⟨(R Z2346 u125 125),Z6274,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,Z6938,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R Z7150 u116 116),(R u1 Z38 1)⟩,⟨Z811,Z4655,Z811,Z811⟩,⟨Z1752,(R Z5573 u117 117),Z1752,Z1752⟩,⟨Z2658,(R Z6658 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z312 7),Z4092,(R Z7407 u44 44),(R u7 Z312 7)⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨(R (R Z1921 u102 102) u117 117),Z5777,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2944 57),(R Z6783 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4267 u90 90),(R Z7568 u28 28),(R u76 Z479 76)⟩,⟨Z1222,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1222,Z1222⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R (R Z7755 u28 28) u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨Z1555,(R Z5346 u90 90),Z1555,Z1555⟩,⟨(R u127 Z2430 127),Z6350,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3569,Z6976,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z87,Z3809,(R (R Z7253 u28 28) u44 44),Z87⟩,⟨Z875,(R Z4694 u117 117),Z875,Z875⟩,⟨Z1789,(R Z5623 u107 107),Z1789,Z1789⟩,⟨Z2686,Z6714,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4127 u84 84) u90 90),(R Z7472 u116 116),(R u71 Z330 71)⟩,⟨Z1105,(R Z5047 u117 117),Z1105,Z1105⟩,⟨(R (R u38 Z1950 38) u46 46),Z5823,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6802 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4294 u90 90),Z7613,(R u76 Z578 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5200 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨Z3424,Z6884,Z3424,Z3424⟩⟩,⟨⟨Z701,(R Z4499 u117 117),(R Z7812 u44 44),Z701⟩,⟨(R u127 (R u91 Z1592 91) 127),(R (R Z5382 u90 90) u107 107),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2487,Z6418,Z2487,Z2487⟩,⟨Z3618,(R Z7014 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3862,Z7299,(R Z166 u12 12)⟩,⟨Z940,(R (R Z4912 u84 84) u107 107),Z940,Z940⟩,⟨Z1825,(R Z5672 u107 107),Z1825,Z1825⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6738 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u84 84),(R Z7508 u44 44),(R u71 Z363 71)⟩,⟨Z1127,(R (R Z5083 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6818,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4387 u107 107),(R (R Z7650 u28 28) u116 116),(R u76 Z594 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5256,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2289 u107 107),Z6206,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3458,Z6900,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),(R Z4576 u117 117),(R Z7842 u116 116),(R u71 Z736 71)⟩,⟨Z1643,(R Z5406 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z6518 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3674,Z7055,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z7062,(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z4592 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u128 128),Z5516,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z7308,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z961 91),(R Z4921 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1837,(R Z5678 u107 107),Z1837,Z1837⟩,⟨(R Z2848 u56 56),Z6745,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4182 u84 84),Z7516,(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),(R Z6825 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,Z4394,Z7675,Z599⟩,⟨Z1458,(R (R Z5281 u107 107) u117 117),Z1458,Z1458⟩,⟨(R Z2319 u46 46),(R Z6226 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3489,(R Z6922 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7100,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z4628,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1706,(R Z5557 u107 107),Z1706,Z1706⟩,⟨Z2613,Z6610,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u102 102),Z4055,Z7364,(R Z295 u102 102)⟩,⟨Z1028,(R Z4975 u117 117),Z1028,Z1028⟩,⟨(R Z1867 u116 116),(R Z5756 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6766,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4231,Z7546,(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5132 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6031,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R (R Z6846 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z647,Z4432,(R Z7741 u28 28),Z647⟩,⟨(R Z1497 u125 125),(R (R Z5331 u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2386 126),Z6302,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z6947,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7158,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u102 102),(R Z5589 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6674 u44 44),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z318 71),Z4103,(R Z7421 u116 116),(R u71 Z318 71)⟩,⟨Z1088,(R Z5024 u107 107),Z1088,Z1088⟩,⟨(R u38 Z1928 38),(R (R Z5792 u107 107) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2951 121),Z6788,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4278 u90 90) u107 107),(R Z7584 u44 44),(R Z515 u12 12)⟩,⟨Z1235,(R Z5170 u84 84),Z1235,Z1235⟩,⟨Z2164,(R Z6095 u116 116),Z2164,Z2164⟩,⟨Z3382,Z6869,Z3382,Z3382⟩⟩,⟨⟨Z684,(R Z4480 u107 107),(R (R (R Z7764 u28 28) u44 44) u116 116),Z684⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5354 u90 90) u107 107),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2449 u107 107),Z6370,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3594,Z6986,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R Z7274 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,Z4703,Z887,Z887⟩,⟨Z1803,Z5638,Z1803,Z1803⟩,⟨Z2740,Z6720,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z335 7),(R Z4140 u84 84),Z7490,(R u7 Z335 7)⟩,⟨Z1112,(R (R Z5064 u84 84) u107 107),Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6807,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4300 u90 90) u117 117),Z7622,(R u76 Z583 76)⟩,⟨(R u91 Z1373 91),Z5227,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2213 u44 44),(R Z6162 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3441,Z6889,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R Z4556 u107 107),(R Z7821 u116 116),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5388 u90 90) u107 107),Z1606,Z1606⟩,⟨Z2498,Z6446,Z2498,Z2498⟩,⟨Z3647,(R Z7023 u44 44),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7068,(R u1 Z14 1)⟩,⟨Z758,(R Z4598 u107 107),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5524,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R (R Z6554 u28 28) u44 44),Z2581,Z2581⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,Z7332,(R u71 (R u65 Z221 65) 71)⟩,⟨Z974,Z4932,Z974,Z974⟩,⟨(R Z1843 u44 44),Z5685,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2857 120),Z6751,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z387,(R Z4192 u90 90),(R Z7525 u28 28),Z387⟩,⟨(R u7 Z1145 7),(R (R Z5111 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u38 Z2041 38),Z5994,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3209 126),Z6832,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,Z4399,(R (R Z7695 u28 28) u116 116),Z620⟩,⟨(R Z1471 u30 30),(R Z5288 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z6242,Z2325,Z2325⟩,⟨Z3501,Z6927,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7132 u28 28),(R u65 Z31 65)⟩,⟨Z799,(R Z4636 u117 117),Z799,Z799⟩,⟨(R u38 Z1723 38),(R Z5562 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2632,Z6626,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z4068,(R (R Z7393 u44 44) u116 116),(R u7 Z302 7)⟩,⟨Z1049,(R Z4987 u117 117),Z1049,Z1049⟩,⟨Z1871,(R Z5764 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z6773,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z459,(R Z4239 u117 117),(R Z7557 u44 44),Z459⟩,⟨Z1199,(R Z5151 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2115 121),Z6046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩,⟨⟨Z652,Z4450,(R Z7745 u28 28),Z652⟩,⟨(R u126 Z1535 126),(R (R Z5336 u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3546,(R Z6955 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R (R Z7168 u44 44) u116 116),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4676,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u102 102),Z5596,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2670,(R Z6690 u44 44),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z322 71),Z4114,(R Z7446 u28 28),(R u71 Z322 71)⟩,⟨(R Z1097 u30 30),(R Z5032 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1936 38),(R Z5802 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2962 121),Z6793,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4284 u90 90),(R Z7592 u28 28),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5176 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2175,Z6114,Z2175,Z2175⟩,⟨Z3388,Z6875,Z3388,Z3388⟩⟩,⟨⟨Z690,Z4490,(R Z7778 u44 44),Z690⟩,⟨(R u127 Z1583 127),(R Z5358 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6386 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3608,(R Z6995 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R Z7285 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4715 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R Z5648 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2745,Z6726,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z340 7),(R Z4151 u84 84),Z7496,(R u7 Z340 7)⟩,⟨Z1118,(R (R Z5069 u84 84) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z5848 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6811,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4372,(R Z7630 u116 116),(R u76 Z587 76)⟩,⟨(R u91 Z1381 91),Z5237,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2282,Z6178,Z2282,Z2282⟩,⟨Z3447,Z6893,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4566,(R Z7825 u116 116),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5395 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2505 u128 128),Z6470,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3654,(R Z7029 u116 116),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7074,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),(R Z4604 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5528 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,(R Z6566 u28 28),Z2586,Z2586⟩⟩,⟨⟨Z247,Z3923,Z7337,Z247⟩,⟨Z982,(R Z4944 u90 90),Z982,Z982⟩,⟨Z1849,Z5691,Z1849,Z1849⟩,⟨(R u127 Z2868 127),Z6757,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4208,(R (R Z7529 u28 28) u116 116),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R Z5121 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),Z6010,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z6837 u116 116),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,Z4404,(R Z7714 u44 44),Z628⟩,⟨Z1479,Z5296,Z1479,Z1479⟩,⟨(R Z2342 u125 125),Z6262,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3512,Z6933,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7146,Z35⟩,⟨(R u76 Z803 76),Z4650,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1729 38),(R Z5568 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2651,(R Z6646 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z4082,Z7403,(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),Z4996,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1897,Z5772,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6780,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4260 u90 90),(R Z7564 u116 116),(R u76 Z470 76)⟩,⟨Z1210,(R (R Z5157 u84 84) u107 107),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z6070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z6860,Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4455 u117 117),(R Z7751 u28 28),Z663⟩,⟨(R u126 Z1546 126),(R (R Z5343 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u63 63),(R Z6334 u44 44),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3564,Z6965,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R Z7200 u116 116),(R u65 Z69 65)⟩,⟨Z859,Z4686,Z859,Z859⟩,⟨Z1773,Z5615,Z1773,Z1773⟩,⟨Z2680,(R Z6702 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R Z4123 u84 84),(R Z7466 u116 116),(R u71 Z327 71)⟩,⟨(R Z1102 u30 30),Z5042,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z5812 u107 107) u117 117),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6799,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4290 u90 90),(R Z7596 u28 28),(R u76 Z575 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5183 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2185,(R Z6130 u28 28),Z2185,Z2185⟩,⟨Z3415,(R Z6880 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z696,Z4495,(R Z7801 u116 116),Z696⟩,⟨(R u127 Z1589 127),(R Z5377 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2482,Z6398,Z2482,Z2482⟩,⟨Z3614,Z7002,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3859,Z7294,(R Z163 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4907 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u62 Z2781 62),Z6732,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4162 u84 84),(R Z7502 u28 28),(R u7 Z344 7)⟩,⟨Z1124,(R (R Z5076 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u71 Z2010 71),(R Z5864 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6815,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4383,(R Z7639 u44 44),(R u76 Z591 76)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5252,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u76 Z2286 76),(R Z6194 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3454,(R Z6897 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),Z4571,(R Z7830 u116 116),(R u7 Z723 7)⟩,⟨Z1635,(R Z5401 u90 90),Z1635,Z1635⟩,⟨(R u57 Z2512 57),(R Z6494 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7036 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7078 u44 44),(R u65 Z22 65)⟩,⟨Z788,(R Z4616 u107 107),Z788,Z788⟩,⟨(R u65 Z1700 65),(R Z5547 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6590,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z284,Z3955,(R Z7355 u28 28),Z284⟩,⟨(R Z992 u28 28),Z4966,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1857,(R Z5698 u117 117),Z1857,Z1857⟩,⟨(R u120 Z2914 120),(R Z6762 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,Z7540,(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z5128 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),(R Z6022 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3318,(R Z6842 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z637,Z4414,(R Z7725 u116 116),Z637⟩,⟨Z1487,Z5305,Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z6278 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z6939,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7153,(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R Z4658 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z5575,Z1753,Z1753⟩,⟨(R (R Z2660 u116 116) u123 123),Z6661,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z4096,(R Z7409 u116 116),(R u7 Z314 7)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨(R (R Z1922 u102 102) u117 117),Z5781,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),Z6784,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4268 u90 90),Z7572,(R u76 Z481 76)⟩,⟨(R u120 Z1223 120),(R (R Z5163 u84 84) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6086 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3373,(R Z6865 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4464,(R (R Z7757 u28 28) u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1556,(R Z5347 u90 90),Z1556,Z1556⟩,⟨(R u127 Z2435 127),Z6354,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3570,(R Z6978 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R Z7255 u28 28) u116 116),Z88⟩,⟨Z877,(R Z4695 u117 117),Z877,Z877⟩,⟨Z1790,Z5626,Z1790,Z1790⟩,⟨(R Z2689 u56 56),Z6715,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u84 84) u90 90),(R Z7479 u44 44),(R u71 Z331 71)⟩,⟨Z1106,Z5049,Z1106,Z1106⟩,⟨Z1977,(R Z5824 u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6803,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4295 u90 90),(R Z7614 u44 44),(R u76 Z579 76)⟩,⟨(R u91 Z1368 91),(R Z5201 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2207,Z6146,Z2207,Z2207⟩,⟨Z3425,Z6885,Z3425,Z3425⟩⟩,⟨⟨Z702,(R Z4500 u117 117),(R (R Z7813 u44 44) u116 116),Z702⟩,⟨(R u127 Z1594 127),(R (R Z5383 u90 90) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2489,Z6422,Z2489,Z2489⟩,⟨Z3619,Z7016,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3863,Z7300,(R u76 Z178 76)⟩,⟨(R Z941 u27 27),(R Z4915 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1828,(R Z5673 u107 107),Z1828,Z1828⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6740,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4170 u84 84),Z7509,(R u71 Z364 71)⟩,⟨Z1128,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4388 u107 107),Z7661,(R u76 Z595 76)⟩,⟨(R u91 Z1427 91),Z5271,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2295,Z6210,Z2295,Z2295⟩,⟨Z3469,Z6909,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),Z4582,(R (R Z7844 u44 44) u116 116),(R u71 Z739 71)⟩,⟨Z1646,(R (R Z5408 u90 90) u117 117),Z1646,Z1646⟩,⟨(R u121 Z2542 121),Z6522,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,Z7056,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,Z7063,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4594 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1657 u128 128),(R Z5517 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2564,(R Z6542 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,Z7314,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),Z4925,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1839 u44 44),Z5681,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6746 u116 116),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4183 u84 84),(R Z7518 u44 44),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R Z5108 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R Z6829 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,Z4395,(R Z7676 u116 116),Z609⟩,⟨Z1461,(R Z5283 u107 107),Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z6230,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3495,Z6924,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7101,(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z4631,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,Z5559,Z1712,Z1712⟩,⟨Z2619,(R Z6614 u44 44),Z2619,Z2619⟩⟩,⟨⟨(R Z296 u102 102),(R Z4059 u90 90),(R Z7366 u44 44),(R Z296 u102 102)⟩,⟨Z1032,Z4977,Z1032,Z1032⟩,⟨(R Z1868 u116 116),(R (R Z5757 u107 107) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6767,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4232,Z7547,(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5133 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6034,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,(R Z6847 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z649,Z4440,(R Z7742 u28 28),Z649⟩,⟨(R Z1498 u125 125),(R Z5332 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2390 126),Z6306,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3533,(R Z6949 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R Z7159 u44 44),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),Z5592,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2665 u123 123),(R Z6675 u44 44),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4104,Z7427,(R u71 Z319 71)⟩,⟨Z1089,(R (R Z5025 u107 107) u117 117),Z1089,Z1089⟩,⟨(R u38 Z1930 38),(R Z5794 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2952 121),(R Z6789 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4279 u90 90) u107 107),(R Z7586 u116 116),(R (R Z518 u12 12) u27 27)⟩,⟨(R u57 Z1242 57),(R Z5172 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2167,Z6098,Z2167,Z2167⟩,⟨Z3384,(R Z6870 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z686,Z4484,(R (R Z7766 u28 28) u116 116),Z686⟩,⟨(R u91 Z1580 91),(R Z5355 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3595,(R Z6988 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,Z7275,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4704,Z897,Z897⟩,⟨(R Z1813 u107 107),(R Z5639 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2741,Z6723,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z336 7),(R Z4142 u84 84),(R Z7491 u28 28),(R u7 Z336 7)⟩,⟨Z1113,(R Z5065 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z5839 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6808 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4306 u90 90),(R Z7623 u44 44),(R u76 Z584 76)⟩,⟨(R u91 Z1375 91),Z5228,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2279,Z6166,Z2279,Z2279⟩,⟨Z3443,Z6890,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z4560,Z7822,(R u7 Z710 7)⟩,⟨Z1614,(R Z5391 u90 90),Z1614,Z1614⟩,⟨(R Z2501 u128 128),(R Z6454 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3649,(R Z7025 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7069,(R u1 Z15 1)⟩,⟨Z774,(R Z4600 u107 107),Z774,Z774⟩,⟨(R u1 Z1666 1),Z5525,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,(R Z6558 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R Z7333 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z976,(R Z4933 u117 117),Z976,Z976⟩,⟨Z1845,Z5687,Z1845,Z1845⟩,⟨(R u120 Z2858 120),Z6753,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4199,(R Z7526 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5113 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u38 Z2045 38),Z5998,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6833,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z621,Z4400,Z7698,Z621⟩,⟨(R Z1472 u30 30),Z5290,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2334,Z6246,Z2334,Z2334⟩,⟨Z3503,(R Z6928 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R (R Z7133 u28 28) u44 44),(R u65 Z32 65)⟩,⟨Z800,Z4642,Z800,Z800⟩,⟨(R u38 Z1724 38),Z5564,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2634,Z6634,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z304 7),Z4072,Z7398,(R u7 Z304 7)⟩,⟨Z1051,Z4989,Z1051,Z1051⟩,⟨(R u38 Z1873 38),Z5766,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2938 57),Z6774,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4240 u117 117),(R Z7559 u116 116),(R Z461 u12 12)⟩,⟨(R Z1205 u56 56),(R Z5152 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6050,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩,⟨⟨Z653,Z4451,(R (R Z7746 u28 28) u116 116),Z653⟩,⟨(R u126 Z1536 126),(R Z5338 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2402,Z6322,Z2402,Z2402⟩,⟨Z3547,(R Z6957 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R Z7170 u116 116),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4678 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z5611,Z1767,Z1767⟩,⟨Z2674,(R (R Z6694 u44 44) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z4115,(R (R Z7451 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),Z5034,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1937 38),(R (R Z5803 u107 107) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4286 u90 90),(R (R Z7593 u28 28) u44 44),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5178 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z3390,(R Z6876 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z691,Z4491,(R (R Z7792 u44 44) u116 116),Z691⟩,⟨(R u91 Z1585 91),(R (R Z5359 u90 90) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6387 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3609,(R Z6996 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3840,(R (R Z7288 u44 44) u116 116),Z141⟩,⟨(R Z913 u84 84),(R Z4716 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5663 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2772,(R Z6727 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),(R Z4152 u84 84),(R Z7497 u44 44),(R u7 Z341 7)⟩,⟨Z1119,(R Z5071 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z5853 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6812,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4374,(R Z7633 u28 28),(R u76 Z588 76)⟩,⟨(R u91 Z1384 91),(R Z5243 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u76 Z2283 76),Z6182,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3449,Z6894,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),Z4567,(R Z7827 u44 44),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5397 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u128 128),(R Z6478 u44 44),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3656,Z7030,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7075,(R u65 Z19 65)⟩,⟨(R Z783 u12 12),(R (R Z4607 u107 107) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6570,Z2596,Z2596⟩⟩,⟨⟨(R u38 Z266 38),Z3935,Z7338,(R u38 Z266 38)⟩,⟨Z983,(R Z4946 u90 90),Z983,Z983⟩,⟨Z1851,Z5693,Z1851,Z1851⟩,⟨(R u127 Z2869 127),Z6759,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z404 1),Z4215,(R Z7530 u28 28),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),(R Z5122 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2064 120),(R Z6014 u44 44),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6838,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,(R Z4406 u117 117),(R Z7716 u116 116),Z629⟩,⟨Z1481,Z5298,Z1481,Z1481⟩,⟨(R Z2344 u125 125),Z6266,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,Z6934,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7147,(R u1 Z36 1)⟩,⟨Z804,Z4651,Z804,Z804⟩,⟨Z1741,Z5570,Z1741,Z1741⟩,⟨Z2652,Z6650,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),(R Z4086 u107 107),Z7404,(R u7 Z309 7)⟩,⟨(R Z1073 u117 117),Z4997,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1919 u102 102),Z5774,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2942 57),Z6781,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z473,(R Z4264 u90 90),(R Z7566 u116 116),Z473⟩,⟨(R u120 Z1212 120),(R (R Z5159 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2131 u107 107),Z6074,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,(R Z6861 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4456 u117 117),(R (R Z7752 u28 28) u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),(R Z5344 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2427 u63 63),Z6338,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3566,Z6966,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,Z7202,(R u65 Z70 65)⟩,⟨Z864,Z4687,Z864,Z864⟩,⟨Z1787,(R Z5619 u107 107),Z1787,Z1787⟩,⟨Z2681,(R Z6710 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),Z7469,(R u71 Z328 71)⟩,⟨Z1103,(R Z5043 u117 117),Z1103,Z1103⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5819 u117 117),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6800,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4291 u90 90),Z7599,(R u76 Z576 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5185 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨Z3418,(R Z6881 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z699,Z4496,(R Z7808 u44 44),Z699⟩,⟨(R u91 Z1590 91),(R (R Z5378 u90 90) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2484,Z6402,Z2484,Z2484⟩,⟨Z3615,Z7004,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z7295,Z164⟩,⟨Z924,(R Z4908 u84 84),Z924,Z924⟩,⟨Z1822,(R Z5668 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6733,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4166 u84 84),Z7506,(R u71 Z361 71)⟩,⟨Z1125,(R (R Z5081 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z5883,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z6816 u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4384,(R Z7641 u116 116),(R u76 Z592 76)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5253,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u76 Z2287 76),Z6198,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3455,Z6898,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z725 7),Z4572,(R Z7832 u116 116),(R u7 Z725 7)⟩,⟨Z1637,(R Z5403 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6502,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,(R Z7049 u44 44),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7080 u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4623,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),Z5549,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R Z6594 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z287,(R Z4050 u84 84),(R Z7357 u28 28),Z287⟩,⟨(R Z996 u28 28),(R Z4970 u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨(R u120 Z2920 120),Z6763,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R Z7542 u44 44),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2076 120),Z6026,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3319,(R Z6843 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z638,Z4415,(R (R Z7728 u44 44) u116 116),Z638⟩,⟨Z1490,(R Z5308 u117 117),Z1490,Z1490⟩,⟨(R u126 Z2377 126),(R Z6286 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3527,Z6940,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R Z7154 u44 44),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z4659 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z5579,Z1754,Z1754⟩,⟨(R (R Z2661 u116 116) u123 123),Z6662,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z4099,Z7416,(R u7 Z315 7)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R Z5784 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R Z4274 u90 90),(R Z7578 u28 28),Z484⟩,⟨(R u120 Z1224 120),(R Z5166 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6087 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩,⟨⟨Z679,Z4474,(R (R Z7759 u28 28) u44 44),Z679⟩,⟨(R Z1574 u27 27),(R (R Z5348 u90 90) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u127 Z2437 127),Z6358,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3589,(R Z6980 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,Z7267,(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,(R Z4696 u117 117),Z879,Z879⟩,⟨Z1791,(R Z5628 u117 117),Z1791,Z1791⟩,⟨(R Z2691 u56 56),Z6716,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4134 u84 84),(R Z7481 u116 116),(R u71 Z332 71)⟩,⟨Z1107,(R Z5052 u117 117),Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z5826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4296 u90 90),(R Z7616 u116 116),(R u76 Z580 76)⟩,⟨(R u91 Z1369 91),(R Z5203 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2208,Z6150,Z2208,Z2208⟩,⟨Z3427,Z6886,Z3427,Z3427⟩⟩,⟨⟨Z703,Z4506,(R Z7815 u116 116),Z703⟩,⟨(R u127 Z1595 127),(R (R Z5384 u90 90) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2491,Z6426,Z2491,Z2491⟩,⟨Z3620,Z7017,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3864,Z7301,(R u76 Z185 76)⟩,⟨(R Z942 u27 27),(R Z4916 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1830,(R Z5674 u107 107),Z1830,Z1830⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6741,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4172 u84 84),(R Z7510 u116 116),(R u71 Z365 71)⟩,⟨Z1129,(R (R Z5086 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5962,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),Z6822,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z596 76),Z4391,Z7668,(R u76 Z596 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5273 u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2310,Z6214,Z2310,Z2310⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z4583,(R Z7846 u116 116),(R u71 Z740 71)⟩,⟨Z1649,(R Z5410 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R Z6526 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7058 u28 28),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37963 ok37963)
