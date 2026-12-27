import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1138774) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 126456722931776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513254010252492816) (lf 1130514567211335702) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 7010501423015074758682) (lf 7986667575) (lf 7986667575))) (node (node (lf 614411) (lf 136348502523990) (lf 614411) (lf 614411)) (node (lf 135802505339063) (lf 9150449851752004452406) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354006204616) (lf 134701583302698) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 972867685371478052) (lf 3293455) (lf 3293455))) (node (node (lf 14228299922) (lf 136347495612440) (lf 14228299922) (lf 14228299922)) (node (lf 140200686117039) (lf 8043735284817523802176) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738600517712) (lf 9127198728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 6644097059) (lf 123156845821996) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 9371999957110039068772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992207901063921706) (lf 5682272796012252938260) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3375485))) (node (node (node (lf 1335435) (lf 15704580202) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 125358553464916) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632852) (lf 16443015204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 118758262374436) (lf 2056315) (lf 2056315))) (node (node (lf 81605370723245044590002182) (lf 1144037459983581280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136352328261814) (lf 1035927976699150390) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 134704670638128) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 972878685722574886) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 12885426216) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 1008916274136924232) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 828753600028393480) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 125905692565637) (lf 8633913990591875072044) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1103473177297993736) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892559) (lf 7969732111551181389844) (lf 1892559) (lf 1892559)) (lf 1105944))) (node (node (node (lf 10000343173) (lf 1053942377691824182) (lf 10000343173) (lf 10000343173)) (node (lf 1433771) (lf 136354072559706) (lf 1433771) (lf 1433771)) (node (lf 52232641372183) (lf 16443490398) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 655408) (lf 1810621) (lf 1810621))) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 7379562422871689527354) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 138001863278660) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 891817192172601406) (lf 3522861) (lf 3522861))) (node (node (lf 120409073868947) (lf 1035927976698888232) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 1053958868151484500) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 882780299124572168) (lf 15369789637) (lf 15369789637)) (lf 3391845)) (node (node (lf 127005875364007) (lf 8412724198492798189612) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 1103500665089097736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023669) (lf 828747003898052630) (lf 2023669) (lf 2023669)) (lf 1138728))) (node (node (node (lf 1368199) (lf 1008916276754251848) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 139654620758136) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 118760544075846) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 109956934729752) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244527) (lf 1144016568389910586) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 1103503968992739416) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 891820483728162884) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 128649974693928) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 1117015860944044118) (lf 14295802051) (lf 14295802051)) (node (lf 15503777959) (lf 104463000387596) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (node (lf 120959836651660) (lf 1130512368053829652) (lf 120959836651660) (lf 120959836651660)) (node (lf 991349) (lf 972878684648833046) (lf 991349) (lf 991349)) (lf 12214951990)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 59926672416811) (lf 116561655005256) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 16845586458) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 891813891624452122) (lf 17114783975) (lf 17114783975))) (node (node (lf 1663115) (lf 1026940568519524363) (lf 1663115) (lf 1663115)) (node (lf 100617327796375) (lf 8412616117599299239990) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 1130512369530224682) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293463) (lf 972878685588357156) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 1117015860944044056) (lf 1237015) (lf 1237015)) (node (lf 140200551866551) (lf 9371954901322555981888) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401323098192) (lf 111059801817096) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178833)) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 16845283376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442795) (lf 90169885884436) (lf 15772442795) (lf 15772442795)) (lf 3473789))) (node (node (node (lf 1597603) (lf 16643981323) (lf 1597603) (lf 1597603)) (node (lf 103365704237196) (lf 139652204838996) (lf 103365704237196) (lf 103365704237196)) (node (lf 117112149942421) (lf 2007088) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 108862791794726) (lf 1007675) (lf 1007675))) (node (node (lf 1433745) (lf 1144039658134208523) (lf 1433745) (lf 1433745)) (node (lf 16644571321) (lf 9371927874227233570870) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 138001998348358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 891803991053746214) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275853262868) (lf 14630469672) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115624304824) (lf 8412697192288196706376) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772442819) (lf 101164196954120) (lf 15772442819) (lf 15772442819)) (lf 3391835)) (node (node (lf 125355399856260) (lf 8043645201829859950636) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039078920) (lf 137997836484616) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772475599) (lf 7969741118750436147220) (lf 15772475599) (lf 15772475599)) (lf 9060401176))) (node (node (node (lf 11074117765) (lf 102263910219834) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 128657893703776) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777753) (lf 1103475378200330276) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141374) (lf 13557497930) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3288473609) (lf 15301640216) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 8412580091001303466042) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 138001997496390) (lf 1843421) (lf 1843421)) (node (lf 3309873) (lf 909834889216999492) (lf 3309873) (lf 3309873))) (node (node (lf 981886983751221386) (lf 954873077803057192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 972852292208951304) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 1035927981531652230) (lf 105565330604086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 1130525561388253192) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 12349259798) (lf 2056439) (lf 2056439)) (lf 136348770959400))) (node (node (node (lf 79790579942186610048679940) (lf 981901276328181844) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 134701314867238) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 14496235600) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 1117002666804314136) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956079) (lf 8634058113476532584506) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195679) (lf 81372987424776) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375425) (lf 8191327255104513048646) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 1026943867054456872) (lf 10671579287) (lf 10671579287)) (node (lf 15369576645) (lf 1144040757645852758) (lf 15369576645) (lf 15369576645)) (node (lf 2040039) (lf 9395896332) (lf 2040039) (lf 2040039)) (lf 3473779)) (node (node (lf 90068884532267569981440010) (lf 123157785346106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 972858891627593748) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7969885235038023893014) (lf 2007269) (lf 2007269)) (lf 12886007872)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 125357748158536) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 137999044444186) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929))) (node (node (lf 9887652990688889487364) (lf 1117012562409111563) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010591510958326464662) (lf 954863182332723254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 16845832240) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 891802891542118436) (lf 3522841) (lf 3522841))) (node (node (lf 84023517438318590189256710) (lf 819749693805658152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551833759) (lf 954873077937373256) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101296856) (lf 6125057697579801018376) (lf 15101296856) (lf 15101296856)) (lf 3375445)) (node (node (lf 15235080355) (lf 819749695953223724) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1103464381204840456) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 108861583835156) (lf 7315742765) (lf 7315742765)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 17046683659) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 15435874390) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 16845946950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 122056931524646) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 327704) (lf 1695883) (lf 1695883)) (node (lf 32439015923739) (lf 9371954895824997842998) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 138003608961118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457321) (lf 101166478655530) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 15704342568) (lf 1269787) (lf 1269787)) (node (lf 12953551032) (lf 9150593976835685220424) (lf 12953551032) (lf 12953551032)) (node (lf 59930162520133) (lf 855785093397463048) (lf 59930162520133) (lf 59930162520133)) (lf 3318163)) (node (node (lf 56627600613411) (lf 8633977040986658373676) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564270277) (lf 1130507969201946632) (lf 14564270277) (lf 14564270277)) (node (lf 1007735) (lf 891813891221798932) (lf 1007735) (lf 1007735)) (lf 126452897726488))) (node (node (node (lf 13221798021) (lf 1026922976333217803) (lf 13221798021) (lf 13221798021)) (node (lf 11215841098488869093392) (lf 128658162139236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603545) (lf 134702523777060) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114587327) (lf 108864402407486) (lf 17114587327) (lf 17114587327))) (node (node (lf 9731932296) (lf 17046683672) (lf 9731932296) (lf 9731932296)) (node (lf 9224218816401005428890) (lf 8265042167208377647162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 1130525565549002822) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424567) (lf 909835988728627270) (lf 3424567) (lf 3424567))) (node (node (lf 6241296397) (lf 1144024264971190312) (lf 6241296397) (lf 6241296397)) (node (lf 55530236715075) (lf 9371954912317672259668) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238163494748198) (lf 84671790792716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 1130507969470382092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056419) (lf 118757322850326) (lf 2056419) (lf 2056419)) (lf 11543863340))) (node (node (node (lf 900799099506311300) (lf 1117009265149542484) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307581975) (lf 9150422830154240180278) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1103490771497566246) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 1026937269984591896) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 8634103149472806371386) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479630) (lf 828743704423596040) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3506497)) (node (node (lf 14966579351) (lf 1144042956669141032) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 9150593986731289870426) (lf 15369543813) (lf 15369543813)) (node (lf 1876169) (lf 7231871351402665394188) (lf 1876169) (lf 1876169)) (lf 3408249)) (node (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1103473178237517846) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 12349292570) (lf 8121147495) (lf 8121147495)) (lf 13422878792)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 139651399532616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981901281160872082) (lf 1130512368456482842) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307144792) (lf 107763145932836) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 774698310208405636) (lf 1053965465221333003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651826838) (lf 9371900852629469298742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 138001997414448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 101166210220070) (lf 3391773) (lf 3391773))) (node (node (lf 86871553228934) (lf 1053936877918584872) (lf 86871553228934) (lf 86871553228934)) (node (lf 9371810785588751483038) (lf 8486457146985404858440) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806339) (lf 7305649318299359805448) (lf 6778806339) (lf 6778806339)) (lf 3490133)) (node (node (lf 1351717) (lf 8486322023603420708908) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 16442785800) (lf 48933703852103) (lf 48933703852103)) (node (lf 2089195) (lf 122055723565076) (lf 2089195) (lf 2089195)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 100064886964278) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 2056272) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 1507376) (lf 2056413) (lf 2056413))) (node (node (lf 1433759) (lf 12214255640) (lf 1433759) (lf 1433759)) (node (lf 11585104749883086422042) (lf 9150620988537844842550) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761947) (lf 1103500668712976446) (lf 761947) (lf 761947)) (node (lf 3244331) (lf 118759604551728) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 900819985864507432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 9371999941716876279880) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 101164197216264) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 8634031084182186917932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 1130512367248523272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 7969885233938512265236) (lf 811091) (lf 811091)) (lf 94560953106443))) (node (node (node (lf 319495) (lf 1053944576715079738) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1103490771363348516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 118760409858116) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 981884780365135896) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 9371900854828492554298) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 134704670638160) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 111063023091786) (lf 3391803) (lf 3391803))) (node (node (lf 156136825323532) (lf 1117009263874179112) (lf 156136825323532) (lf 156136825323532)) (node (lf 55531042021381) (lf 1053962166686400598) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892551) (lf 7453178237092054122508) (lf 1892551) (lf 1892551)) (lf 3441003)) (node (node (lf 1333091880732491784) (lf 128655075131446) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14765605060) (lf 1103472078591655956) (lf 14765605060) (lf 14765605060)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763)) (lf 1008900883859898412))) (node (node (node (lf 1138699) (lf 123154631229526) (lf 1138699) (lf 1138699)) (node (lf 11437512780695877238806) (lf 864791189785149494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 137999850012710) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 7969759141945038684196) (lf 3162383) (lf 3162383))) (node (node (lf 1677893637) (lf 119852807929880) (lf 1677893637) (lf 1677893637)) (node (lf 140200686117051) (lf 9372062984415078187066) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621381278) (lf 7969669054559328321544) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3162439)) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 9371972933313251541088) (lf 47833655337027) (lf 47833655337027)) (node (lf 1925227) (lf 972854491231944716) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 6862972516324592599178) (lf 12885606464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 137998776008726) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 111061009776666) (lf 8523800663) (lf 8523800663)) (lf 14227767307))))) (node (node (node (node (node (lf 286725) (lf 14630469639) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 137998776270870) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17114800375) (lf 828753601236353050) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155211) (lf 136347495612427) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 7822320307239519846454) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 138000118186026) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 855785095276511268) (lf 3162391) (lf 3162391))) (node (node (lf 116558232961156) (lf 139646433148952) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117023) (lf 9371900858127027437632) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 12349145096) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342663)) (node (node (lf 3422904355) (lf 125355869110316) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 9372063008604333998182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 82473304375316) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391869))) (node (node (node (lf 1597579) (lf 15704342539) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 126458065109076) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400518164) (lf 16845684774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040507) (lf 122056797306916) (lf 1040507) (lf 1040507))) (node (node (lf 1187979) (lf 1053967664244621323) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 134705073340464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 13422362664) (lf 48929945346069) (lf 48929945346069)) (node (lf 21475369022) (lf 1026930672914841672) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (lf 3473751)) (node (node (lf 94569074278532) (lf 9371783753541599313964) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 1130494775062216712) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089167) (lf 747678905225494548) (lf 2089167) (lf 2089167)) (lf 1138712))) (node (node (node (lf 11074084997) (lf 1144014369366392843) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 16846143582) (lf 65426780905495) (lf 65426780905495)) (node (lf 137455329837244) (lf 14496235568) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1140957193) (lf 704536) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 1103500669115629636) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 972881985465417790) (lf 3178801) (lf 3178801))) (node (node (lf 837756402512576650) (lf 1144014369366392872) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 1117009263874195540) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 7969876220142187741192) (lf 15369789605) (lf 15369789605)) (lf 3424613)) (node (node (lf 819750800901554310) (lf 8486529189186280128556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 972852294557827080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 90170020102166) (lf 2007267) (lf 2007267)) (lf 102263909990440))) (node (node (node (lf 1630343) (lf 1053952273028038728) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 7379535399074901999670) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 1103503965503078436) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 122059079008326) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 981894675969933336) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 8265123232001670463546) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451407) (lf 1130525566756962392) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211583) (lf 7969885260326791331908) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 136347495612456) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 1144037459110920278) (lf 15369543875) (lf 15369543875)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581)) (lf 3359091)) (node (node (lf 58827831894059) (lf 116560715481146) (lf 58827831894059) (lf 58827831894059)) (node (lf 14765555852) (lf 1130514567077117972) (lf 14765555852) (lf 14765555852)) (node (lf 958565) (lf 999900282413105174) (lf 958565) (lf 958565)) (lf 12483354682)))) (node (node (node (node (lf 548899) (lf 15033171975) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 13422477384) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 101165405175834) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155085) (lf 1026940571136852058) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 8486403093894271664182) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 1130514568553513002) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 7305793448880598712356) (lf 3326231) (lf 3326231))) (node (node (lf 47830433718291) (lf 1144037459110920216) (lf 47830433718291) (lf 47830433718291)) (node (lf 140200551866543) (lf 9371972915721065496640) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 9127460872) (lf 123710025212121) (lf 123710025212121)) (lf 3211601)) (node (node (lf 15235063971) (lf 139649520484396) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 138001863581764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772246187) (lf 12349243412) (lf 15772246187) (lf 15772246187)) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 14630469718) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237829) (lf 2056240) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 111061815083046) (lf 2089211) (lf 2089211))) (node (node (lf 1695889) (lf 1144039659006836836) (lf 1695889) (lf 1695889)) (node (lf 1531963) (lf 8412724203990356328502) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 138002266783818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 7969885243834116915238) (lf 3260711) (lf 3260711))) (node (node (lf 10330573011789929414664) (lf 15033172008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624304824) (lf 9150566955237920948296) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772442787) (lf 891787497708060680) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 134702523547656) (lf 13490512069) (lf 13490512069)) (node (lf 17114652879) (lf 7969759133148945661972) (lf 17114652879) (lf 17114652879)) (lf 119856096296984))) (node (node (node (lf 13221601413) (lf 981886982408585274) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 136354475212896) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 134701180649508) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902398014) (lf 1507408) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5435957257) (lf 15435874328) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 9150449853951027707962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810645) (lf 1103500669249847366) (lf 1810645) (lf 1810645)) (node (lf 3326257) (lf 107764488208452) (lf 3326257) (lf 3326257))) (node (node (lf 8043618172539877081226) (lf 109956934729768) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 9371927890719907987540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 8191327221019652587528) (lf 56631493189671) (lf 56631493189671)) (lf 3359079)) (node (node (lf 8486322024707295297670) (lf 109963377180726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246211) (lf 16845471756) (lf 15772246211) (lf 15772246211)) (node (lf 2023651) (lf 108861718052886) (lf 2023651) (lf 2023651)) (lf 11543085063))) (node (node (node (lf 79791760605864921497911300) (lf 1008922874092453972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837769598262853778) (lf 8264979114614571089974) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 137999849750566) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 122060286967896) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 1144024264971190296) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 9371927876426256826426) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 6051198663690790535176) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408193) (lf 999917870841004112) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 13490495621) (lf 1144050653250650198) (lf 13490495621) (lf 13490495621)) (node (lf 1892553) (lf 118756651761676) (lf 1892553) (lf 1892553)) (lf 3539315)) (node (node (lf 96218878664867) (lf 125356808634426) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 10067288086) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 972859988790345750) (lf 2007253) (lf 2007253)) (lf 12885426187)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 126457259802696) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 93469494558756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940485) (lf 1117012563684425818) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 134702925594672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7969885242734605287460) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 900814488306286632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084410014100092207262) (lf 8043735289215570313288) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 12013887651) (lf 8043600165833586163756) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1130485978969063432) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 111060607123476) (lf 7315693613) (lf 7315693613)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 17046790270) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 15704342614) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 16443326538) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007725) (lf 12349423658) (lf 1007725) (lf 1007725))) (node (node (lf 1302663) (lf 100059182333976) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909034) (lf 8486529194683838267446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1130512370872401982) (lf 1810525) (lf 1810525)) (node (lf 3522857) (lf 972870983906361386) (lf 3522857) (lf 3522857))) (node (node (lf 3959676955) (lf 16643981352) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 9371954905720602493000) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 882806691161735176) (lf 59930162274341) (lf 59930162274341)) (lf 3375457)) (node (node (lf 56628003282983) (lf 9371846803936382615596) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502109321) (lf 1103489669972656136) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 101165002522644) (lf 974947) (lf 974947)) (lf 136348502523928))) (node (node (node (lf 1105927) (lf 1026922978950807610) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348809) (lf 1103486373316771876) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443547838) (lf 111063425695806) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1204243) (lf 900819985864507416) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 8486403096093294919738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 138002265931850) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473719) (lf 108863999836230) (lf 3473719) (lf 3473719))) (node (node (lf 156136825372692) (lf 116554004594728) (lf 156136825372692) (lf 156136825372692)) (node (lf 55531042021443) (lf 8634103163766457532500) (lf 55531042021443) (lf 55531042021443)) (node (lf 1612353544697462822) (lf 6125012663782550487052) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3539303)) (node (node (lf 26940786647049) (lf 123157516910646) (lf 26940786647049) (lf 26940786647049)) (node (lf 13624713357) (lf 137998105182220) (lf 13624713357) (lf 13624713357)) (node (lf 2056403) (lf 122055857782806) (lf 2056403) (lf 2056403)) (lf 837764098019508268))) (node (node (node (lf 109960357789828) (lf 119855827861590) (lf 109960357789828) (lf 109960357789828)) (node (lf 65425170161703) (lf 9371783759039157452854) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 1130512369261789222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 7969741127546529169444) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 1053958868151468056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405495) (lf 9371972912422530613306) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 7969660047360073564168) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 14966841503) (lf 100067101294636) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 9371972930014716657754) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711983305) (lf 828755799320117260) (lf 16711983305) (lf 16711983305)) (lf 3424633)) (node (node (lf 129204227498147) (lf 139650460008506) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 1130494776001740822) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 104463939911706) (lf 8121147479) (lf 8121147479)) (lf 13422362635)))) (node (node (node (node (lf 1335431) (lf 15435874315) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786243596) (lf 14227783764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 108862657576996) (lf 16712130745) (lf 16712130745))) (node (node (lf 253969) (lf 1053965467436007520) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 981884780365398070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 138002265882672) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440925) (lf 891803990382477350) (lf 3440925) (lf 3440925))) (node (node (lf 100065692762246) (lf 1144008871808172072) (lf 100065692762246) (lf 100065692762246)) (node (lf 9371810785588483047582) (lf 8634031099575349706824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778806307) (lf 738665111048454152) (lf 6778806307) (lf 6778806307)) (lf 3539285)) (node (node (lf 55528357437477) (lf 8633895976193365557292) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 16845438984) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925327) (lf 6125057704176870785044) (lf 1925327) (lf 1925327)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 981884783653765174) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 14496473176) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056381) (lf 13153894448) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 12482723864) (lf 1695903) (lf 1695903)) (node (lf 105016045559963) (lf 9371981917422762115126) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321749) (lf 1130525565012131902) (lf 6510321749) (lf 6510321749)) (node (lf 3260715) (lf 972886377069330480) (lf 3260715) (lf 3260715))) (node (node (lf 102815008776339) (lf 954863182198259752) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1008922871206690900) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 972878683709308936) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3514795)) (node (node (lf 88859811120685952419553286) (lf 9371900847131911159852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1130514566271811592) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 972858889278717972) (lf 811059) (lf 811059)) (lf 94567328481320))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (node (lf 48934106505241) (lf 1130512369127571492) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227907) (lf 122058944790596) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 1026920777309929496) (lf 5570224147) (lf 5570224147)) (node (lf 105565801365676) (lf 981886979388653626) (lf 105565801365676) (lf 105565801365676)) (node (lf 53332690001951) (lf 118755510911056) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440955) (lf 118759604551760) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 1144030862041055272) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 1117012562409111638) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892519) (lf 90169349013516) (lf 1892519) (lf 1892519)) (lf 3457387)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 120959836651660) (lf 1130496974890811412) (lf 120959836651660) (lf 120959836651660)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691)) (lf 1116987274916986924))) (node (node (node (lf 106507) (lf 125351037157387) (lf 106507) (lf 106507)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 1103500667102363686) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 101166076002340) (lf 3211535) (lf 3211535))) (node (node (lf 5704458261) (lf 123151745466392) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372719) (lf 8043681241621995257920) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144036915530023070) (lf 828747002958528520) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211591)) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 9150621011627589025888) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 7453340366678639755276) (lf 59930564976683) (lf 59930564976683)) (lf 3539321)) (node (node (lf 8633859947400709554314) (lf 119859653066816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695943) (lf 138001058545686) (lf 1695943) (lf 1695943)) (node (lf 8523800631) (lf 10335420442) (lf 8523800631) (lf 8523800631)) (lf 14228217940))))) (node (node (node (node (node (lf 548869) (lf 14630838362) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1103500666028621846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 828755800259641370) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 139647305891926) (lf 1269899) (lf 1269899)) (node (lf 135802102669479) (lf 900819986804178998) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 1130507971483648042) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 1026943867054456856) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911309487) (lf 981890277923536960) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457348688) (lf 107761266884616) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457353)) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 137999045009434) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992207350703931434) (lf 7305586274501646270484) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3416479))) (node (node (node (lf 1335443) (lf 15704612970) (lf 1335443) (lf 1335443)) (node (lf 103365704237220) (lf 128657088397396) (lf 103365704237220) (lf 103365704237220)) (node (lf 119311307530437) (lf 16443064362) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 11140464678) (lf 1007723) (lf 1007723))) (node (node (lf 1187975) (lf 1053967666459263076) (lf 1187975) (lf 1187975)) (node (lf 16644513974) (lf 1144014369366655030) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 138003608223792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 882796791798988838) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346057) (lf 14227767336) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 1117002666804428872) (lf 21475369008) (lf 21475369008)) (node (lf 15369789603) (lf 747672310303211528) (lf 15369789603) (lf 15369789603)) (lf 3490135)) (node (node (lf 125355869642914) (lf 7379562415175108132908) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 1130496974085505032) (lf 48933703852041) (lf 48933703852041)) (node (lf 2089135) (lf 7231871355800711905300) (lf 2089135) (lf 2089135)) (lf 102258473893899))) (node (node (node (lf 13221568645) (lf 954865384912748602) (lf 13221568645) (lf 13221568645)) (node (lf 1433767) (lf 125359358771296) (lf 1433767) (lf 1433767)) (node (lf 103367511432038939215151174) (lf 1103473179177041956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 13154844740) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 14630469656) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 864793388808405050) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 1130514570432561222) (lf 1810651) (lf 1810651)) (node (lf 3211569) (lf 999903583229689918) (lf 3211569) (lf 3211569))) (node (node (lf 981871590588432522) (lf 900822184887795752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 8265123246295321624660) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 891787498379329544) (lf 15369543845) (lf 15369543845)) (lf 3457381)) (node (node (lf 1035923583015338118) (lf 9371972904725949218860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1130522262853320712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 91269531746326) (lf 2007251) (lf 2007251)) (lf 109960223064104))) (node (node (node (lf 1122313) (lf 1144024264971190279) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 7822257256844736544822) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1103475378334548006) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 13556645962) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 1008916274136809496) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 8412697184591615311930) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 76974940848136) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 972885277557784644) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 139646433148968) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1144039658134208598) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 108861046964236) (lf 16711999717) (lf 16711999717)) (lf 3391859)) (node (node (lf 90067113590792198824411146) (lf 12482953274) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 137998642053140) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 7969876227838769135638) (lf 958549) (lf 958549)) (lf 12482723851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 119860189937736) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 765696606900404250) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 999900282681540634) (lf 16577781943) (lf 16577781943))) (node (node (lf 3020038157) (lf 1053962166686400523) (lf 3020038157) (lf 3020038157)) (node (lf 135802505322663) (lf 8633977046484216512566) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905995) (lf 138000118448170) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424537) (lf 882795692287361060) (lf 3424537) (lf 3424537))) (node (node (lf 47832447000599) (lf 1144040757645852696) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551866527) (lf 9371999937318829768768) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709958095064) (lf 118756383326216) (lf 123709958095064) (lf 123709958095064)) (lf 3244369)) (node (node (lf 11476983971) (lf 7379517379178834346028) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 138002266234954) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1126029114627145898) (lf 104463537258516) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3539325))) (node (node (node (lf 872488965) (lf 17046683655) (lf 872488965) (lf 872488965)) (node (lf 103365704188044) (lf 15033172054) (lf 103365704188044) (lf 103365704188044)) (node (lf 121510599237781) (lf 2007224) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056427) (lf 11140726822) (lf 2056427) (lf 2056427))) (node (node (lf 1302667) (lf 1117021359777448042) (lf 1302667) (lf 1302667)) (node (lf 34638576115755) (lf 8486511180285328752694) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 134704671424600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 972868784883367974) (lf 3309863) (lf 3309863))) (node (node (lf 1261056275853262856) (lf 15301640232) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953567420) (lf 9371927884122838220872) (lf 12953567420) (lf 12953567420)) (node (lf 8634112179769926238370) (lf 74772159791112) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490139)) (node (node (lf 125355869642884) (lf 9371810775139363586092) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270279) (lf 138001058430984) (lf 14564270279) (lf 14564270279)) (node (lf 17114652847) (lf 972858889278455828) (lf 17114652847) (lf 17114652847)) (lf 123154362794008))) (node (node (node (lf 11074183301) (lf 981886982677020730) (lf 11074183301) (lf 11074183301)) (node (lf 35737416572945) (lf 139653010145376) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106603593) (lf 90168208261156) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783967) (lf 14497022040) (lf 17114783967) (lf 17114783967))) (node (node (lf 5436219409) (lf 15704342552) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 7822320309438543102010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 972886379418288198) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 972885284000301124) (lf 3359031) (lf 3359031))) (node (node (lf 1812111373) (lf 981894675969933352) (lf 1812111373) (lf 1812111373)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 1612353544697692230) (lf 5682272791614206427148) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3408231)) (node (node (lf 26940786663461) (lf 116560447045686) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772377291) (lf 1130494775330652172) (lf 15772377291) (lf 15772377291)) (node (lf 2023635) (lf 111060741341206) (lf 2023635) (lf 2023635)) (lf 11543830572))) (node (node (node (lf 79791760605869320014209030) (lf 1026937272601968724) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1499191) (lf 8412553067204515938358) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 1103486373450989606) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 6272640672762163413028) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 116554004594712) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 8412724206189379584058) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699612367) (lf 6124985639985762959368) (lf 140202699612367) (lf 140202699612367)) (lf 3440961)) (node (node (lf 14966579355) (lf 1117018059967332392) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 8412724223781565628506) (lf 15369674949) (lf 15369674949)) (node (lf 16711999689) (lf 828752500785184780) (lf 16711999689) (lf 16711999689)) (lf 3252619)) (node (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 16845553686) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543)) (lf 12886040640)))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 128656283091016) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 11006246948) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11611021453) (lf 1144034161448697946) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925142) (lf 8486457137089800208438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 138001460478000) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244315) (lf 972867685371740196) (lf 3244315) (lf 3244315))) (node (node (lf 100615985488019) (lf 94563771711528) (lf 100615985488019) (lf 100615985488019)) (node (lf 9371810785588751548590) (lf 8265096218100487585864) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6913040483) (lf 828752500516749320) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 15235113123) (lf 8264961094718503436332) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1103466580228128776) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639370194860933164) (lf 9932767252) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 837769595577647158) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 16643981398) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 16845979722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 108863060230186) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 109955994943512) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909018) (lf 8634103147273783115830) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1130514569895690302) (lf 6510321755) (lf 6510321755)) (node (lf 3162411) (lf 909828291207708714) (lf 3162411) (lf 3162411))) (node (node (lf 3959644179) (lf 17046683688) (lf 3959644179) (lf 3959644179)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 891813890416492552) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408225)) (node (node (lf 56628540153895) (lf 8265096202707324796972) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 1130511267736879112) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 972878684514615316) (lf 974899) (lf 974899)) (lf 136347495104523))) (node (node (node (lf 73735) (lf 1035930178205564986) (lf 73735) (lf 73735)) (node (lf 11215908654132681310224) (lf 139653278580836) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769431) (lf 1130507971080994852) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 954863182198259736) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 9150485882748046737466) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034719) (lf 1103500669518282826) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522871) (lf 972886383511928902) (lf 3522871) (lf 3522871))) (node (node (lf 156136825372684) (lf 1008922871206674472) (lf 156136825372684) (lf 156136825372684)) (node (lf 55531042054213) (lf 9371999948313946046548) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 828747003226963980) (lf 1892579) (lf 1892579)) (lf 3359083)) (node (node (lf 1333091880732508196) (lf 125356540198966) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14832722061) (lf 9933119508) (lf 14832722061) (lf 14832722061)) (node (lf 2056371) (lf 6272631657866327261206) (lf 2056371) (lf 2056371)) (lf 94567328825388))) (node (node (node (lf 109960827576454) (lf 119856096297046) (lf 109960827576454) (lf 109960827576454)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1130514568285077542) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 828755800930730020) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 1117009263874179096) (lf 1220629) (lf 1220629)) (node (lf 106115691405487) (lf 9150639005135377612858) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479582) (lf 5682272789415183171592) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 102266124582956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 9372063002007264231514) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040009) (lf 7969759128750899150860) (lf 2040009) (lf 2040009)) (lf 3449251)) (node (node (lf 129205167038635) (lf 109964048269376) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1130496975025029142) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 107762474844186) (lf 8121147447) (lf 8121147447)) (lf 13422911560)))) (node (node (node (node (lf 1597575) (lf 15436177510) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 119860995244116) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972254741) (lf 137999044706330) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 111061680865316) (lf 16711884985) (lf 16711884985))) (node (node (lf 385055) (lf 1117015860944044043) (lf 385055) (lf 385055)) (node (lf 136902151184567) (lf 1008906378532274230) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825607806998102042) (lf 16442327088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473693) (lf 972868784883105830) (lf 3473693) (lf 3473693))) (node (node (lf 100066162565254) (lf 12214255656) (lf 100066162565254) (lf 100066162565254)) (node (lf 9371806279240076607646) (lf 9150539933640156676168) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7181492323) (lf 7969732104954111623176) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 88255274378863047984037892) (lf 837764094462738476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 1103472077786349576) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925295) (lf 738671705970737172) (lf 1925295) (lf 1925295)) (lf 1105931))) (node (node (node (lf 4630814725) (lf 1008906381418037302) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 16443441240) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 13288128560) (lf 2007261) (lf 2007261))) (node (node (lf 1695919) (lf 12885426200) (lf 1695919) (lf 1695919)) (node (lf 103916399648939) (lf 9371999931821271629878) (lf 103916399648939) (lf 103916399648939)) (node (lf 794717) (lf 1130512371275055172) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 118753162035248) (lf 3391789) (lf 3391789))) (node (node (lf 120407194820755) (lf 100061329932328) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 1026937269984608340) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 1026915279752052780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 134699301863432) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 6051225692985136201750) (lf 679987) (lf 679987)) (lf 1105960))) (node (node (node (lf 1122439) (lf 1144016569262653498) (lf 1122439) (lf 1122439)) (node (lf 3959840803) (lf 136355146301546) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882073) (lf 134701180911652) (lf 66526426882073) (lf 66526426882073)) (node (lf 3252619) (lf 111063962566726) (lf 3252619) (lf 3252619))) (node (node (lf 3422773267) (lf 1116992771199516696) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 1008908577555529786) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 134705073340496) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473723) (lf 122058139484240) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 123151745466408) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 1026943867054456918) (lf 13490495683) (lf 13490495683)) (node (lf 15504007335) (lf 9395634188) (lf 15504007335) (lf 15504007335)) (lf 3309933)) (node (node (lf 32438747504683) (lf 139650191573046) (lf 32438747504683) (lf 32438747504683)) (node (lf 13557596300) (lf 134702523645972) (lf 13557596300) (lf 13557596300)) (node (lf 9224480056518695862450) (lf 828755799991205910) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12214919222))) (node (node (node (lf 221195) (lf 125353654517846) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 1103503965637296166) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244303) (lf 891802890870849572) (lf 3244303) (lf 3244303))) (node (node (lf 10000416900) (lf 125351037157400) (lf 10000416900) (lf 10000416900)) (node (lf 106115691372703) (lf 9371846814931498893376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 9372063005305799114848) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 7969885229540465754124) (lf 58830516477995) (lf 58830516477995)) (lf 3187075)) (node (node (lf 8633913991695816810634) (lf 123158187999296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1827023) (lf 1130507970141470742) (lf 1827023) (lf 1827023)) (node (lf 7986798679) (lf 118757591285786) (lf 7986798679) (lf 7986798679)) (lf 1106006))))) (node (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 882806692369694746) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 1008926172627337306) (lf 1400971) (lf 1400971)) (node (lf 135802102669463) (lf 8043681236124437119030) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1130511270018580522) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 101166076264484) (lf 3277079) (lf 3277079))) (node (node (lf 14228299908) (lf 1053965465221333016) (lf 14228299908) (lf 14228299908)) (node (lf 105015911309471) (lf 1144019866924793920) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 108860778528776) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)) (node (node (lf 11476967587) (lf 128654404042796) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 137999716098084) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15772442827) (lf 7969669061156398088212) (lf 15772442827) (lf 15772442827)) (lf 3441021))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 95119165653132) (lf 136353669906516) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307530389) (lf 16845717546) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 12349390886) (lf 1007707) (lf 1007707))) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 8412697182392592056374) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 134702926594110) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7969876236634862157862) (lf 3211559) (lf 3211559))) (node (node (lf 48929945329673) (lf 704552) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421881) (lf 1144024264971305032) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 7969741112153366380552) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 864785692227010604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 134699301601288) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 17114685671) (lf 747678907372978196) (lf 17114685671) (lf 17114685671)) (lf 109960223064088))) (node (node (node (lf 10000375941) (lf 102260353220619) (lf 10000375941) (lf 10000375941)) (node (lf 1564847) (lf 126458870415456) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151126) (lf 1130494776941264932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884832141406) (lf 13289062470) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 5435957261) (lf 15033171992) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 8265006138411358617658) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 134703462613062) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 891820490707484740) (lf 3244337) (lf 3244337))) (node (node (lf 981886983952621706) (lf 981886979388424232) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 7969885227341442498568) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506533)) (node (node (lf 1035927981061849222) (lf 102266795671606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 1103503963624030216) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 93468555034646) (lf 2007219) (lf 2007219)) (lf 123154362794024))) (node (node (node (lf 40134926082057) (lf 116557561380948) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550824099) (lf 837769592020877366) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 1130496976098770982) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 122059347443786) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 1026930672914726936) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 8486484160886587736122) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 7969624018563054534664) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 972886377069412422) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 1053962166686400552) (lf 6375858207) (lf 6375858207)) (node (lf 14295834821) (lf 1117019159478976598) (lf 14295834821) (lf 14295834821)) (node (lf 15504023753) (lf 111060070252556) (lf 15504023753) (lf 15504023753)) (lf 3424627)) (node (node (lf 90068884478223274941366282) (lf 119859250413626) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1103500665894404116) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 891795194960723990) (lf 2040053) (lf 2040053)) (lf 12483387450)))) (node (node (node (node (lf 1106053) (lf 15033171979) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 123158724870216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1130496975293464602) (lf 14698586323) (lf 14698586323)) (node (lf 1144050661371723958) (lf 7969885237237047148570) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3020005381) (lf 1053962168901124186) (lf 3020005381) (lf 3020005381)) (node (lf 135801968320663) (lf 9371846809433940754486) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 1130525563669954602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 7969876235535350530084) (lf 3490073) (lf 3490073))) (node (node (lf 84022336846697872777953286) (lf 11543085096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 9372062987713613070400) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101313244) (lf 122054918258696) (lf 15101313244) (lf 15101313244)) (lf 3342673)) (node (node (lf 12013854883) (lf 7822239236948668891180) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1130484879457419272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742821) (lf 107762072190996) (lf 7315742821) (lf 7315742821)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 17046757502) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 15301640278) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 16845881406) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 118758396592166) (lf 2056411) (lf 2056411))) (node (node (lf 1433739) (lf 1144042956669141003) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 138003206307928) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408169) (lf 8191327237512327004198) (lf 3408169) (lf 3408169))) (node (node (lf 1261056275853246472) (lf 15435874344) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953567416) (lf 8634085142770878251080) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 972852292208689160) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1103486371437723656) (lf 13490512009) (lf 13490512009)) (node (lf 1144042963649282222) (lf 882806691967041556) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 123154631229464))) (node (node (node (lf 13221666949) (lf 1008908580441292858) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 126459138850916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 137999715532836) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783935) (lf 14899675230) (lf 17114783935) (lf 17114783935))) (node (node (lf 9731940489) (lf 16643981336) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 8043681238323460374586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1103503967784779846) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 999906881764573252) (lf 3408183) (lf 3408183))) (node (node (lf 6241345557) (lf 1008916274136809512) (lf 6241345557) (lf 6241345557)) (node (lf 46734143692867) (lf 9150593983432754987092) (lf 46734143692867) (lf 46734143692867)) (node (lf 1612353544697692198) (lf 82472767504396) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3424615)) (node (node (lf 22542605918217) (lf 12214517814) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768067) (lf 1130496974353940492) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 10066984982) (lf 2023603) (lf 2023603)) (lf 11543085067))) (node (node (node (lf 79174032212100) (lf 1053958870366240852) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307680295) (lf 8633913996089433210934) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 1130507971215212582) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1008922871206674456) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 9371954898024021098554) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 666607514862911496) (lf 140202699612319) (lf 140202699612319)) (lf 3473729)) (node (node (lf 12819095703) (lf 1117021358502264872) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 8634085152666482901082) (lf 14295801989) (lf 14295801989)) (node (lf 2040037) (lf 7969732107153134878732) (lf 2040037) (lf 2040037)) (lf 3375481)) (node (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 1103472078725873686) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 90170288537626) (lf 8523817079) (lf 8523817079)) (lf 13422362631)))) (node (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 136352864600136) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 12349374500) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11610988677) (lf 1026943869671735392) (lf 11610988677) (lf 11610988677)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 134703462531120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 8191327236412815376420) (lf 3375389) (lf 3375389))) (node (node (lf 819742003734659206) (lf 981879282806915112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9371810785588751548574) (lf 8412670170690432434248) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7181475939) (lf 7231862342004387381256) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 8412535047308448284716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1130488177992351752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 118757188632596) (lf 1925351) (lf 1925351)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 954863185889493046) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 17046683734) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 2007120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711434936395595868) (lf 111062083518506) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695879) (lf 11543085080) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957843482) (lf 9371972910223507357750) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 138001460625470) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 104465953177648) (lf 3195179) (lf 3195179))) (node (node (lf 6107389979) (lf 837769590141796392) (lf 6107389979) (lf 6107389979)) (node (lf 5033746499) (lf 9371981927318366765128) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 909828288926007304) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440993)) (node (node (lf 88858040197222780681601030) (lf 8412670155297269645356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 1103490769484300296) (lf 14564270217) (lf 14564270217)) (node (lf 1007715) (lf 7969849205141493235732) (lf 1007715) (lf 1007715)) (lf 139647305891864))) (node (node (node (lf 188423) (lf 1053944574500093963) (lf 188423) (lf 188423)) (node (lf 11215908654132547092496) (lf 128658296356966) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53332287348761) (lf 1103489671851704356) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 13153992772) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 100061329932312) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 9371846811632964010042) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1130525565817438282) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359035) (lf 999907981276201030) (lf 3359035) (lf 3359035))) (node (node (lf 1279072873453092876) (lf 1035944469373550632) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 46734143692805) (lf 1026940568519524438) (lf 46734143692805) (lf 46734143692805)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655)) (lf 3391851)) (node (node (lf 1333088032240467976) (lf 126456051843126) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832672909) (lf 16845537300) (lf 14832672909) (lf 14832672909)) (node (lf 1859795) (lf 828752501456273430) (lf 1859795) (lf 1859795)) (lf 981879286095626284))) (node (node (node (lf 109960827576452) (lf 123154362794070) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512784544503578646) (lf 7822284278442500816950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 134701315129382) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 7010528450110397169700) (lf 3244301) (lf 3244301))) (node (node (lf 1677893651) (lf 1144030862041055256) (lf 1677893651) (lf 1677893651)) (node (lf 106115691405471) (lf 9371999934020294885434) (lf 106115691405471) (lf 106115691405471)) (node (lf 9371954918371161129118) (lf 82472499068936) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)) (node (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8634103170363527299168) (lf 1630279) (lf 1630279)) (node (lf 136354878750920) (lf 101164465389580) (lf 136354878750920) (lf 136354878750920)) (lf 3473785)) (node (node (lf 129205167022243) (lf 116561118134336) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695947) (lf 134700241125398) (lf 1695947) (lf 1695947)) (node (lf 8523800679) (lf 108861986488346) (lf 8523800679) (lf 8523800679)) (lf 14228185172)))) (node (node (node (node (lf 1204363) (lf 15704342535) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 1130525562596212762) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521802424) (lf 11006509092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 12886417590) (lf 1026920777310191670) (lf 12886417590) (lf 12886417590)) (node (lf 122610379350171) (lf 16844980272) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077))) (node (node (lf 819742003734659206) (lf 12482723880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 981894675970048072) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 125905692565667) (lf 8264979109117012951084) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 1130493675550572552) (lf 48933703852101) (lf 48933703852101)) (node (lf 2089191) (lf 828752501322055700) (lf 2089191) (lf 2089191)) (lf 119856096296967))) (node (node (node (lf 9463472261) (lf 1026920779927552054) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 16846094424) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007229) (lf 13556596784) (lf 2007229) (lf 2007229))) (node (node (lf 7600842271574581133446) (lf 13422362648) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916399648923) (lf 9372062982216054931510) (lf 103916399648923) (lf 103916399648923)) (node (lf 761941) (lf 134703328395332) (lf 761941) (lf 761941)) (node (lf 3457325) (lf 882809992917844030) (lf 3457325) (lf 3457325))) (node (node (lf 120409073901723) (lf 1008906378532012072) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235326147) (lf 1035944469373567060) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382180388) (lf 7305793433487435923464) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375461)) (node (node (lf 127005875298467) (lf 8265123224305089069100) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 137997836746760) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 6125012669280108625942) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 327691))) (node (node (node (lf 1237127) (lf 109960223178824) (lf 1237127) (lf 1237127)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 137999715794980) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 13288210502) (lf 3318163) (lf 3318163))) (node (node (lf 5570256915) (lf 954873077803057176) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244535) (lf 1026922976333447226) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 138003608223824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506491) (lf 999917876880851032) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 125351037157416) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1053965465221333078) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577781927) (lf 12349177868) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 32438613270563) (lf 105565599039546) (lf 32438613270563) (lf 32438613270563)) (node (lf 14765605004) (lf 1103489670777962516) (lf 14765605004) (lf 14765605004)) (node (lf 2007157) (lf 972859988790083606) (lf 2007157) (lf 2007157)) (lf 12214255627))) (node (node (node (lf 352267) (lf 128652189450326) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 8633941017687197483062) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 1130525563401519142) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260687) (lf 90165322580004) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 128649974693912) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 954868679890862144) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018385) (lf 91268592222216) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 3422871587) (lf 119858310889516) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 9150639028225121796196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992207901063921738) (lf 972854491232206860) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3219847)) (node (node (lf 8633913990596238000266) (lf 125357211287616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396644407632502259728) (lf 1130512368188047382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 6125057707475405668378) (lf 7986798647) (lf 7986798647)) (lf 704523))))))
set_option maxRecDepth 524288 in
private def p29020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec0ad816b02de05cc2d78fc306623f8c2b0831504da26b46548cb1122a0fc4124824d17f6304c22080d91f4126b6317862b135a26a44d384e119612e7e118823318cd246e1fe84f68e03015c6478c891fb205947df40738e0201cc13e8c2280e71c044878073048e24647fc81ad1f8618bc315862d0c620c5418e831f017605cc2d7855b17e6319c5e68c7f00ae08c47e483f107de3ffa48cc62b0c6205bc13f831c80e7091c315863102d63ea418e8025002609f40398ba30346074c623465f819e197a48bc0a7015a246a380c701048e2f2c039c05d0c5618b40378073015615ac2d74701a02206b4362870100263ea47e189168e0306b43808fa91f861b148088917984e19740e88b9a8f7318ac3168fd30b5d1976123823300b218ac316817d0cba0f942d785491e6a3f92380c2470d8a404411981af00b206b4317862b0c5a009400f80270f7202ec2d783d10a9205ac7e181a3173e309c317862d122e24647c983bd0e011ee6013801f004a091c3629011046606bc02c81ad0c5e18ac316863106320c7c0d18b9f122e24643dc8f9507ca0ef42d783d10a921c046455011848e18bc315863102b60c7413f81471ff33fe45f6500f8efa1ad2806c62f0c5a322c79c8c88a017021c11f86310c5a07f4100820302ee19727e5cfcb1f3140263b686a8a00f2fd45ed8ba50242043a5cfc1cd03a22e7a5e5c013007e01047d48bcb17ae0534604500582de09fc80050038eda19b2800c05f02393fd602c81d11fe92f3606080c9174601745e64fff98ea3ce46394fa180ae02847e68112979b03240628ba31f422f327fec7910dad3fee05d831c8d8b03245cd46758d8a19d27fcc15d18113fde35b86c58d8a09427fac02f00d13fce3bf86749f273e4c1284ff184da3e62786c5bf0c6e3c343b146678cce192a7f7c5e10cce3dea7e2ccc91f8a337a7f6c5371f4716fc7d1873e9fc31dfc35b4fcb9f961aa27e2c3f91fc11c0663a8bbb1fca032479a46738cf21df4339465f810600fc04c46578d4a1ab432b865f0cd21c047e24feb8cfa02827e2cfc500d53fa63b686fc9fcf05dc1004fe582fa06e27f1c63b0c6218ac2ea85c9052e0cc418a4385866e11041c24fe18c5e18ac27d4fdf804a08027eec0590c6218b40db8f9902ee320c11f82009f2f02147cb4fdb9e7233427ecc0d301b23ea46074fd798323ce460d4fd580d200040874fd387ca3f22362c77f0d893f46020806e9f9f1db43424fcd8d0a3f2e3b6867c9f93028434082530d93197c3644fc782ba05846034fc5800a0e027e1c07d00fe303a7e0c08312351a0e3be86829f7f11040894fbd84da0c7c7dd465d84660164318862b01423e5433e831f0cba0c54354826d036d3eee1278f33036d3ee63be86a49f6f18ec318862d045208b4043823f1f6b061c1004fb387ea13ea7d8c77d0df13ebe1f4805b02c2028433c867d0cae197438486fd07fe133c1bf4fad8efe19ea7d5c0cf00dd3ea60b58f849f4f012404c46ab8ebe1aaa7d2c10f00d21a0c3be86689f471e443b141ad8c6218b404381ac9e4702247914fa1807e01ba7cfc7930eaf1e143ab4f9d8d5a028432f86809f2f18c43178f96835b08fc0fe41a5834a00540d64f9b8c6218bc0a3c085028d0ece1d98f909f3305f40db4f9781d2052a7cac24f1f270284361877d0cf1246e0238098922b246c48b84e112293e4602e80729f1f0184121818503893e3619883189f17018c19c838a9f13005c01481a29f0f1924333c78f0cce1e063c086369f0b18c43178eff810a052a18bc5ef1dfd0c5618b80b906293e0e05d83188dab17ac1b384cb0861199633286d48323063c0c885dc8c2f108438c86170cc7198c3bc4f818bd6190a7bfc34d07c53df62f886129ef717bc7b14f798cae1c242004f778bfa0df42224f75897a140a7b9c17306323dc605e84f89edf181c2f3829d0c3d3db62258f649ed717ec3254f698cce1ba419146cd8f221b327b3c7130f0a1cd27b2c4bb0a053d8e311864a9ec3131432147678ece16fa38ac7750e291c9e39387910d2d1a3e331868e9ebf116c6a34f5d80ce34d27adc7910e4d198633086d104ed3d662228f578e221c763c8871c9eab18c416682cf04ce07ea7a9c5dd1ea30094013852c9e9f065412081fa9e9b180422b810d088d3d2e11e81fa9e93132c1b683d89e8f13141e683d89e8b1dcc3ba87369e8717942268409083d3d060c481871e5d3cfe0c3821d03f13cf617c82cc9e77039407e4f3981120fcc1a083d09e6f03f401281a89e6b0944799c6a51e631df436142d18c620b5c1684f2f8c620b42796c0a7015613ca795c62b1e530b64321438780c60e1a793c6370e861dd43c3418b8312062c2ee4f2580c60fcc1c34f2387ea0f42790c3fd017d3c7e07384189e3b13241ef4f1b80ba01ba78cc4c907c53c5e2f386030c3d3c56315862d0c622bda789c05d076a01c227acbbb09222f22278c4f5017613c2788c63706421e0c3c286ea9e1f17d423786169e1b1e443c04f0b848207f2784c5e10c2a14dc783c7710e831e143a04f058ba61714781c4c90c853c0625a84969dff18543248efd8ede3bee3c8878e9df317842f9845d0c2d3bde07881449deb17842fa86169de71044209802a9de318a412d82df0565072e0c6823d03953bbe25a8627099e103424a4eed836a0752309c5e10c25) (ReplayFast.packedGroup 6 0xfdc1e883331862308c61c4cd78922058403e80550c5618b466980cb07d6028433c867d0efa1db438486fd19ae16bc2a483830ab233121c1c3eb019601541cd8405099e0e0a66bc07d0922334c065816100aa0fac050867d0eda1bf433d877f0d6e017c0588cab81560fec662839b19ae32ac0f24cd780aa05dc005817d0702409463a4cab8c72080c62d809900960f6262dc63907bd30be2488c35184e2fb65f6900c80e729cc62d8c99040a01ca615ccb5048e24646554c278c62021c3168241040200a431783f707a12fb6248862f0c5a18c461a808907ee0f44014833317da308c64682410401308e03e80cb07363eba5f6c62d0c6208bc11a820119052f4633e900300d52af68148c8c9553301c2488c0094e718bc3168cb319763ce42488cb4928718bc315863115d62b84248893788823002421c26d03851b16315862d207d0efe11c82af0012002c09c83bf03d11a262208fa082b73e940ad44df8cf202821c2d049046a32120adcc230d12310c1c2815b18110ef6317862d07de0fc47eb415ba06e0ef405d80b90c5618b42d7854902b60154317807d09be410c35583ef07e2411226fc0b9015a18b4318817702fa137a35ac55919310ef61de816f184608ec61746ad9fb6335a139c27304de3c321dec3bd17d91aae7ce81b88d130ef40b88bec837717540dd467f840a2f447d38c548bab3ccc12a43bd877a308c81b85d5017602e405680550c5618b43188c2b019216bc2a482550d8e1db435481b91fca3f5226fc201184d0ef61c283bd0cfe137c604467f82e630ba26fcc23206e04241de8c43063e308c26f867f0d1208cc81e46898d8a01f40ad80bb01720154315862d196e032c1f580a10cfa1db4354903b03711a1e3c286818eca16fa33fc6c501b201f40ad80550c5e18b433f81b70d5a1cc43408689022611046598f39196a0fbc05080cb196d19fe1198c9489bf308c3158631062a09b426f85d5846630aa26fc05501b2137c61a83ef00fa056c7f386ad0e621a0482180a089bf056c05d80b9015a18bc31686311e720f446188029088208040898c270d0e08dc3558f98877b308c08483850baa172416e827105362aa435a84df18120ef433f862b0c62250c17289368cff074465243bd84e208ec03e83bd186230e40ad80550c5e18ac065839b07d2028433c877d09e21c2427e8404877b01f40ad80550c5e18ac3168f39186a13c41de84fd1872032c05086790cfa1df43b687090d0a1aa41ff902100ce3f9a26fc271155208ec3188a7309be0b947df44df870a056c05c80ad00aa18ac421904709be4044050867d0eda1aa433f8abca08f18ac5525011870a4042539caa9026e18ac3188a731f7f13845334f698c5e18ac3188aa905be0b9c5754bcb80aa073c018806894df0abc178475f817602e4315862d0ad216ba37fd0030d8d1b1605c80ad0c5a18c40bb817d14dd19fe1c281d118210e1636280bb017218ac3169029208e19fc1c283eb07e216bc2b08cc88cff01fc6134385a052309c5e68bcb2086411c7df8f6902d6056c05d80b9016602b402a862f0c5a18c40a48025004e034c1e8810f0d0e1d7c33f86ff014208e40e28cb50a9215841c28cb2a09308e41188c94a08f05b4621503f8ac216ba7dfcfbf0d8b1b146114fbf84da02e405980ad0c5e18c47df81c2a04b15240e24fa5817602e4315862d135b156c2d746c5979a2fb403289ad0d8a30aa4d6d037207e2f340ad80ad0c5e18c4823823b1f4a40944d64fe7817202b431686311f3206dc7eacfe7184d3e9602a8fd50e621ab40db800700063e927eac0550cde1a247ea504782d630ba554c62f0c5618c455482e514d1411661a8f3918611b963af86e4a087032c61c503fa07e3da2820c0a10cf21df43618254a07f05ac1388c2ea07b32541388bf8a07715242d74fad801a02847d68658989f18b43188c4f19063ed60438fb4a073308c81bc1d11855046e02f811aa06b017c0b88118a06706940d49031830e08a2381c6e70e0519ce33980a0a05f012410f8187034540b633d80a0a057320c1578c94a053021c5eb50279ffe0c92812c12117d93efe0128148987f3efc61f50238c220a92810c0d9021d407e25a840d099e125a80ec4cf16f1406e03f81e483ab3cc40ea86b10eed3cc62f08f309ff3092c1924fd1810a18bc3188fd097af18b43188ff8935b26b45eb50198f261b663c286d8a02f302431688cd179a2f2e5f6812117962f5a80ac61d0551404e02680fca023032c60e4fff8ee61bb27fcc18d047a08027f1c8cd01f628927ecc6151fa718dc3b887850f051ac63b086b09fa3004c0a44fbf97da04945cd4fa9814e02cc7e84f9780be3e36070811a9ed32f345f646178bc2102c23484b70c2d198e33187189e6b3d142814f318bde185278ac7930e531e143944b0d89c228ca36bcf690dad1dce3ba877294ff1a0405047138f0a1c4a537c20119091ad618f862d0c6229fc5378f14849f1ad4798824e957b016431686311f3206dc7f38c0e94ff18ac3168a7f05be0bbc5864a7f8c5618b455e82e514fd29be1738a6e97f73e6417382548c9717e426c864a97e705ac18e4bcd82d23e5a5e5c0850c5e18c44d6c0e30291245612d82ef05691e3e3c8878f1ef513d627a8b9680e7245431582470c6201cc31d8f8c922b091c03981ad0c7618bc315862d0c62)) (q (ReplayFast.packedGroup 6 0x3ce41fd8bd119361b14641902b18d62fb40be8ae915d630bc050857d15ce19ec2fb877f0a9a1a4c3a681390f0a037c06e8680800b00241cd80730c5e1884315862d000a0b7412385af0ad6158c2b48b2d16522cac2f18316800b0024016815b0c5e18ac6608004805b18ac31689ac800b00241cd807d02b60154315862d005a412405086790cf619f43be877f0eda19a434986fd0d5208bc00082af18de074465a8f9900d601b42a4826d000a16bc1bf80b5021a04745fe400180e601f402a8139000240e4035422f80fa015482480a10cf61dfc34981db00e6056c31786312056212c09c80d301b23e82016c02d045e2fb41198c6e845f00b4004839b00fa0154315862d0142078c613824120760e0a0f1c07d00aa028433e876d0d5219ec3bf86930cf21df4361866900e6319c64281d100d600040018139036e0b7c12a402d992a320c6138f9c801300b405e815b0c5618c41fe8009188630e47e3400987ee0ff40169029017a0e6c039815b00aa18bc315862d0c6208bc18c831d063e09b413e828b04ae002411883c516b2078c56d4009873601f402a80a10cfa1db437e868500120f146588273126d0f16652844117f1095e1bb8c8f19162fd419b870108821a2c381837e845f0e6c03e8055179e0fdc016902900e601f402a8c851906322c11a8caa805b02f40ad80550c5618c41fe802d013a05846218c7f194a0c6418e81d1063e09b412b822f191d095e05e80b10c5a18c410081fd02ee080c7dd402d87fa02f403e815b00aa18ac318802d063a09b412b8c7f194a074411980a11f96315212bc25703b60f145cf85d5846e31aa1e2c25702b618ac05e8631005a0c741368319063e0fdc1cd807d00aa028433e876d0dfa1aa437c82730baa31d2139c07d00aa028433e876d0dfa19ec3bf87070cf21df4384839b00e60cdc13983c50a921ee40f0840509fa2b8a37cc0bd00aa326c19b837f1922110448c8bf884af18c405e815b0c5600b418c831f07ee02c41cd807d00aa18b45ed820103fa00940c3820318aa1be41198c470062074c035866d0eda1b1c12b46f9817a02dc0ad805518d6326c62783370062073c03586690efa1be41bf84411f4304645fc4c558c5a02f4058863102b618ac18c831f17b607f410183f700aa028433e876d0dfa1aa462a87b91f2a15240e8827318e931560ad862b017a18c418e826d016231ac62781cf1fb92f6e02a8c8318ce08cc0e8904092870abc4a3402d87ee02f4058839b00fa0154316863117b600b410081871f3a31bc64a8c550466074401889429f3b01cc03e805517da30d4655c0a1066e32aa5edc39b00fa01545e7d049037900b6055807d00aa320c6428c67046a074405086790efa19a4361806b04a200b40178203179e3f045ed4f7987f63322799c3fd19bd32ae655867a998313ec6214cbb810602241ef4ca987f632a2004c37f00120cdc0898c0095c718bc315863115d62b8c26c8ada877f028433d877f0d261adc38383be9887057c0b08cba870719f43b686fd18860e0a1e0c2371f310efe1df83c0997b1dfc38346ad8c5e18b41f583e70d5932d602a80a10cf21df4334806b00061aaa655c77f0e0e0f02621c33718691ad60508fcd022106ee0ad80550c5618b4318824706320c742d7831f04da15242ac86b518e607440dd4c3985160c72618c62f0c5a0f4604483d0935b09144d646a5811218bc31683f507a20cec1998027003a08e403e815b00aa31e464f8cc102fa0744019839700d619a43be86550d4a00347cc80d904da045c60146c5848a1b12617c0550a921aac0e886b498570fa4646407395ba01ca611cc23198a0f9c6644c2387da0fa46694bed846a08ec6354bd18c5618b412085590b5d2e3602a862d0c6231cc6448c99010e090410081d102ee06e256ec62f0c56056c568c3fd09f52aa602a80a10cf21df43848a73873610022eac0551f32074464d448fa0061ae2245c1d1045d01ce0398c4284e70f9c02a833704e50e0e02a827387360e02117c5d51f3106f60508f790cf101ce0398247045e02f405784910c5e18b40de8a73196a32dc1e88333184506f60398245045e02f4057848b091e12440b0813700fa0154317862d037a09cc79c83d106660cec1c18c79193e332466081d101920fc4019839712872f44050438382c201f402a80cb07d6308c0508cbd0cf20e847bc427380aa18845c68cd3193631d406583eb02fa074405086ab0cf219ec33e877d0efe1db436186b70d5209440f481b70b22147413941bd80e609042488bec80e706f409b815b0c7218bc315862d0706250c2d78aa901123ce41e88029003a005c19d80bf07c6025428785630ad6069c0398ad107360e5c6604ad18c5618c456b84d315a12aa62488c34928704dc0de84910c7218c41fd83f7198a30ac55489430882134c2878adc870712440b0807d0c5e18ac31683830b5e30bc0448c2707a2323480683331846320c2ad8b9e985f32d46698c8b01960fac0438bd718ea326c0e8900a87070fdc61a41bd8c5e18b46178239186230bc11c8c390922058409b807d00aa18ac3168aa919a6032c1f580a10cf219ec33e877d0efe1db438486b70dfa1aa465585af0a920e0c66286c518ea09c40be81bc9957334c1f580b1016e32aa66bc08907ee00741e84c39826e18bc3168c2f0472335c618c0891e72) (ReplayFast.packedGroup 6 0x95e0008b96849f00045d840a18142394a0f2c24f03cd028671f80a11c6d045e294802a81af1d8435f40a1822e07947158df900be02847c68d92814308d403f817d055e07a435b877f0cf61ae43b686a90cda196c0af805901ae342406481d1005e02847f2800d00d60f942a4833306f60e441c48e5c847703247fa420985b2089208bc1e5041237e411d805f022e3ea4117423b81c208be6b3814d1b25082601f805f1f5507967298e3f1c5638dc6e68df904e2058c0be807f046a0abc0f486b70efe1b8c537831f03c70a7c72441bb8e12100a0d6c04701f9056e031838e82970744684411d8c3a120a037c02d1fa2017403780a71f35037e0008bac81bb029c05584fa81a7021c785409f848216ba04dc05d008601c203bc02d18b601ce01f805d1f5501963398090805b00045cd4007808a01da002c0bf003e0462000c065000a027c032800701360274002800102b60154315862d0c62302c60881d1005a021c0d6823f0402080c18c831d02ee3ef2016c001000e026c04e800502b618ac31880df181d001e0ad8f9b02b600140168065000e00046058c11046601ca003c15b1f360014003809f82b600b6315863104860c7413e80011825001e821815b000e3e6c0008c0b04663042003c0650002304460d8c0b000e0f9c60e400783a2000460d8081000a056c02a862b0c620284805867d181e1db412386a91fe20c72002c001000a019460a4005800a001c1fb802c800f18bc002800102b618ac04f8fb3000d027e0028bed00e718b43178f390002056c02a83f7184e30c4013833b1f0a305c6088c1918163f0c01983970192074403586690efa19e405083e9183900261018250800b00040ad8005001201cc002800900ca2fb4000815b0c5e18ac60d8c0b09f6000460c8bd1181e05f480b857b0afa020460881d101922e1402a862f0c4218ac3188007183e0ef435580a101ba19f43b686a91f263e640f085ff04de2bac24684891e1900260ad8f9b000a000460d80011822056c317862b09f600041f68081046a032402a8007014219e43be870914e63072002c00102b60154317862d0c6202c405b80bd07ca0ff41fd9043000e027c5e6814b004a034c07182010012001464c8cc517fe2f840408121014219e433e877d0eda19a43428ff5021e210c63940058c6202f4058862f02b6027c0a58025016e00142ad81c4801341241c28c82800b18c405e862d016218bc0ad809f0296009410080e301a62f3400083fd000e410c1f2805517da002403f80a10cf21df433481bb000a326c63a8c01023a2f8a0ddd04318f2300c5f28c9f023b04847fa400587ca2fb400083fd000e410c002409f80020ff4003904307f60f946088c1b183a306411a800480cb056c7cd400987ca02f4058805500ca00246338bf5010209c40508fcd200d01ce3628f9b183101b67d88668801300040ad862f0c5a18c460d8c8b1fbe052a003c16302ce301c5e68c1e800b02045544001a08600040028009000e18b41f2809f00e601f43178631193e00b463c81d10cba251c0f08966800f001c64f400980120014000815b0c5e18b465b806d19923ce466983ef1f8901b600283e5005a00041f683f119a61a9466f4009800a0024615900d07de2b74647400987ca309c5e88c22800f323411f8006800b0014036800102b618ac3188247063a0024118811d04da01f463c828b005a300c7bc8f3301b20574344411d80da0024118815b0c56001431880df848e0c741368319063e01542454009800a091c0368001000f056c3158631063a09b418c831f00aa18b4646808717ae06b41008c79040605dc0e882331f750016000800900fa0154036800520520e14050867b0efe1adc3498abd196e0004039807d0c5e18c4157884d0272001c06b81e50406081c1028be517a6317c016804d0156026206ec055014219f43b686a90cf21df436181d117f500260af8cb6800b0014036800100e618bc3188c79001232da002c06d000218b43188c79191a32dc11d8087048208040fe815f02ee080c002406d993e000600083e915ba1ab2004c1d11285001603e8055014219f43b686a900e607447ca81b704da3da2000c00502b618ac3188001048e0c74004802d04fa32a2004c00900da06ec5cf823317a231ca036c15b0c5618c4123831d04da01f402a83fd07f631cc66881d10466058480580a11f963222004cc9907f62f4436281bb0baa320a000c00500e601f402a8009000240a4016838507fa0fdc1fd8c43198a32cc1df8c8880030014004815b0c5e18ac0368cc1000a0024036807d00aa18ac3168001196631bc5e881d1046632140be8c2f0b5e02bc0548f930406081c33f4001800a0024039807d00aa18bc310862b0c5a18c411a80a10cf219ec3be877f0cd21a4c35b811d055e2ba4575800102720e8400380df01ba0794104820503c62b9c28e85f70a9a1d2c3a687910f0a1cfc3b285390b7e2b945c385451715078e2ac8c2f18e5047603e8055000a002411a80a10cfa1db4354806d023a32240f180630ab20e441d083890672321a08ec62b0c5a09045e885af0a922e32036c07300fa01543168631016202f41fe83fb188631cc659823b03a2028433c867d0efa1db436186a91f2609541018f6903fa09b47cc8c88801301cc03e80550c5e1884315862d0c62325464c8b8902be))) (q (q (ReplayFast.packedGroup 6 0x10ca3c1c58f0f052d6638987410a6a16e420f449d89c21272596c40f08692ca617282b695d718b43214ae3898a17bc1e68ae309512b9e207836d08692b9626c84550a052b8e266864695bb1c5420f4adb8cf61aac2c14abd86da151a554c1f505a11b6e38a86da94e713141e684a894df1a7c33f49ad8bde184c3b789679df6191a4a3c4d30931250e35687790c2524de03e80810ed2102c3958715084124662f78612922b1a04385484b881e12a2421c2d70c851da625b87688f73169405f47919ffe0c8a3c6c2bb0c851e2e355867a8f130b74191478783ea0b2a3c2c18703f51e0e040807f0ed51dfe7e986128efb12f403e807b02a91dd632e872b0edb1dcc309476b8a2e160a3b4c40b09351d9e00981a28ecb19041ec4763898a12ba339c54f0d5219ca3b0c3d106763c621c0cff30df501b61c0806d00d51d762f481a880cb031401c80648eb705a40748142894b12942584755808a3c4a087c16304e2043a3a8c0c700720242078c143028e03c4254428782de046208bc52b022d09ee13d8287068b0d141a185dc8e9f13241ec474b804a03f23a2c4b50cf11d0e17b80be8e4305cc390473b866a0dfa39cc59b017d1cc619a86588e5b057c1ba472587f2056a390c2471e411c661fc838c8e0b14842bd45d5867216fe1fc83868003000471f433f899610ca000cdf9000238da140c029035108be2ac815a83cb088c32141e39ffa1e020a5c61d090104ce2f3864281431b142df4069848e0c4a000ce2b014200040e681d100d230d46198d091c3a39240218281045d01a60e881e4800338ac0be81e3019200040a58d668003078c0648e2b014200040348d930baa080c102833f1c3901a60908dcd200a3922000c1e3026601a470e80011866012419f8107044606de26586428267078c0348e1d00920324715817d00b208c403f80a11b2608ec3348fb9201e06dc0f381e904da080c15581330132137c05480a7063a39941f586511ccd06ae0c581aa8dcb400c0354069819208c4102806883c738ac0be823100fe07946b38207018a078a35dc0431e3507960398d0883c7079c0f286b9063e40240db826d03c5052e103814a8d4f1944123831a8bab05f40a5c2310295123e2a28374878305bc80042818e0a175407e854301ce1774140861b05490cfe023810701fa00947a481aa80d305ec01881e7091e01a2157c48f00d50a6631b86e10645057e19f833d0bb9052e7fb81e6814338fc71b8df91c560284136817d0466052c14c86b9201206dc0e881cd0d761b946848e491ca6057c18f822f1c3a010438282a90ae63e4214cc1e70532081c6ac429983d2079c15782071af5052e71f8e371c5601cc0508e53029605f4119826d07821a9c7f081e9055e37e2148c2910b9e0a62178c6bb0dca0bc2387c07d1f5d079611881e480cb01ec03246678c46199a32bc05b0cad1c1e3118fee862f188c18b4705809a3cda381c629122913d600084f48e0301340d146fd8c463daa37cc6311e7901ae02a806a80d3015403445858c4a16122c1c6250b05160631285808aff18942bf449d8c4e127224cc6270931125631384948a77178c29d453d8bc614f20dbc059036d024603d809083cf01fc0f3413980fa04e21c0c05b07010f0e04083c286ff016c1bf41b980b206e2089c0570225044602b8110821f015c08744238bca108a210c5e5084107a603f81e88c2b178430a46478c46191a159c6290565126e313849a892f189c24b46f78c4e3c0215cc62905710ade31482b6856b18a415a46198bc2186220fc5e5083d192631186488a7f178c29f45358bc614d229bc5e30a6d1bd63ba87668de71dd43a746e78eea1c82368c7750da11a363ba868c8dc71dd43a1467d8f0a19f235ec7850d791a663c28698801b1db400646a38eda1a8a26fc77d09bd19563be86548dc31bd437946c58dea1b82360c6f50d811ace37a86b28d431bd435046918dea1a42361c73b0e711afe39d872c8d6f1cec39246ad8e761c6234fc73b0d3d1aae3b0875a8d531d843a846a58ec21c12349c7610e89196e3c8865a8d171e443aa46898f221d2a342c6e70e1d165639885948cb31dfc32c46818efe1bda31bc78d0c6d19fe3c586368cfb1e0c31b467b8f1218da33cc7870c6d16fe3b585be8ce71da42df465b8ec616fa2cac75d0b29003632d800c8cb3196400646558caa00320afc2af02be08e4178466d847e166417c8200878301641e0465d8c4e407a325c6230c95194e0438f4e8c3f021c7a545d5809a3cea2c6c0871e7d070e03081c2838f01840e341c580c207120e4c06103910806043820083f3021c0fc41fb810e07ea0fec08703f907fe04381fe859b18c4166457d8c56194a219c5eb086512ae31784aa8af718b42c644ad8c5e12b2257c62f095d12a631784a88713018c1c4411f80be047a03ac05d00e9026604180988233017c08c45478bd2151a21bc5eb086d10c62f58430886b17ac21a407180ba01c229cc5e70c3d0b4e31882d2859f18c416742cb8c620b2a258c0851ded05160428144828702140a14149810a0522245c62f09610e2e031838a871b018c1c64489877601da1f8c3411e49072e03081ca87db00045e443e580022f121e2c001177d0efe0008bba877b00045dc438f80022ed21c2c00117510e0e0008ba4866700045d1427380022e4a137c001171d) (ReplayFast.packedGroup 6 0x66c29f40018002008c3d1807910f2023203cc00100461e8c03c808d816202b4042887509e61f0203cc7a307b500060448085099a000426284ac8003008c3d1807910ea1f640448085010e000424880851be101e643a87d5010e02140f081371c09008e3d180b1015e02b404286b509e6008c301831d00f238347628137189d01e603c888709b2225203cc4cf09c22282011c0b1015a1ad427987e10f46317c01180850a7203fc23b83870ff61eac0868dc102c202240418079010e04dc09a87d70f3e221c26b8dc71a9e37346e581dd03be023404783371f591eae3d584cf0f5d1fee0428e0d0ff604dc3d547fb821a378a3e0c1371c1903fe3d186b50f8203fc0448083004600442b7837507b91f66057802103851f0605880ad09e602143ec87d7026e133c70646b58f4621e41edc6b50a7213141ed40ff803e00440108573034e03fc3fd87c11b3d0f6e0448083103a0ec41ed481d8112020c01180110ade0dd41f047d184d6177235ac0b1015a022404285cd0c0613e4245420d97a6140a0f1c1e3041a20f4282c4c91975083662f87a30fa2078c2828879041a31d4443420d8bc202bc04180870042021425c813704b618a47028d551b82083431b86c5056a09c40e18e028a0b32ec3e881e3099212cc12d85f50bc218a4044808710d61314443840b026e0fbc44d87050af6225c28985931e190fbe12d859110390bae356841e83c71f442f08629097a20fc0f18c1f106e1e0443c8f5b107604dc32e883883c720fc25e87d10bc218a43d18c5f05d6164c33e877103c63bd422a886683c7317c3d187d1107e178425e862905d6164c33e87710c6e1b1412d887903c60ad409b8ef508aa21d20f1c87918be1e8c3e8883f03c60fbc09b850487df21e462f87a30fa220fc0f183ef0a0b166462743ef85de0b7443c8c5f0f461f4441f81e3097a178431482eb0b261e047ad84fd016202b404480870cba2214279857d0b9615ea0f1c5e1097a18a417585930f023d6c12d85f503c621e41f7888f1886197443f43ef8c52164c3c0868b03c20bb628b858083c718a42c987810112021443781e10a2e078c32d8137080e1d8c43442eb8bea12f42f086290112020c03c8087010a210433f867d0d861dc4787861308aa0bac43f870510f90bae12d84bd03c230447028ddd1ae63ad417682eb011a1ad41f383ef0a0921060448083010e1644420870510de132c1b683e0908313f405880ad010a21b445288790b32222c27b88ab026e134c706483f897a1f442f0862908c2210461a85f50c261dc43b7867d1df616442c988a50b3222ac41f8648986b118425e85e1183e19f43b886130be620e2420c461097a022404387050bc218a461a8c1f10821e0433e81e10d161dc430985b30b0130d604480870e0a17843148ef50ee230d433e4c87810600440438021035208aa642c4730861311e16c8c4690933bd422a88489907022404385910b262164382885298ff13043214c75898e32ea637c5e105de0c5a41fc83f05de22aa633cc6f0416319c7004c6f9a9a354c1388d56986717a432147a38f460a923e0c7c10336205a40ec1e103c5200628b85368feb39dc6ea82711cd91ede20584208f4702bc01081c318be1edc3f0801101463c6c3d188790fce1f0440481370fea043440047f5810a36fc67a81b500ce20742b687f490f3022404284c318dd1ede3fd87b70fc11fee3d180fb0ff51ede3fd87e7003e004407e8c5f0f6e1e8c0428809100204dc0868d808f6f007c00880fd015e02b40448085098a12b425784cd080e21e4273831d18ea1edc1778c3298eb31cc4004879803e004407e8c750f5e31cc43c4c79881211442104c758f46118c30e8d9698e712fc300810d08a203ec2238f57084131be20784ae98d7004401081a298cf37fc1388dbc98bf02b400f811e981b15542ee41e38c52021c04282b9181a078a62dc67b0d2614d262ac6ab0b01313e44a82ef10751e2e3c58580988f020c0438228988704dc4474c398c5219f261ac7d10b222092608c629182130ce0418085186637ca617c5f5185d30ce6c6814d1ac11986330879484ef30ac13b4c2f84ee184c615c6650ef5307e04480870b22164c60f88409847134c24b4c1f8e0a20fa60ec66308412e2e5c5841e983319041984c178bc2184c3b887410cfa16dc29b4c15829a35aa11ec23d031a0712609c5b30b721112608c59103c21e047fe82b28327064c0ca85dc98173bbc22a84cf180f1ca439a8502980706140e2465580b205e432a46b581b21ad2600c0c9019639fa5ffce5909fe396a5fec16b058e050a5fdc5f70c912fe676683a11db52fd61fd838c8f1f1e3c3b74bed9e0e185229ec5170a792f965e880bf010a3cba5f1cf15092d2f8614f853897b70e941d08de497af01340814bd38d8619fa5e8c087047e02fa335c6590cd51ad602b86b4979f081c0be901a979b0b645e4c0950451079e118817b040a079a33ac20f0cea02425e2c16901d2047a1c4c3f307112efe179826105952eee16e832a9773145429b4bb58d121cfa5d8c5151fd92eb62818ba98d861e625d2c7150f292e8e2638430820f038c0a14101820e004c0804b9f86ce10da5cdc40f0da92e5e20784308b1b09042c64b9388ea2e121c4c34107112e3e29a8b8d8dc61d625c5c6ad0cfd2e262698b87896a140a5c2c4c3081e)) (q (ReplayFast.packedGroup 6 0x17cc2fc8b828753103c255437f82da041a1bdc5dd02be149c01543798ab20e2a1adc18d0c3d0cde43a81d118cd06760fa8224818f012c04c4039873e00e406383e9066a06741bf86fb1fd21a04386835b08c60ffa0cec39f0072031c228845706b624541ff418188a2115c22e8b4e82fb01d47c880ab002e0e1a04ec5f10a2a1eac30a403588c2113c43b400980be017401a8009013a33da08ec6770d46067204ec05f0736373a01ac00900c600d404e8397114d02962658434813b21cc01ac439014a18740c08035023a0d34224809d07521a943bb889e813b06040048035023a02720a5c4b70816107a08ec12100ba342a01dc36d090100d61c88439014a047401a8009087202940c0839b00ba052c01d817c829701741cd8ce507a6342419b83910912132430e83e901aa052c0bdcf490901052e040805d005a340406684fd0806190c385884502f500d621c8181001202940a580c7006a0e6c030805d06da33fc4228d0119fa08cc0e6867482970e440a5423b97a614220bec87d19f905ee030805d00a632f432c83c30af208ec1bc817d02f634421bcc06100ba347c0bc8d12847702d400d822103f504460d18546818717ac2f3847a813b0e5c1cd802f01aa018c0308053114e38b40888d6900f6030c43e8e1f02f202745e583790cd50446088887d1c3d04460308e2d005e014c0bc83d31cca390404083370cd608ea04ec179039e01ec0618bcb0cd21a0c7dc865502220dec04e81b888730aac22184390302048400587b28887002421c839b073a0e5c77280611d5a060407a8391016e02cc3d4844108863bac30984f30ef22e14361848f1d2a073c42e87c68f53060421c81210f5110e60c0888b0012048c21c42ab89921442087c5cd0bb60a6a052c86f00120e6c725400980c638f40c0806300be372c06a80611c5203d462788550166006411d82330cd2403c341810f1ca200246b2887117fa050c71a82ab179d00260c08c4f00c603d442a80611c5208ec33786c90466074406480a5001e002404c4c75898a0f7a633c1cf1cf9317e2eb8434989f01740318d0690e7018c02e8d051a160e4c6834273899a02dc059805f00ba007400c862f04e630c47c2844109ea21ca048c20f0121310e0f08ef0986b33c46d8839b1b65307e60f8d3507463b1a60fc39d072a34ca609c37d1d5530462f98612977f0e6c76d4b8f874a3b4a5acc78f1e61122600e800f0bd617a41ba41bb89be06ea1dfc489077d213e305884e915b304c2a647b7896e1eda0c0c7a7030122ae725839b1c8d229e72a839b1cad06060c080631b2106060c0839b1b29060602e8ce882ff06040bf865a8a97152c452c6130cb61dba21cc4390f51228628b858f0a6d227e30c87b29137145429a4893872e3b2a247c01d001e123a43ec545108921c66fb814d1ac92156031805f1b9604846c847b18bde191a3d6c2e51ef51e9e00c800f01f9002e02e88550f5a187400583910f4e21f41cd83931a6610bc43885690f6121f630e884c8f4f0e44031805d003a003c3d388931a691e9e1c8805d003a003c1cd839310f901b63e28d34801715d43d387ad0c3a00640078871020611dc3f840038016000c03640238b26008a44bc4091eed225616c833091270e6c1d0856f06ea3b1a43ec87d1a6522163cc88618d863dd23e2c39b07423b1a3d6c893110a1eb43e2800f003621840e7883f1c41224e3d6888a910b1eb442a888511170174686488580c60e6c730487f8812107a3e2c5750f8921f62b7837490eb39c40e98e9a90bf07340e78d2e8dff1bfc12848558f4215bc42a805d001e006c0d4885f0f5a38846a481cf0f791eb62ba87ac90bf218442f87fc90c30184717485f88ae20323d6c7ad10c221dc236885e90c3115c22d88608f5b1eb43d384530f5121c602f886d10df0174681486d9b1604846e4486b8c5e3d82434c05d1a1d219e4b3873290bb12f4280485b86422166370879a90ab1874725485385f21f3616a832c8f831f043d047af8f5e1f32427c06100be0c24130829a909b018c72347b18f621e9c1be87a8909307440e78e7a908b003c420c01b035120fe2b781a8907b0edc03a46578cae06e241dc5d70bb6065a41cc20103f620de130883585ae0b323fac16902310dfe19a839506fd00fe01f87f4876701141d9411382ba0364089481d869217723fdc01501f91fd606780708fc30dcc02685468fb71e4430c47d98cf61f5e355857e8fab1d8478e47d385aa2efa3e4c3bb0afd1f0e46480fb14411f0607d87f68f5f204c0cd87bc800b017c00247ab8ee21d0429a47278e4e05523d1c63105aa190a3cfc0411f211ad623b86d48b1b0d541f7c5170a690f6e30582ff0af9086e1aa8b5883c7163438241df879a0f820eecb8f0afd069e39f868b0afd04d62c9819b0496086a07fc2e70645008662380018002008442d85e1106a1f4c6418505109e212407f87710cfa188c312885d0b32216207fc4bb096a211443c884c815f178423584bd0efd023e2a283dc804300043e988350f46004401087d90ad221542b78853034e1f0c0cd81b51cdd023625f80fb18f1000628280010112020c26583de8003078c0008871113e12ec3ed87e118be02bc0568089010600440438021010a0f7c2628893026e0fbc45687050b32229c0d3831d03861f240cd8c670fe901e61078d728047) (ReplayFast.packedGroup 6 0x18522efc605013d100e05085df08052fe65fc8d3a994b3d6c39944038ec20f4419d8349068e0bdc1dd84029817305451d8a4514a6302c517440385ae08b4013814502d2029c16382c9002e04140f881ed0c620f8c31e85dd0aae17b404f8c031916182c658857100e20a8423d8403143a287c5138c0b1435100e65284031472231c30bc0fb0c2d100e43e84031c5e343472181d1116132c600b81a88bbf02841e882c706760d2416b86310776087c1ea85470bbd32162be8c278b82190a2efc1db0a1e190c2ef85e70b8215f4642847b186e30f4524866d982a291217bc1f105ae07b431883f707a2007400b834706920cec61382f7045a0f8c31e8cb1058619b42ee8cbd8aae027a658c1f1106a173c2be8c8903510bde1fb8631011202541ea80bf1e520bdc2e38834984f0b1c196423f9e8a1862050c4c5014212ac2e285d7196208fc262862f0776309c65e478f8f1e184a613c1db0b3e190c10e8a251436288c28e85fd184e16142a3875906d21bcc5048cb386fa153211fc0a11962131425585c5196608fc65e4cc58a3a161265bc9190c2617cc51b4ba98c962ea47b2423f877618bc1e484c50956101c2e285cd0bae32c411f4cb586aa3d0a11fc1db0b3e190c2be821d04420b7411f8201002a32dc65a8547069a0da42b78cc5083e33244538a2c99933d0c2258a0e998b1c5c38886ab1ffa16142dd851d056627b265ac1db0bca320c60a8a2f149e112c28e85850eb21c5465a4cb3814232c42628cb3095533063568779123132f6262862f0c86088426283c70792330205ac201016a00aa659c5c5098a0f1c1e489ef196632f45248f050442330664483e3190a09041ba8015040132f651984c50c5e112c6548f29140532a652f8a3309b20b945d68ca89967175c2e685c5080e13141e48cb30afa08fc78282010442005465bc50d07c60ec41ba856f090132ce5198a49098a0f2431786430afa08741108cb2996b3dfc20f4cb38896167c52b85fd1966151c1a6856f083e297435687791ef932ce11f8201002a0f8c1a683750aea107c4a18a5c9963131425585c50c5e210a655c36b07c532a652f864b146532965258403119d327e3c88ef499370dc4646c1a10a8d028664680a099331dcc7984c8d898a143a639c6f50eb1319e2f085e5144d2b6e0128bce902719f43b88f308143204c09884c5078e18bc0448adb189e2ff463985e90c860b640ed89e9122a287c52489fd191a292c0508a4d0bde0b9463382b6814317942be85ed0c1618244e98a47145a096c778851d08120282639c3bb03b6320a56dc1f102820b5c4098adb098a0f2404483e3101a31cc0154b838c6e19ec36286ab17051fc600487f0910311842258880992b13645194add8bc63052409c813189e323c56e4c9188be112c5054c8f802a004c10080b90285313e05480a7040200940a14add95b613141f18813078e0f243178add0bd20da432182d9189d32366448c8b8c0615f2627c08917fa313c6448a090afa180c3048387144e288c23d8a1b08d60df47304c4f81122ff43ad8c4f191309042b185ae989f179448a857d0c0609042f686090c16080423d8025020a0a840388403119a22ec45888b91196230c12d851d036a10243394add81120f1c5fe8adb098a0f8c409875b079218bc1ba8c4f05b22b7260dc45511d9100e231840295bb076c1dd891515ba288460d8a2495bb32142f289150afa180c12085ed0c16080443a8025020a0ec41da8d9705421f0c20188cd15ba233a642c56b013d204e56d84c5079218bc0ed808905ae05040f88643102600ac1f18c7380a208b2409c3bb07c60d344094add8b1e1dfa409c5e90bce1fdc409887310ea20843fe85170b06102456e875895b713141e38221012a31cc56d4c83948a245460d8a4895b7022431781db0776190c2ef85e9101a31e4522891515b6292263cc1ed027e02fa639c2210c5e313a633d0190c91313e0448bfd0c8617042be85e7048216bc2b5847b188330dc61ecc3d09fe31025fec23f17fa05ac00c80be984f288451289151837178c56d4c158c4a2b6e2c7851715b5303e3118bff8bde1dfa5e9cfd30c312f3e120820090fb112443e84ff17fe10746cc487d90fa395a5e5c5ef0bea27725c1c5830b76145c15c89ea926f24dc4a386130ee21b645c1858f13d62ca452a4b8393de2ca452f494794a6163c52e49379406163c4ff49158c5218944f740358bca20844138625006a1dfa453c45f08c2285a44fc6230c4a297a445c773123121f620e8d9490ef11543bf487588c2118c46748739026163c41046558bb21952048c037012116362c7858c83bf13140ef486f881231ca24ec40d0939217625a8946862f178418b4855898e321229ec58f0a791fd607487f4908b0b9c37e46a782e61a9a3e3c4b7126d1be616a86f88ca701f40408c1b00fe309c60742738166017403183bd0c5e02dc315827309f60fb2252c16d094916262c486528f570cec21a47a98956176c797470d87fa090405f470b8b9e0b2a357c6631df11a8e239850c8d070984149468188ea14e233bc19b0f7d19d60cd8593177119ae0cd859303ae2ee4334c7410d5d195e01280130351195616682d305ae194a30fc2450391123e0c281c689130324001c0030cad110e1fe81730ca213da21ccc151bf9100e4368d3a87ff131c21943c38bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x289451086b70b22069a35bc19b1249069e28b81a7114119b636186b70d5a17e420484d90cd91596262850f0ac932563708ff88acb364c2628c951b9a12fc2f487a30bca0eec44f8df712ee280c50285910cf61aac6df8565140137de44f8d93192a37342b884bf0bca0eec6fb8df91bfa29242c8867b0d5638066df8563148d37f66488dfd142a24c44668ff900ce03ec6ffc6ed0d1a04ba6fec89f097e17942c8820d09b215bc51a4df98ade26225d4c4d9175137de2b78a609be7113c2328b20992b364c6e68571097e179444f8dfd1bee32545248a0f0b2237ca64acd931bee37e42b18c949bf316446fc4df7897e26042308df69bfb227c2f2898b149a297c2c884610cf21dcc7be856314b53256524846114ae3df43bc86c3192a3d926fcc5ef191317946444df792fa1364281888b0e6d2e2e2f28b8a991312ec6444dcd9b2637326f2c71b0d2204ba6e6c89f1b9a261c52f8a510b2612fc2f286370dc219e43b984c51bca29742f387a314063fe44984de5897e37946fb856b142937de2f28df388ca303a6f2ca5718163df26f1c5e70f4537761dd8d589b9f119477a4dcd913e12fc26283bb1b9a373c44f84bf0bca18c452a898313fe164416a813314a617bc3bf8469119137361dd8dcd097e373e2f28d589b9b12fc2f289830b2218dc3708ff91259371e2ff85e31fb1128616a84a08fb31894527851d0fb137062f88614903b0d1c40e41118052005c0884dbf8a3a15fa6dec5c50c850d2616a826105e60b32088c349067604426c9c01d097a363400e84b30a1e287a6c6c4bf003936062278a2c9af71a8416b82d10262055404582289ae7105c0a084aa894318c417c8c850afa128437cc5cf0df135ae1848d678c1615f256ec4d9041921ce5298add14b900d61fb85ae803b0b5c00e8d6510e6007416b80351acb0f54114470b8e1615f2689c58f0cf9126609884988e0f287451089f7139a287c5138a251452134c2c782e70e0d00d601a82d7003a344c0b58d649a270b5c68982ca806b0b5c00e80351acb3cbc689c5c7108500d616b8035028a007432b822497ff0b5c318822504520fdc1ea81e507a2171c01382d111030b2c0b58144806b131401a88738bd2210a420cd65033e089201ac4c50a1e00d23d4c6250a2e163c3b6cf270a6d00d631882d7098a04cc6338035113e00743d481310eda2104510858f0c6e08a4350808b02a9210600e82d7098a1ea401a876d0c6204cc633889f1082291428b858f0cf6089434981990a6d210631882d7098a04cc6338035113e21044178873104e22045ff4841803a0b5c04483c9078e18c426281330f52050409f80351082344c16582471791344e16b826704c235944408d129acb00ac6b0c09704511db631882d7098a04cc5248a5f14ba28942f784610c620b5c262813314ba04c4114808b02aa1db434d4841898a0f1c16b863101123ca45e685c50b8e089411484ab0596025c09f82f5108202fa01ac63105ae131409983c7003a0224082859f190a0c2c5e4850f0069356631285170b1e1f6201ac7f710e6209c40c85f100692f265e480be9aaf208c56e8814991f029c6474d558ee21ca47774d53899617ac421c63110851eae044802b01fa1eaa6a7c5031e8a184a654c21f07c5323e0a280ab004e0f425abc4d916ad320e00b833b15b52ff616c813297071d6437183ee95b710d449bc0e301f9177e2f085e314a50656265836718f2038c21a40b59a9a2b6c20784cb095635346478c7907920f1c2f5862f011202d40c98187032a2af47948bfd0262076c1dd850f0bbe17b448a8c8319522b745298a110bc211ac49b8b829953297450189ef142a11ac6544bfd81120f1c20784cb095635346278bfd1916323c2f58f2b079218bc0ed83bb0b3e3214287821d0afa09042e5860b0402056c0128c79157a353c2f08d53182a27fc5178a4513d6275422a8c9e9aa7280c52489ef142a27642358c9f85be327a6a7c9f1140a285c52c8a3513b60df416f8e509a9b18bc26585eb1085347e2358c0e9a2720bc3f488270fba34461738c9e90c700244314c7989960d9c63c4d098bc2209a63cc0fd08692f960a081f1099631e4015809506de0f8a161c2d703da18c466b85a30afa0f44161830d068e0d2419d85dd17ca18f404a83e290ef17cc43b4d05a04e184a3b5c58f0ed533d61548c5099cb17ec173864899bf009c00b810294df0d241e840a18c4a14742f8868714dd007600e80a11931334e2be860b13b132661208c9899a30fdc1e84c9987ee080401483d082d332643ca40e982d203a40a24c8988c21dfa409c6231025302e2278a3294df1dc430a483f94de056241cc61d1a0500761fb801c8cdb107c22283930a01100e6488175889a28b200ec40301420f441a48347003a17a464481750b9e193c41a41758c6205d200ec1f101420f4400b81a9003905d62ee82c30af90416318830d190900761dd80a105ee0f4400e833b004e005c08284030c620b5c0f8883f045a0f5404481ed012a02fc287883902ea0b741868307054219b243ec0cd037919b663381db10fa19b460a8a3b1816295243eca3f1492297452f84d316b120e60f882d703da18c40ed810902de20d441c8c8504b221f2605c4d31c9d21f66338c0b144a280c5248a5d13b2297c43e82e7185d20fe09983d5107e08b2664c3251ffe) (ReplayFast.packedGroup 6 0x92c71c4195816a007420784c30956065443183c7079235cc04481ad14922b6c1e981dd130e297c5288a5d0bbe28542c984bd1a3d1eae2c9809c83bb0b5c5f28228835b103c261836d086a06b41f140b5803a02d40ee878d898e11d428641dd803a07741614495881a125229ec4d316ad0b0e66b84cb07ee0f440148027002e0d1c3d541dd816a00742f5840f098612ac0ee86030f19077600e84c3016a103c2558c831ae617ac31880890d6a190c42182bf0ade07742c785910016271416186050bba149c015836f0a790b0e4e089af0712270c4de84d906fa398a0eec01d081e130c25585eb016a18c432182bf0d6a35cc04481dd0c0a14f41b787f106f5077605a856f07762b6c1a682c30a2e0772161ca55148a293c1618a2e95b7007420784c3095614f660a8ada8587136416140b5803a14f400e84cb0bd6210c5a68a4b016a18944c48591148212d41dd8e050bbe1e047ad8eef1469377630685270bb9353627084d316c1313625e84b916e12ffe1ad82ca969b00746a9801d016a14f42f086250776381435b89471ab217844a387811eb628ec5228eef145d251e25e84b9147121ce2f584cb0f4521062f885f316d11dfe2f0877e8faf1764165469d8892186229ec4cb0a1d0c2e7838612816b02d429e801d081e130c25581311ae602241dd83c9078e0db421a856301ea209c52c88410a3a143c4c48bed0b22054c3eb869c816b14f400e80b5081e130c1b684310892158c31a83bb0a1e12f452389470a3a0c2a05ac53d003a02d431285e10cfe1a7c1b6840f098610d407a84ab026221ca420c2d717ca21024a3cf7d148d21ce0ab808b07c502d605a853c8f1b18c43c6857c816b164400e836d0ac6103c2618431089212ac0ca80b5130a25e428e85f11efa1ddc354854d06fa25f205ac01d081e130c2558195079235cc04482d7016a1fc4420453d803a2d345ff840f098612ac09883bb1312143c5f68a53128e177c31286790cfe21cc371869f02a6055407a820b086a0d3429e4bff969a2ffc00e84c30c6a12f46268d4d003a103c2618431069a145c1dd81dc9a9b103c26184ab032a143c28b8981141e3534526859f148e371e2f88d9314593536224851712321dc43a08537033624aa626c50f14892ffe5a686b717fd06561b38195182b10d402383e297ff178431283bb0cf21dcc6ac88c91df228ba5f6c4bd14952dbe25e89fc969b353400e41058986103c057c051009a10d200ec105144a02bc00e8e051699007672e801c969b04140578a1d09722884385c5e31bb90bde2f3863104c2181c2ee401d820a02bc1dd801d0e162dbc2f487a305ee13242b18a1d145225ec50f8a230b222d325e4c5910cf90bde17b8bfe96df00743858105015e0eec50e8a27145228842c785171c3a287c2698b6e969b134c1614b45897212f45a247078e0e2d325b7c57f1f3e1ec259fc26105a52c362c78bed07dd1c1e22a8b3e893310345a1430b8ee21d5c2bf401d9c3a041451380af143a0eec50f801d0b3e288c6e087710e523bbc50d401d815e041450e8a1f096a0c2c00e8e048617041450f80af143a28a42698a270bde12d46338625077628842c78667182a1c1c33f82dd03b6098435f849905a50b0e6df8f9f1c7d04160578b0d06160b0c586870b0bca02bc5e48c8b1c3a0b745b78105189a280a5e4ce1d015e2c342cf8d6b058604145b78bc8990b164c33e4bc9947e29444c38a5d14ae276431385931b8d1c2e05781050e150bae1aa858d05d61d1a3ecc40916b50b0e58680af05860c2e0828e0485872c343ec8105815e335c318808905ae395c42185a3190a04142e0830b05862f22385c2d505f21c2c1fb85a51c060f426aacd550c25399679383ee96df12dc25d8b6e9cbb179c4218e5789660072729c4c91085394637186ec9c9301441ba4e3f8bee191a71bc4e116b938d60cd8f089b1b113c5b14b0d815e36347028b0c9c0700a40fd4b0d9c0602bc6c684bf0bca0eec51f889f14be29444c3840b0b261e047ad8b0d092938be01281fa9c5b11845554e2b81f6234270ec4c90a1d3836264850c9c0712fc2f283bb1ab2189425f85e5015e0eec00e8e0d0f023d6c70284bf147629542058e030929383635b8e0582223342701c4e1145d37f626c86469bef181c14e82929b9f12042864d9386fa11646fb44a1827e0c3425585cd0af902be25080af1ad6167c6c983bb12f6289451189cd0b2214742ff857f0eb21b8c3798dcf144215c45048cb31435373e2cf8a230cea2492250c0af1b2612842b88dcf1ad6167c50a8a3313b2295c226860106fa15bc52e8f7d0eee1aa42a98df9836a24c26fbcdf70c25373e25f859f1ad60eec6fc85910c4a179433c867b0ee61aac2bf851d1426275c6e7856f14b137e66b5859f130a25cc4bc897d0a3a0df46fc85ff1b9e37de3bb86a90a9912860578d930941373628a85f11e1112862508d6b0b3e0f1c1e487d9140629444c389d914ae3734645830b02b628cc2ba89310392285412581b506fa3a6a626c98714a2164c0d289310336092c6268f109b9b14542ff89870b262974784819b12611f6625f85e50b3e0eec35b8d590fb11ade2c78591130515962308a46815f131428780ae834f147465940af834e15bc0d385651b2615c44bd889f144a28a450f8a27141216442f780ae834f15946c983bb12f6)) (q (ReplayFast.packedGroup 6 0x3542104dd989861e8a40cc7fd101a37644178fd308aa17b430987770ede1aa43668fd71fba182c3ee8609103217b413c85bb0a9d3f5e2f686091032182c3ee84411fae115430987770d52154a7a6c25b04e93766417860b0fba1ff4031806100be3f747a68dd9021a1e827a6c80d1fa620bc7ee860b0fba1ff422a85ed0c261dbc3668f4d0b7a10f413c4f4d8ffa17b47e9880d08aa20bc30587dd0c261dbc38e8f4d0f413f7630587dd0c123f6e40c8fd7836a1ef2417c80d0ffa20bc26c8fd31fab11544d64fd38016209a7e8cbb50aa13f3e1d884349f9b032c0964c1d983a184a7e5c25b05be09d27e3c58f0e821d5c5dc8fc585da06640ed82249f871dc47dfc71310fd1e1e16b878698bf317c2a34fbd8ac23bd27ddc4c91e753d162c78f4485db163c1764f3389963cca64cc62b18652d1625f8b4487df162c64c419d8b1e0fba062c2d703390246062809095ef188c57b4b9789862e5a642c5e319093eae2608faa9f7313ac28747918f2218527d9c4c91f6318ac32147b98b461ee27d7c3c709510c061818301017d3eae273850e86570b541954fa989a61bf27d3c08301120f8234ac085011212ba089c6951f9e044a7cdcd79095d3ace17289e0981717642e582948abf157c2ee4b0f838a0a4255fcabf161d0f0e1e18c0a9d63287c0a58a389cf313347b1486d90da340a73ac36d07c52bde314862515ed0d961b28411086916d62da8f6280f33ac403c8e749af302247cd4d7582e60b326b7cd6f1d6635e41058e809adf35bc102820f1ae935be6b782071cf13e9617282b49f4313e42564045808a3e427cfc24b03b13e7608883d08ecf00943b34f9b867600aa7cccaf9048e3fea7cacd971ba23dee0908d0c9e9709a408f4d4d9ef626225b8cc3100ed0a1e14b828705252d6e6a68b5b09b22dc2690c5db0bb23d2a57cc2470b5d2afe57c82df157d2d261728322950314842bd81871ef122ae1e483d88fb322ac681449989321f645a442778bde09dc48c4a7194e22a025abc2e514c521266908d15109239ba47dcb5711f53e3614b8f7f81da17727bdc9f103c229727bcc57b0b3a07e27b5c2631ed534a605480ab0b5d02862f080a09a4334846944f6b84ca00aa77ac24503892b2e2f78ef495032b2c1778a809a43074c0e68d209ed310342708f769ecb13340b44a6785ca0b9c5334e9985ca0aca472cc9111c934a674c88491a512b0e027810294ef2b0c1778a7694e30b9c1728a708da31b443ca40e581ca039c2ee4f5584ca0a4a5bdc96b036a2dea7a7c2e5123d302e2f88b6890831854798884082d305a43d847438c9e177217ac2f50e8523ce60588f296833d547a7846708a22c923b0c7611e3923b6232847111d923ce5a0845d11e53d6e1aa8e649eaf113423388c29eab2d0c47a845b16393d3e474844d12013d2e1a58b4c9e8b145c2bf4f3f821a37825aac6230c4a2d52190c2e706412c16205840916093b1676287808ec30fd43b04f3d90b2192279dc4790a2112662058498920b2d7422e89049e6f115423788fc90ef178443b4f3386ce0f62792c361086920062c7819b100138d628b858f1c691e3e2f7878e9117192c445879497ff0c243058bfe9e4304346e44f078b1e20023bac4550ee906b620681ac97072e0c17649b98b26163c4dc48018c263c1c4004135811604d20d6c601021a133c0d64f158eae0eec3b541ad835a125a5ffc26117fe1a0a5f1c5f9081a13845f18f629e27322c78084f2980f12d422b8c071ddd3c3e07a81289bbf04846ef4e658c4a3992785c66903b1270e28e89c298ab19ec28b8c549e0b06d42a74f0187fa322a0d6c1ad088d3bf61fa84f29def0fdc40e83d09d6b04340964b218d1a1bb23d4c5e30f51271631889c491cb3ad4588845711bd05d60ba8b2108a2239277ac6131dfa19223bac5f30ee93bae076811a981f17846074edb8f263a6a64acc950c6d3b2e1dd834d07b13b167ad84969d6b114c23688ec9d3717e46fe4e7d899a0b746454d739ae612ba73bc02500521062738c0ab09f139b633e87930c8d2b6e17c8ada928717cc4a18f429ccf13342be4df388161bda611c5a309e52d462058c22968f189c3128b4691ef2d4423788f6969f2d3416548a7969e229c5ab88f503022d0a5a7cb4f1be6399a5a7cb3b169e116458a4e67966211345b04abb8bde17d42f88aba9cbb04641484e5788a628d2702c6270c4a28fa701c5f50be6273a6b9c3f509f1347e68f88bf08ae282a68fc46d08a6230a66bccd71486133c51b4cd789b2134c5154c83982a231c22e8a2c982b11bc22a88c297a717845e94be5859a0b3c0438b4c96bf021404382ce96af11bc22a846b11c123ee47d845d08e22c8247dc8e508b223ea5a6c26704d200aa56dc2cf010e2b6a37cc6f913810cae17c832a95b70be47aa8241059d271616585898b1217724e0c2f90af926f622a846b164d216e42d8648935f13843d849078316068a431c26106120b3215dc26106120b2a145c4d91ee9077622281ad8dce1caa05ac28b05a5007600e80b5058506565af845d120d02d600e84c30a1e065400e84c3081e12ac09880b50bd618c42b7813310860aec6458a49130e294444f8a5f097a164c2f1867f0d3e077407a8b8508922b745194195803a130c05a85eb10e606546b588430359077625e8152835b0a8450189871262) (ReplayFast.packedGroup 6 0x89c116864105ae0fbc1ef4d8587c60f7c19dc33b07a12d0e013801701f91c1e07d8a1c830306045a1846908de2cea2b2c5650e0d301e2678c069837015c02d8d84968706045b0818108c62d0a47acc1b121223d422589009b0305b477e4c1b983636044774c1b88c2306a813c5cd0bb60a526a3cae90742351a812c2d502854086303901f8fea0a52185c40f0bde2e1421a8449069a0c2a80dc367170d09de177825b021a117413b42b383c20aca80cc17309f1405e0fa857aa02300ac29581f7201f0f342bd500d8bb2172c149500b832207127dec5210a8d2bce19c8af28abf121c06e455d8aba157a7bfc83506b60b4a029c1d100a53d661c9873a9dcb064c100491383a6244a128c231040a09426c1c0eb1efd30361fa83469617155c6064af387560de2574cae91a860e6c7724ae987260e5c6a44ac98c4a2ba2563c47108d623ba427c84f1b1529f655b8b0b05be2bca536ca6d14fa0bbc5644a6d85ce0b945364abf9c9a340c0928dc894e329c455f4a7b94f60bbc5634127824a049c6c142d185ae0b4267ac8b701f625ea574c6270c522ba22b0c07307c5056e1fd8fbd0ac200a40ad4ccb99963362616c5e719e92d5e2f58100960f179c1548c2c9607179c1548bdc90eb21d42f385eb1606112c22a8a269607179c7ac844f14950b46168816b059529ae17282e714d52b86077814295b30b9c5ab4a9995322b6416f8b02954b2b8455282df160d2e965d2814aa00f00540148374a007132409944218812113c2104ffb8112021c04282cf05a619042ed84ae9fef102c07d8420887310e46cb4fa188e6144242cc4cb06da3e9a422c859108902c605880ad011202147d04d598bc635627fac4bd0531356e6ad8def029a362224bc40d092d3646043808504c20b42438c8711b2108ee25e823a9fe7021c0428ff186122cfa7f7c2ef0ccd3fb604480870af53f9e2178374973f11dc5cf426b8052009c1354fe589062e5a62fc4cb06da317a7f0c027082a1fa63b187e909510c2e185819c9fbf00ac0a08be489cb0f1c27284a8991b021c044870486e70dcc6464fdb8a4a067c55e4fd785ca3cf45a44fcb897a19f2665c39b199521d62f385eb10ea286a7e2c0cb0192327243ac87514593f0e4958a4503362602140c05105020dd27c6c6650ea53e060cd897a9eb317ac50f4f4d8bd6230c7508f2188d2286a65fc3a3074a32fa782c09504593be64f08ec3826e2832620c44918813a862f38a349ccb163c7324e678bea1e42731c46911f9396e0f082b89cab17fc7824e31859212944e244a3833622821a3c34709460f42714c293052e05bc7c6811886ff1d8c1bf84a89beb346c1ce8e909be3132c1b684309bcb0bbc2fa8dcb18563cc26bac16d1ae9374e26284a89b9706d47a64d998bd618bc26186428f63134c3d84d6389820512687c641045134265b8833b00ed33062f78b0c8b1b1634232830a98ab21fc2048f5885670bbc12d82b2909f213c6af4c2f81c6039c2554c178bfe06d47e54beb860215f25c3c4cb086d216642c80fe9117179425f867c90d337d40a68d6290c3005c038484f829a37c2426c19b14a504764ea819b12e502460218906806f00dc107811d01210a160e481c5050a0642417c0e501f9209e2638f809033121c0a2480d80de095a402c3bb09511ff612d82b48fd305b40a147e382e240023eec8c71186136446843f3816e072407680b9023d0d061f9834102b51eee1e687628f67130427384aa8dff032437f806a8cc7133c5c344018cc630421f3c3e708011e7625e820c8e63115444546a3898e1a8a211c4bf01f6108a372c409089e330421046cb8bc6305c2d985b10ed919862f886468a97379421145078d221c6a244c4cb07c50bc63548796855b12e433e4183855a060c178901a887f145c34986ab1f8a14da21ec2d9065910b60288d788753178c62a42e3889e3f0c48c417f84661222085c5fb0cc21bf205bc191038d02ce0438083044e1eea031c0cd04a2100434286ca8017130c1d4400380061ff2004cea104e23b0a001c009000609b4406806100be1fc43d08457021a376c6f082a50ada3f6a004c00b0f4211fc2248003105e00240598827101a043477c88190bd61de436180628167203405b80b3098610b42798805099e21a2031c7a30fc6096c6178f7505ba399a029c0c900d5002613682a31e41000e00184cd001620343d084571fae209a001c82f00060f6c3ee4003901a2064417810b0f4205fc22b84d70012018c030805f00ba1f743f4884f0fc618a421e805317d637246e58cf705c610fc21d8323064a0b7417081d10192322c14d8003104e09642a54053887a1e7426b84db0012018c02e80530032003c2208d07109a04841718d9106460c94081842f05c207440648e551fd600cc372443d80c6018402f8dc5088238a2171c6ed0ee63be430e882682ff203422b806300be37442208e6082172034005810b0f6611544308c108217203422b8e6b001620bc23f880d08ae002c684806300c2017c02e8053104e1e743ee8c110be60f6c427876f0ef21dec3f487e30d861b8443486291a0a0c8c6e985071a1e38c4731842f046a0324171843d02160fa472d902d02fe00cc398486980be21a46cc81211ba53f7642c8b489e43017c79087dc9faf3be4430c8610ef13f4e0f0858281b704dc32e40d581b6))) (q (q (ReplayFast.packedGroup 6 0x28562f98d9288070e442014a0382463dea455c4c511550f0e2f783c293df0b6411648df91be2d024ecc58f1705259e16a8ada926312dc5a844a189de1282466c2631bb9208e0498caa86730ce41a18434903f06940d481871a1d1bb62f08a408747129c6c0434581fa04040278b96851f009c08d8289051e0d121cac4a71e4506ae0d58ae9073a0e641ca8d40835706ac37683a3073e3512376cee1074a34fa0d5c1ab1dc501b60368ed2868f172c2ec85d1208d090e12181c8865711bc11f8f74816f083452e8347149228cc22a832b068e292425e820d14ba28cc2f983471492115405b8a031a9e133437689ef0fb602dc50182dd05be334a376c347149202dc501820d14ba28cc22a85f31a9e133430987790d86198c51f8d6b003a276473382dd0afa17346e9420d9dce233405b8a03068e292425e820d103e208c51989670b3e295c2fe8515142a133426d84d719160b7419186ed0de21a3437986c30a1224c42a6854f08820df40d98fcd037928562cf8a57068e29241068f750e6e1bcc51285751429289628a89878bfa32ca4b3ca33068e2924106832b94be13642fc832a915b136442248858c020df428a81b50aa1209608690288f1f17fc6e542c9859235845a6432b910a37f205bc32b14be02dc528856f14ba0d1c5248571142a28cc26c846b12ce0cae05b8a510ae2167c52b8a330bfa39bc50a837d065629747be87770ede1aa44568553099a0f6c6fc89d886573b9c05bc0b7041b39bc51940b79ca20d1c52480b714ba28cc106889f14be13643c78987190a3b6a106c0b714ba08341ed859f13b2295c28a8f7d0eee1aa472a8930841b0cac10689870ca210f2195c853122908362c980b714ba28cc2f98e510efd02de4988a33068e29242b48a57016e178c72888250656227c52f84d90aea08347ba8a150b261cdc4c386e720da3dda412c56914ae0d1c52488cd016e179c412829d13b206d4086861d144a297c26c861b196e3abc1f98dec944b180c4e085a50fc607246ed40b78ad2295c05b85fd146502de52b80b713b215d450a89151ca20d1c5248f27144a0d54519837d18aa133426c83db14bd3c9e49885e3104a394481e82d9130e164c7938674816f28cc4f7825b14ae145448a85e3104a0d1c52480b705b204cc83686f50e56036c2628a3ea0db102483640b793de096c1368a570a2a24542f385e30a5e209472883471492261c2c98fef14be180c49881a5036a066c33a873f0d12196c2038409016e289473984770aa20df450a4fef89b23fba3c7c78f1e6b0b7421e478f8f1e297a608cf35182141b6512840d209228fa835d033045941a625e8678a0cf11dc5cd4e6f868e292422b88cc996f0d1c51984f11492233422b8f750d8618bc1a38a4914be1d1c3bc8799196e29742f3856f0ad2294452b89310cea261c2628bfd108639ba336c4bb0cd939461a384bd149106fe33a8e511ff1065e0df8196a0cb11d42194f9b88ea046407080ed07fd3b1625c81371d89204e2f088129e7f145472a4f3d88ba3cfa604c61d11292cee79e83228d5f12fc07d86af08412096318862f00de30244f78137147d20867ff8b48868f0d1c70e4723894a0a121a3c72314ba133426485110892259c264851108920ff43918a5d099a139c51f8a33068e289425b8b3b0ee21c4c394887f092a111e1a683bb0e9d0d1e519906308920d1c1b6844908e60d1c1a6872314ba2cec3b7871d0ee21d0446685f3098e1334410882514a2337c83283df007e3e6c51f840d088e042443689310552008c4c3843d012a1c827cdc72314ba13347cd50658e4629742668f9b06750d1e3918a5d099a3e6c26383d9068e02945a183d0a0c7131c2884f9b89ce259e4d68a5e8e47133451982ab08ea11e45128a150e46167c52f8f9b12ce1c4465a856314a1259e2fc89669f370aac23a84bf14491c8e51982ab08ea28942048479142a11242668a570bfa0df47bb87230d52295c6a38ee78ade29426a3c5150a991d8604a87609677304451941ab9a8e3b9a082c62f081e04140d5432985b20ca2477c5db04c2098c0a18f9a91db0dd40258f1c91cb178c2f28b1691c308b411382d7179d237e46f845911d9237e46f845d08d22c4246fc8df089e23820bac8e502ea2c54477845b16754186265843099bf10bc66f4fe7809e3f9a82fc42f0201417614a82970486402a788c4bb0bca18a47888e7d0419416e2fa8fd98bc23f6282cc62904b61a1a5d4c44b17513a0e80785d70f751e6e3cd8f629cdf28cc50189ef1baf0b943254117822e15ea138ce6f1d0609c46eb4c1d881217cc60e47fb968614b47a887faa0af103c1e6837f08693d6e2c78f5aa0ab156c30f48ad8bfa1c7434488ac86770fd419d4cdf809e337c1ba42078116081c03c5053944603ec465505180961cb2827c3e3098a0f441ee504d8c1215f2034c0690af9412e16f82ef15f916de33c85b70a693e366e58f8d1ca9412616c8d98a08f0d141c54a7994ce29e2115c57b07a608aa822cb5b16f93896014824103f13846295900e9a0338448228d01039e3892822c1d3039a33fa708ce1519fa0744708504380863e42820c6290efd40fe6b18fb0a07b132c09943a98b1e0ea281dca3b125225fc33a8a3ca0730b7c73347398b3a1ce281bc36f014940b62db8f08a05717cc51550298c3204a434787789dfb) (ReplayFast.packedGroup 6 0x27d40af8175026918de0cd867504961d243598eec826b32dc2f3824902be23945088663098a210c09a8599136104d626284bf104a18dc360897916320d341f181351245198e2cc86630b1e0832331c4bf104a19f439a8a0f1416198c5064003800623d2386c0030e192f960018dfc97a3000c6fc48ef800623ba164c0030591045e00181168e73000c39c442d800610b25a7c0031fbd2d360018bea963b000c5a7430180060c023dcc0030f712c6e0018d20962f000c6bc42f580060bd258ac0031ed52c460018b4c95cf000c5f2437b80060dea3f7c00317a11c860018720817f000c05f402b800600aa26dc0031de5057e26d86030bce09243158e1d09ce1fbc13085991dee1d3c0af88ec8fdf38742668a0b117e21bc4e546db8e9a395226dc8bf142e1abc50544b789ce35aa126c0fb117d092650484b7098a284436d824913c212dc472862b1f5615a45fe84db1416093450944db88fa3dba126c5fd0812248c28a882512f2272c33a825b1f4509265048a1113c212dc36d88e50b323eac25f8a0f0b3e282c77089f5124602dc50988250f021a2c3c18517089610245c5835906a619fc36185fd1e1a097412f844b104a1fbc11d8f751e220fac26d8249049a3eb236dc4b70db62c5c2cc8b1b0b1e2b9c58a84bd16211b6e25b859915ce23944538a11142e12fc41280b70b1e19e43b986da96232c5458e882510ee2c4258cc593104a2e2c2048a0a929303c4256467385be0c8a25bc8e5104a3a946488ca50b3e278425b8b13162e25245418b1919de19ca25bc9e11d4a324425b8ca5853a0bfc19744b7941a22fc5058451096d32465048ee313c22834507813719223292339c51504b617fc0da86729dc73a942f384c91f620b6c70e87618006141427585990ec21ee2770c58f016d3b4e2cf85769d4b32dc5044ca5994a133c50549b18b26163c4d84cb79422237c2cc80b70b1e209450b888b0ee21b6e7be8cb6896f272c50584b71cfa21ba25bc137096e1b6c3fe4e97a0b214c40a54cef881a2c42480c5e912021734677490180060f34290857b03ee1eec6e78f4705820dc41b18fde86c3103c7a3836106de24026e7c0030f76050453983cd058e045c390809318e92096412862314311f5e0fa87d7202d368e4768f469b0713144214cef800632342908f6119de3d1a6a5c599016d33be807837103ee0af46fe4ae78982139c6e748258b322092480c0030f76050480848e989862b9a412c625016d1fc6261847509ce14323e0c8e912011be64e085c105aa1be40a0813f207d1ef626283cd14e612b420b81428f5f0d84830438188820e023d3cd83023109ce1cb8ea480c3117441240038f7a000c3f8405f8812416202ece971a96073c757401b839a2e8200ccd251a360734696400f854a0cba001c00300be09cc00782d9104e132477087a70f82018402e8ed3003233b40e68cee8033073c0e98da2801f003c00c80fd0036068c2b887af1da6399c3e04ee180be0b64139800f00361d743214ed380c201746cd8ceb03a236726f0cda319de073c6ce4dd188f23dba02fc05f202a3742596c4c31659377e6ef8dac9ba30aac0014c119e760aa23fbc10d1ba11e8622a8c108803113c20084bf1da5017e02f87a0820711fc726405f80be017400c800f0fee106c081886c8fef1fdc3f88de108e6000a6f0c05f00ba2afa004c0091bc12b0e2178ac28c0b181429c48a58812229276dc4b918713b4e227887e9cdf074c6934e67898e3e82732c1f71e5d394612d89d29b9739ec30e8e809b2b1f8c1e08c8a874f14541d34421897e03ec2104c2b85be372c6158dc09ad306745c6cb8d1e8905366b4814d1b29377666b8ddd147138de05180709adb08146b647518ea23bfa5f1c13717c538ae16b82ca91eb3bcc21a4181830223d20c2c1851de92c062068b009bfb18bc2ee8df9882e1054015495d889e11844ae4bd7808606a2214c4291e3d1a965eb8ac30a8d0e9e34986a50d5214ec1d381cf0aa137ce1fb90169bdb0b5c0fa82288ea305141694381947e0e043a8470d810e1c320bfc39b02fd377652684e114592de671b8b789ba717ac0db4d9385f20b541654b31a06a0a6a54bc01d10952a4649a819b1315237651b844f1451235646a8a9111ba113c46b4a9188a211a455148d591aa2a4422e8a9686bb0d744554b2580fe08c47f548e991f62cc422b88e8920323ec4808b2508da2d826c2c3df018e0f626c0c41301f935866f885d715791b5e09b86d69a9f189c31489e69a8b04dc5a84d4193f604dc4ef46f78bc639922dec6411b090ad636c8729056a16f437b4d3f82da051a36bc2df0dae2d42687c2210446151c1e9857a95af2b6456b4cd38afa1b0c2668f74994b37cc6528f74996f167c5094cb385ca32aa3ccc51d1ca91cbe32085108d8b0e740eb45b58e5e1afc36287990b6932ae1918fff1e6131567158a28973f1c1c4624b83917603ec4f14b75919e03ec513470393be1c0c4e445b58b6a3e925a8c2df0ff92d0677d8bfa95c32b847a9814295d317dc7eb4adb8c8229f601f804507c52086410891894db025c07e4a5f94da29f2222c40d09c2111252ecb5b16e912de25b8ff68cdb11343364a5787923f82528c4bd02a929262639064868f170c1a34a3f87d23d62519c4cb1e49139626084e4944b132c5cf43c38c220f0a425c4c31095)) (q (ReplayFast.packedGroup 6 0x25f4400892680c317d430987790d1e0434030812d01ea074c59689288ce717d430987710e820674312858f069a1dec37087790d1e2f4c25c867313ce279445d8b2d021a3c3a075c5f50c261dec3708611054e327c7268483076e340c59180eb1f862dbe25e8bd29647230c59188c681d703ac49381d3064903ae08680611b9203d408d8bc507821f8c59680eb106a393c4f384cf13d10a8e4ff85f50c261dc44fc87130546108645e842113ed0a8e2fa86130ee21d047fa85eb16de131c42185f50c2627e43bb86a9054627d449088bd13be221413b8a010b3e281a5b7cb6f0b1e18945e94ff593fe22847f5c921033625da7f0c8270ba6037c21a88550f3d3f7e2fa86130ee21adc4454f599eb2293246ccb9711b11a8e42a8765181a1a8a615d06913a50ffe2c88fca8547184415183ff1179198e25c88c48277280481c89ec803f007c09d4307860e198a3fec6110ff9000617c80008ec3139c3b04b5f8be230aa222c5f908891f5e2d88b5e88530b5c3eb433d867a10a252bc4c514ad28ce2088a328f1718943c54fd5853a40822dbc5e30b6d3e362ff8f8c9af712f46bd48ef84ca23ba164c2bf05910ea631283a896bf18cc8164b4f898a415a58ecffb169d060e11c81828a332d7c58e435186a2146429a4fcd88e2116447f4b77897a2dda79ec4b920b53cde25e899496031124288818095ff2c0457f43ff88e60ffc79e49059e6e2412576c4bd15d90ffe08d8f9708260ffa762c40d09c23b12731c2f9209936364e984611399357e25e8aaa9a832a7c22e88da96f317cc2fa8a9e94db0d9c26586d52036104c53683e296a708cc37f43819c9e392c6af8e451c8e0e046e4435f81fa00ac1af80028a7b14f45bc4ae782e205bc2be4ab38bea17c455948f791ee11846c641ed827e07b425685db1ae907b609f84ae82770b5c0138013163a2b9c0f6813b017d2ad600e84ac955b148c82744a1898a1282550c65106592a562f88aa08e07350438149b9955a118454a499b8092398a4cbc9b9132e163c4cd49b98b22164c55a494b85aa252a4dbc9b9136e16445a94fbf8c4a164433c4aa18be617d45504fad86022be27d2cef317091be60b686f89f4717bc3244fa18bd23eca7cdc5f30be228c27c3c09507bd3dee3058b3107b53b8e0b8829a9b7f12fc25e8a1e900b36fc26688048f0b02e43c2495d92ba3b8a275c3270c8513a626084e90a1d038e07080e309d53dae24082aa9eb327a417289fc9e4f09040fd4e639a52026259ecf5101c92c663058311163123c64788e6316793c962c990409e3f39c46c24f1188920aaa786c23d180608924d8c62913613bfe813900a96f32de45b6482f8ff620ba779c40f09860dfa27bc0a7015613da738c0a71ce10a4e16c906a8383184424140058c1a0a4c14a81c1022a0012776c04108693b9e7df87929dc7254c22a8954861f0c3c05f4ec3860a0c1c05f4ea589f205b42574e97898a31d4254809317a139f631e83d89c630984341901f1efd37561ec905107bd1ade35b80b6964f11c45934b81963e230422e8a1a963f113c23488c2962713843d64af18c52321256cc4b917c523c622e844f11e12b5e2398b9a9583188c7c34a758c4618945c049b18c4a2bc217ec2fd017d253e26c8fd492970bd458e48e5942e1ff64e5828511ca271448c87710ede1b644f082ef0ffa06b476148e591be0a144e589e105de2b2a45ac4cb05b22baa21fc40b1d2d0a160828a18841b163c21f41ff899a38720d6c2ef1df63ff437e84cd035a1ff2085c10d09c2042a0d6c1310015057e25f84b9162504d609a8a75026a412c560413595ae0b7c56c8a8e820b3b4c0828ca5026a3b4c082815f05aa3664301878d05f216644e088e502da10f44b3415f8b3204d476981ad050a180c31589231bf240042f5840f02be06944bc8b1f139607fc10641ad826a3b4c3c689e1141e272c25e81ac8f1b131c391c4750a210a167698135020a18ac16c903c835b282c50688bf1a3e06b20ffc9e1141622fc08681e11ba9057e0c981fe820b3b4c30181350f1a169408283091ad6167c2cc815f0cc6098418486030bd618ac789840f05ee3d4408c829b050a0a52331c26102e205b4275cf7f0535057e13083090c0617ac315847509d63c5c7cd829b0e463dfa074c26105ae38ac41a8d99047a03a414d41059da6180c09a86630bd61e342618843020a1fc4508897913ea164c2f1829f1c6220944a788b51296115c0af494d8bc6316a331c6631da6180c09a81a517c2112423a8599142225e44d885e3053e2534718c19b1c2d2536412894f129a252c6fec4cf0f391e3633181351da618ac16d903c8cc704d47698a110f1a16644fa8ed30bc620945078d1f0cc602da6fcc4ef191605ac005478d8fe21d843c64dc385f20b5430583db1c621f4a6bcc2ff0879348616c8dd299df12f47ec4cb785b6190a648c4bd141d2a5e3158dd28e4f16642738a9689371c9c24d4c2383c20bb25f5c4831c9906b609b81ac8d171cfc34582ec966b30bc1a24b23897a21da092ccfd1c4204946e14b1f83362842000c2ff00020c0258cc4eb0af9271650b88e7917e117450548e3966a239c22e8b2284932cac471845d163d04d609a8853049123d617c843c91cb308c4e046f9894a051413489c48d83139c37c4135826a2822331c58f02bf1e7473e8ff4826b) (ReplayFast.packedGroup 6 0x17f455c48e98bfe18045b3436591d20d924b5c95d12d6258c225895883c70f340f148d7897a235a29bc37d0a6d34263058295206a15f2673c7e300d121a64348d8e95eb18a43128af4976b12144538f9496a3051c0b5816d0af929be1f1804701320f640558a6e969702240518d848d2b1a547f643cf80560f3c08b4b09876a10c2582c5b30ed9144e2898f7895df14542a749df897e277a34ac5d70d2922ae45583d8958b2d445628ef094f70ec47a349b98be217d44dc4a6b869a2d3a16fc2df14d629ea562c1db02623a0a244c3670911299e02780471e310c6e165831b059605ac7974a6594ca299c2008a709563132c5754aa5960a339a079c13d01e514de28a854d176a14da1a5c5db0695236e82d88da94f314a47128cea85bf2bbc58482df156104d6036813494cf2a9453c82ef14ce2b1254cc6231cd929de31186271695299654c8a7705ca0b9c5324c7f8c5e31fa3b6c5e30ed933e652b84c5016200aa5b9d01d16e533ae1e5857a96b735cc2554a5d96b6411452e84cf16d532be31c8d0907c50c760b9831c98570e5c7484b05960a35fa60fcceb039a33b25edcdeb17b633e260bcd2f1d7a0e6c75d4b8f8a4a151a085c2ef04b6042a582c3a5073635f2484cb05171d1f0648487c097d7418442c84da921323ec4844a85983e2a125dfceab1d4e0e4c7564b8f9daa2efc69d485f971e217c68e81d11d012e3e74e8e6f1ce52e3668e8e9507363a4a090c12103a2377a090cda90242376a5b6ce8507363a1a5a9cb531a4a0e646914b53873a0e9475448939a4e3aac1cd8eac8eff2a543bf47c59a32346c1c98d16878b2e34450427384e60e841cd8ea284e709cc75443bd87420e5c6f3438f878a0e3c1c983bc80db01b43e288931a71242672b890908b62d82582cb051a720e6469a4b05873a2e3a1a5c5d906952a165428ecc95ff019c0954ad787261bda54dc5f9034d1f163e283931a652a4e2f18f5a950b34ec1cb8ed4907320e4686436586ca317a536c7610a1d0d9642c836d09960d941f1804900063f6c04c80ab07a23d224efc4b9169523f6238845911f9271625c8a42927f12fc25c8a1c922312fc51448f98e821d5c0ce8ecb1e891a8e1b386a291c7098452b8b1491b738b454945b78c2a1dc43b987410b6d10fe389843e91b316445e948d789722db246ac51d1e1d234e01f822c91570d041dc4801960a2bfa366c4b913f50ffe31283fe8ce718942f08d12849318ac1b386a31ba5018605b80610c22092446a86cd049219cc03088d708b215c44694727869a1bda366c2490ce6236c030844911ae17cc2c78625161a3f641a684b911b119ce12480610c22235403082490ce611c422e8571150919ce030824908e211742248a850ce612e45cd8a9a8ce735042c786250643380c7ec42778c4a3f62124c24917020182124c061064209242b886cc8493018433983210bea1894224861104ee22dc22c859120b61c9c12488e28e4f2e6c33142498c4a1124308858f161a3f641a684b9172e092422c88f88ce701843398b81089229b4366c8bf08b2230a339c06106421174790432180c211c422e84490c2209dc2b889c484ef17d43128a2f0b1e2c341a68b971e7a28aa09dc19f0a8d018603080b681d70d8c455406180c222e409d806101d61844153832104ee18643bd86e11ff225ca13bc6190ee21894488859104ee09e41b68f191e9215c449e856300e60fc449c894106fa01b2190c6190ee21d0448e811d11422752075c06101d6273435789ce84f3222c49d40eb80c218441538279064203ac48e84c71fb60db42b183e3038e01cc1118848864309e430882a70ce6393213cc5eb00c204ec3128279098e210c4ea89c7104227742cf858f0c222f4c25c89d115ae15da13cc06104f2163c4ea42798c321dcc31285e1185509de5b7893e82772724030c0610bea184c3bd86e10ee2189430882a716a62fac09d827704f21c9c45b85910496222c19088c10d9a2342393c5f50c261dc413c877b0dc21de43478ff91a2225e44c58067025e33d4366c0eb05b61c9c7a4811108433c8c00e42798db2189448788010b22222c82d8d11124a12e449a8727125109de49089f5117a019c2fa86130ef21a3c75a89f882772fac2f485f50c261dbc3668efb0c220a9c13b827913be10842648ce51086234445d859f182e04ea210c2790bd218442408421195e0b5c78149df84ee09e42f485f50c261dbc36684c71086108445d8c170ac6232a210c5f50c261de4347903913c227940338eb484f3344481c8935123e0b5c7d042778bea184c3b786cd0ee21c4c13b842113f109de45e89210bd217d4263884313be27e412d8277021a281c13c859f05453f7e0da8f0f86fa15426e4c59116dd2fae30882a717d5360e2428e4c9887120c6b04b538ae20182400c90f1886247a339c57109050a8e0da8a00820707445a940eb898e209c7f080eb195d01862fa86250c220a9c30987710e260a8c030810302021f0c5ee8a211fbe1edc81c8a3b1b0627aa081c5f50c261dec37085eb125a132c81c89eb1ff2210c4c140eb8766037a030c2a300c2184415385f50c261dc43a08103033a0d343ab874f07763d12030c5f50c261dc43a0819d069a22842c786250bd603ac263867310862f4c25c880100c22c8e458819b116d01862fa86130ef61b8403083249003))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184403081ad127e321440982a1034a086c7b28e0c84370ec40808cf51b5e14cc6cf41ad8b2e39ba0afc12b00c2057c2cb81ac82bf04ac030852f104a18543b8876f1df6086c0af8c85131a26cc190cce51349086e1e68f4711da105472d8284835b04ac03081ad04360bd60ff81688437277c30a8771043629dc2328c851375086e4c58593043628a213bc6110aed06b6308852f1cdd04ae1bf8277099617ac795812b05ea163c31281ad06410dfe13b88731c060bd42c7812b04ee0ef4265858f0c4a3f6430a8b0d128e1dc41a6840f0eae02943b583bb06fd0ef63128cef11fe2602190ca4d179633ba095c277099617ac17a858f0c4a06b409582d91e5631fc5e589c51fb104ae13b887305ea04ac70186150ee21d5c586858f0a2e0d343128fd909723eac3a789e712fe0eec7e9412b84ee0bd40d689dd1796163c312852f0c2a2c347ec8779069a2714347840f165a2e5c2728a3710aa03d4224828511a23e5c5a1810d070e0ef4095427785ea18942c7827706410c766df8ccc84ef0c7417a858f0c4a06b4701827714521b0449f8fd884ef0bd470184bf0b1e09da18ec31d05ea163c31283219b7e416c6c68b6f13a50c7617a858f0c4a0c8430b8fab0639185e2fa82f50a2e18940d6861714510c8617a858f0c4a273425f83208c2f27cc12d88a5146d0bd605b82f50bd622d430b459b898a02c4214443f898a0f3443585c509521d8c0b68f870e710bd630b82f5016d0c7649f832085eb0b640d68c470b3224445e589dd14520bd452684610c2a1dc418e89f303ea37b42948bcd012e166c4a5431d8db2178c61c825b087e290c43585c50b861eec807813103b60ae217ac599188e0b642648aeb0b8e170c2ce82f5087a0c7470e45138996103c1e68b4f0fd20d3401285130a69185e30b80b7035a380c2cc898b0b2633ac4398fd9138a2d3c2cb834d0f56296a30bc1ad0c2e02dc6df8599149a28a423086190ee21b2c4c5863319091b2e52684610d95185e30b81ad016e380c2cc899f1486237451486130ee21c4c62a87b6933f18c416a8f030b8a14146e7832c8c2f06b430b80b71b7e267c2fa8599149a27cc4c58a2908c23c924cfc9731b1a271c4e985930c522dba30bc0b70c22267c49f8e031a9e3f642c988b712f6185c4bf499f89923d1c1558d7f0901265616c820d0eed14c616c820c835b06b4308831705ba0ace1528328835b14c45a281ad134214bc4cf82b3132a26d635b8812835b2d1429881ad134321cc4d08f310ee2188c2f18dbf0cf906b679887710ede188c2f1899f05662684445867d1e6e06b425e89b4934314bc35b42b39e621dc436c86230bc6164c7e580b70566274a4cfcf310ee2188c2f18bdd1342267c2c78fca97bb3cc43b886230bc6164c7e589e8968b13242988f310ee223e405b49bf812e0dac0ef4429879a405c21485d71b9d0bd60fa87871be62f3417a4995897212f44df498f932a263c4c98461171114c62cb8bdd0c5a3cc43b886230bc63a0416c8dd31d1214c45a2867c8a633a045ee82d91d1218b46e98f310ede3bec3bb86a91d223a4c74a87b10a62287a74ac95d1e7e1592298cf310ee21c4c3b78efb0eee1aa43d8814b148e24ac2988e549d2728f479f89289d23274c3d889d09d1321ac2e28e5a9d032f7479887710c46178c740867d128e39b46df4e818b263cc43bb86a912e6261479f890e97bb2f743088e73854a22525eec5970c463cc43b885e317ba19f43a086110a5e12e481d8e6f89923d1c6bf85769cdb103c72dcf6514e52f762cb85930c2225cc72d887317b9396e4c2890f1bca25d25eec4c90f4633d4152810117b9316e1aa8d6e9683009c0a245b797722d0439f45b18bc216dc2d985b118b537662cb80b68d97303c54886ca9a2f249c4be8675146133ae2f586270c52290c6ec89f2920332344804beb8a2a345a536c4c914d9149e1b68bea82ff07440bf41978a4e065a558c5eb156114a62948cea8f5f10443d74ae180de2b82002c2650009395e2fc8fee9c5b028c74b449b8972126a480c62d1201343e2908d0e8617130c18540e384d2038a6e1c2ff1ef52e166e1834882ff0fa40bf42c9810a0b2259ac4c3166a2e12712ccf50b261f0a46dc8db17a523fe0f089e8914b178422788a488df2f0465081d318c106560ca845508de23fa6f5cd7509f116e62dc8e54960b1f5c5828fd8903b2bac05b426b84d62072256c085011212b24a1c46512851eb66ee87ac964f3cb4386445d964e117422c88ea964f2c9c4814d8f93ca348e5a489f897d304043128fe317d126f605e8f82866f0cdc6918d188d4b26f46c78b3281cb03943524de789662f4a0cbc263032d377e1fe84f89bb73d5481a82909b1f11645b14d7f87621442534c6270c5229a269dc25b0571336e7448d3b03a63ae2666cbcb1fb12f0e4128bc3199a0e6c66d422b85ae07d41154d7d8c8208b253bca7708ca20926b9c3b108f535be232814a9a831304255428b88ae0a2a059c08310be35bc059456180e60f721d9c3b30ac134e62628fb09a5f02543dc430f86220c3a2b0c6410ac134ae03982289a4b1bac1924d23866e348c0e68d2a8d171a2c4504d1d85a2051268dc25b1cb526e64dc8bd29a2f17fc0da8fd10ce92d9e3158193179d26e64dc8fd88edb066c3b646db8a2e3f1c36d4ab9878210f2474c8e91546) (ReplayFast.packedGroup 6 0x46c5ed444b88a2112c46345b58bc616d2360c0150e95188631086c11a160e6468646c187360e7473446219cbe341c1d28e6089ef2d4c4494493890e13c21c7c2f30f990e1602883dc870724cc426898885632a4452a425798ea3c7427b424f802e203412780770c5e18b400b802700523ce458b838e849f1ff400b880d0c5e1884315862d0c62009c01486fd11ca15a40e38333128a093c5448939151a2a3c545858f0bee1d7c5e783851f0a0e0c0e6825705621b041e28493150d093e00b880d0052071c1998a130c622514315862d036a25441778f99049d25165318945036a2b4a406c03f00e21db60558cae8dfb18bc318856f16561db437e47fd8c5e18c400b87fd1df21bf6315862d101a01c4368c5631a5108ae290822b1f7909d62fd82750da21bf2231c46313bd33de7ee8dd68f1f0bbc3c74ceb89960402674c2dd1095339e1308e2a999b13140994cb18bc628425c6cb8d1bea0e941cc8d188b5716ac58c85ad017d00460088e36966f185479885f1166d1bfe75f8e9f1d8234c475b803304660e5c0e886fe99373acc4fa4c278342067c0154b11853e181c154411596220b4a079c11501e52f767f589fe97970ed4022416f8c061f8c0b78c8a97770144025822c9763067405b4afd9a6e34f42488cfa8a7b2bf429e8b64975b17bc7ec445588aa355227dcd7509f51d0e55485d9202d12ee22584d9097614a65d68e9a85a30fc47c583d884370b5c31885e9085214840fa8c9b0a521464588824715520b4410d84b10e852dce26488f8968b11cc80d416f82de339a589c76f1df61ec22acc55917e92c2673b818a95fb14f45b94a038236400400980a71e35049e7ca812715fa280c67b4afd824e33a24aac45108ae255201cce411aba38ec01c8e3c862702a405383131e252b76039822c921b0e646964861871a0e2c055886086730ce41c548eb91d624341be8902816b09843fa80b495ab09947a948b5876e2c22213c5cd11690cf6213833d077110ce7e78432958b0eec1e24a779b6636bc1c98db08eab01c43aa8eec90d321a44388393029b05346fd4a658342025c4f7413b8a4a04ea1b9c5d706e6136a519c62f098a2ff24efcb891ece1eda1a1c71906820e2c1a184a88d03181c34049c58c4e37f24d5c4c5079a1fa24d4c5f91c7e0bc40d349a78726154a4d2c1c51cee402a1b1c36306e22c522dac5e514410b7e17284d305be04dc2da41918c7e12940c849a1926226424cfc10515f92666262894881a30254068466789b217e45dd8666932724a40cd897e852b0a1c7c78c03052a02e408c49918c0e179c77f8290931f188c56e433996860ce24c6c02504c634224a5c137148124c63d38f5102310d2613082f31faa0d22488cb43146523fe27783da91db11d47b7485586aa215245ac5d70bb638a2175c409089a0baa452cee71d3521561be85fd10fe1c5c3548d46909709843c347ab9d163a341cd87c489db182c27646d589861b5200fcec3003d1db609b8ad48ed7132c1ec470394e6403c3dd8e7102da1c3236ac40f16b51b3625f88c08d97188c45d88c31d8a2312360c5e317611a0e00b840f09ca0dbc5a79037008e413a319c60b061238c230bc03f07c5166e1dd834d1ad1144e05c80bb0b5d13b6184868288b31b546c0901a888b0f346d1443f89da3eba1dec5c9184d0d860148cb086370f347d242e38b261db216fc13712610b2625f89e2835b0b6421f412b826e217207fc12b00c21664297812b01fe0c6c16f8061179618543b7877b1df606b416b81f5190e14a41648a4d1af62c4404b8dec859301840fa852905ae0b8c1b08cab1af60b7416482ce86c31ec44fd42e385c627f20d6cbcb03590b8e67289d285bf04ac18d80ff00c213142cd83cd0b2e2aec30a87710ef21a6436182e3081e212c7d287bb099a112409883df01160b7c7ba8a4c85bf2d6452882de85c704ac18d80610b2e2aec30a877b0dc21dc436c80ff0b363d1c1a6861114ca018417189f3140e2b144ee42e39b7e363c5ac82e309b2287a18dc0ff025601842cb8abb09920c6c09e81ad835a1852190c51514290c761be8459088906b63b78efb0ee21b640d6831d064233946a289f2864327744e38b13139d0c763818a0686370b5c0fa88430b3a171c18d421b83ea0c6a0d6c76f1df6290c4e88ce513f504f628284c9079a10fc7a383df009602541108e83022e04f439c40ff81fe04ac0afc59900c103fe09580611796057c0d680ff1316132c30a87710e82164c10d851301620d8207fc1ad02562f2c0af86150ef61b843b88061063a03fc4b9431d8c4632147368946835b04ac5e58061035a185c7a3834d1316164c51484bf0b6106b60958bcb02be18543bd86e10ef21b0c29781ad063a263c07fc0ff12ed0c7603084c5079a165c1ef8d850cbe02a430882a1034a0724424890e835b188c2c9831c82bf057c733812b00c2057c55882db0a0a0d840d6898b043718543b889c5077906b609580610a0a2ac416d83611e621dbc77d871d0436165c0d6421b9e621dbc77d87710c4604ac642821b19ca1b3210dc4b913a106b60d68321131906b610d84590359086e4d38ce5132106b60d68ce5135226ac7b489a6835b264c4cc8f691321057e09580610c2214bc0af81ad0436185e4ef86150ee2262c1decc8506ff189c521421b9e621dc409586230a5e)) (q (ReplayFast.packedGroup 6 0x5042cf83410aea041456d829f0fb105060f6818d027e013c262804b003a0f241ca81930f46024c030838317ba05e426683c7056215d42b484f90e46188c4228997023a09e449c893d1276250438f8896812713140c6813f009600741e48395032607b40bc8c0d099a2cfc04982dd06120f8c1588b5902820e0a027c179098a063409f804b003a0f241ca83c702fe013c59f830907c613e4155905f1ab50506130862f0aea181c17b85690a5a00543968b5b0ff62922027c17f098a063409f804b003a0f241ca81930f4607b40a083e30d4e04540278d5a82ff05e40c6813f009600741e48395012605fc26281930f461a9c7a582d28127012c0c6813f003a0f241ca8193078e07b40a08261167e0c247618d290126065c306855517c905fe0f6818d027e197c02584c5003a0f241ca81930f4605043538115008e0a7c138884910da22ca0bcc4c5031a04fc025801d07920e540c987a3078e07b405c84a102e62cfc03085af0ad20a841c18e16809707b40258141898a2d2a045cb231191012e0c681ed098a18bc6c280a90282167c0259055038a063c15d83090c16359c0c882d2809707b40c6813f098a0f7c0a08fab07b2012c1a6865f0116234c0988d01125a05e434d86e3176105e6528892a828313140f6818d027e36140f8855b028212a441d8e2c828313141ef83d9009606340f6813f1b0a07c42ad88d30282155c2b5854915e6030432f862f094a095c321817f186e30a40bc8c6518e22e84102839b122505e60e68179046606e480486c704a230920bfcc5d173a312c62c817f1889095e31f82bf06f504fe26283cd0d2a3a0c70885990af60f3c09f85d70e7212a4049825683e334a46c241938c7e171c797418d83e218fc0c683cd003a30340f683c7048218bc0fd81930c9a32f20f8c18d079a13140f8801d181a18bc0f681331ba6190c1de82bd0f66259c43182a1051a314215ec62f1ba613140c683cd0c8600741e38133057a027c155856b09010af62e38dea83e3129c00e418d98ea13140f68d8503e21314317864305821d8c207841703da197c20a85cd057a1e8c04380ab012600ac1ec8dd50aea07dc0c6856b076235fc04f828d1a0225ac710428d87063f0c5ee8181096d07c663a85c50ec605040f6865f058e13142f380871b0a0f6405480ab012607c42cb81f7051a00aa0f8c63f065a17042f385eb098a0d6c0fd802906ea15ac6bf809f18423f0c1c18bdd096e34044ae41ed898a0b5c35181f103da1f6c1168225012a1c323edc1f1098a0b5c317864318661a8c3ed821f18e91f6e2e382d7190e08a471580950e410a361ae857684d30a3480541f18d460b5c262862f094e0f1c134864305ae171c6ba88351e5e1fbc04a81f084d31a8c1e483c7094e0b5c012801304d22c746ba8f2f0fde025411684c50c5e30cc32b46a3898a12b4214801d098a18bc16b8dbd095113560c08db483e30b5c114822d07c607c421644d183321a2a170c0fb1399019609b8f7514a2134426a8323064a0b8410980648c032c3405b45fb88e6299c80d44558be611541dd8f48896f1f6c30c82dd19a61de21a2c047126d038e25b8345096e038c45c858f0bc614dc46885fb0fba2a6225bc0e3097a180446340e38c8218fc07188cf0d4612f425c88c7118a12dc42182d9117622f46598fab11a11a8e07188cf0b1e204c223c53711a1038e2c786250af2178c0718447118e14dc468867d0f263a6c46144478af2038c1a2c58f0a2e18946ac84471299038e303863f0c7614bc36684bd0972231c46288ed08ea103c3f88b93068a23440718ad4896f18042bc86cd0d4612e44628b2b118622fc2c782db096e234407185f91522232a300c5790d9a12e44628b2b117a230c45c80ff0c02233c3f888d105ce2852595c0b70c8218fc16c87a3116e22ec0f08b230d15038e05b84bd118e22f45958a1505ba0b9c17288b91176183416b88b70d9a1cec4678b9308ea038c1a24b2b8bf2230a50ac6410c9223e43c945378b3202dc2cf88cb142a15d445f856f1192230c2c7851d0bfa0df429b854d16461d347e3864111f128562cf88cb119e17c42cc80b70a3a233c30a87711656231c31288c3182a285445f85711192163c6f388f89657166405b859f119617c428e86150ee22dcc4648571117e28544614af9836a187c7134ad3836a389a548cb230a6d1cee05b8e351161138e271873a951f0b7417382e51172212c45d42af9f4632cc2c082dd1176076c67341e78c22165c15480610c1a22f42cf88d11e621dbc77d8fa319660b7471888ba819303240f38031055d2a368218adc95170a7c7134a89978a1f8c77584aa950f0eac7c54a71874a39fa531c927033625f252fc3fd0ca22be24efcea509e103f652e80ff0a79039e08080fd01ce10c24a8c0e1158523967c48767083120163058b31191519862598635100a1982126c24d1411225e226889691a71d8c41d8bd0877f18e447283bf0a8a32a21dfc63111ca18ec31785d10a8e0da446983ef077d239631d88e5044925161e883d891cb23940168571007d23962a2863907c50ad6269813705690f3e0a083ce912718bc2628c32909b2e947d4480d8f8603fc5ba47fd94e203fc52f43798722151c0d5852306f11f367568ebd03a235220c2c55b03091d7e22d8f768e97212c4f546fd872221847c5838b004e) (ReplayFast.packedGroup 6 0x9c452380b70a3a17a404e85f1130215c412b8a0f04a2184c3b8877703c21aa45c289d312563f7c5164257816e02741388a470be226042b8825703c21dc447d861284af283c2f4809d04e2291c3088b8510e6274c4958f89091e229c516847b071606d460941e18eae1b6428e85910c4a17c42f089e904ae39440f082b90d0e160c0988137080e0eec3b18a38813b29343118271148e17c44c0825d148a164c04e8fd9069a36fc4a3804f169e079a12eca4d0c4609c452385f11302097413c80b704be16441348fd884f3293452385f10ae2283c30a876f0e3a3d1c51c8a2d11f63da2138c59f0ac624ac4c08a45149a17bc71a8dd883cf260405b85910c4a079c6df8947148a02dc28b898113d207842c884c3081e09c43ac858307763bcc21a8a2d069a17cc3004271816e1dcc371819d069a1a745cb425f930202dc4f481e1149a097c2f78dbf128e09c4522830b0c2a3bcc78a877084e3260412f8dbf128e103c52680b70b220d946f88ef308920eec48c87710eae3802134c04f128d097e05b85911026293212ec34d06d20db45078dbf143e250c516425793d235e44c085f10b3202dc0f0851d0b021d643b98c830c25094622486110ae23584453424593d214bc1228d791302166405b81e11f861a2a122c611148e091428a89e90c5217c42f088111016203c52688410ee21ddc3b787130d523bec12885930b1e260405b82d9035a2ac451c8a1f0816316c1a983590d0e097412f86590df605a44d784e30a9909463ab8611048a0d344f485e11db630e451c8dbf081e2d3c33080b6848b292c40885f1048a164c30a860113021dc416c81ad0e262ac40c08eb0848b027452542058b3e291c2628575141e24ac102861d02fe29f40338a2d06860df47af42059e2e24ac2ba8a0f0b3e291c31784c5026628b41a1837d02fe0ecc7ae41f18b4a180c31785e705fe166447f89a083cf3f642f98a2c83bf17a47954193809e10820c7cd6106da150c21b87e101cd05fe29b80e281db0bdc1848261021e03b440240e391a2038c0c988c102fe233c0c788bf06aa230c7ab85f90ad2232c458837d074e1c5c3668cb4831f3eec0c740e381c6233c0bf88c90076231c468894f1185038e071856f1191038e2ba88d101c602dc2cb81de81c7178c2c780e3207a366431886ca83bf22fc0ef87dd118623444638d1f0996232c1be89a9016e079c0f6c3390c3a391a0f3c7af07163ba4278804f0635077e265803b119205fc39188ce8327232401d818e8323168c3dc84ef1699063e6df88c1118e191446187dd089614a20bfc61102fe064c0bf86110322232c05b859f11a2063c4ca8f3082ff18440bf818f088d05fe223817f01fe35e44688f35062d06e60ef840f165a0d143dd4197855218ca0c9c8cf0322079c4654191816e145c2c788cf01fe064445e8dc10ee21dbc3ab8efb0a6e2344157818e8323233c2f880b70a2e163c07f8f091b8206643b887570b02076c3e988bb1846082445b418f919e17bc45b873b119e063c45e88b701fe3cc43b8838f11762bc43668e6d0cc5063e18f88cf1e621dec37088bd031e2d2445d418f9e621dc431188b7190a013c331418d871e03fa0bfc8bd151e0c5a0bdcf1900e622aa0bccd6b10a6018209fc79905e23392088c5cd0bb6104c14a40998b22204a049c5450696309a01dc0991c3a0aac01d8a6d1f5615bc2b8817b02223c8a01dc56f1c3a132404c85e9027e158c01d8c7f0c8617441df8547067607c201dc099027e158c01d81791a5215c47e08c5f1ed500ee04c813f0ac605e4694863b0ae20aac70e87190a0a13242f482031e52210c01f83fd0b5e1c84122803b0a8e024c154900c81270a8404941798ae23c641b68f6a827f04fc2a28f18827f05e42648099044604fa0bcc4c9013217a432183bf027d04d602782da822b17dc2fe8b6a8133148404c8abd0ae215bc7b540998b3238742f484c915d615147a38f190446012406e809881d7285c59b876f1df628644d78afb19662b3a049c315026a1bfa027c1ed098a18bc02581a518662404027801d0125013e262862f009607b40d28c33009e024e2a28764809f0454262862f009607b40d285e90f4624047c48089078e0e5460685430ac615bc04982610bba182c73884f90f0a013a049c061091e024c1508a5915a603aa0a0c651203104560f6804b034a24047c4811502820e5400e414183da012c26281a512022ad4273813f8a8a158c4cd83e2822b15143a7404f9d862cfa025c04b1202131402585e90f46013c2b180610ade2964150809301d606d482a8e2681d701844ed409380c224ca027c4c5009617a43d1856303da013c04981f109da15bc15440938096024c1b880eb098a32ec31785e90ac607b41e3801d072a303409f8a5f013e045209fc2610612182c2c481148127012c07584c5197618bc619856303da1d942a38b8f078e00741ca8093015234a40fd8ff081273b0c32a404f898a012c317856303da08f40278093027e35ac0f8413f8ac613142f484a5027e02a46c2413f898a18bc805860b03e1024e025856303da131459f830903e1013e11e85e9022200741ca8c0d167e0c14134404b8c5e063409f804b079200741ca8c0d0326013c82a8261167e0c142ae8268809f1314317818d027e012c00e83c9072a064c32187a303da013c04980610706))) (q (q (ReplayFast.packedGroup 6 0xfc03a879f2086218405481c900720d0c0da81cd153a11b46d043439b4e36a41cf8da48677282c19d8a311ede273c0da8a0b00ce0d0c30f8cec8687282c0338f6f1462273c0da8f97068625f4335803b145d0d0e08084c7187e2ff219dc045007e01d43cf8f9110c2029c00988691ac61442199c0450f3e10da18dca63145d0c5603986bb04590c161168043103d0786182856f03c228bc28a89271ede273c30288951a2e1cfc3448e5485c31b6c05b41e18aea0c1417086051ede078448e8923066605fa0f0c1e1062a069a0f0c6051ede0c6c0f084d90aea05fc311856f060a18147b7833b15a6225425e828b12e6321439a433b93aa28440da837d08a63aac38c8eae83c315d42b783050c0a3c5c7b78a1913ba29541be81b517d607844c54333821a0df422d86fd1bd23e5c6dc431b84860cba18acc190a210c163028315060a418c511431582ea0c5478b860514b60c145118f6f13ae14e42e485cd1be2132c5278bfd0bc626142c984bd0cce395c16a89ec862b181451843058c0a28c47b786050a7217341708f1714b6275c20d817f0202043443784511b0e133426c84e1178a069c6a08a3c85c30c14170860520a50c1629c80f506090b8629c80f50b9a0cfc18582e11ede415471381b512490c2e07d817e85c303d429c85cd067e0b82182c5cd067d0b867b782bd85c205fa0cacb551f562d1a0bdcc83007605ec5c088fd057905ee5c0817b032a3f3415ece6711cd05ee0bd8c8285770b5c43182bb1ad605b4593417b8b1e2e040bd83050892204c37b834d1746104415e8e6708b90af62d183d10e9d05ee224830b089218440bd8b9b0f823eac18a417b898a1124308818111be3eac46e82bd11e20da42b3817a857b189418282bc862b11242078b97173637c41a688e708ba330447e430b91e63f345cd88e6860b3c4417bc4bd034d0bc626482f10c9a143a178c4c91f7218ac17885c7168a3eac2ba8f030a0a1ee405489a51c3a1d840d282f716020aac1d9859907620b4c3b283bb125a0c143b8892f016e0f147be8382860b2dcc05b42f185e218fc7d5862b055616641d88ef70ec90bde264857516ea414c3e185f11602184c2cc877116e63f8a178c62b1e0613247dc857519760aac3dc8b4507620f642d184c91f5602a405385990a1e0f443288aa10052009c58182a9038a397440642d39bc2307c0e981d11b3500e601c8e42858f187442442c1914202da15fc91106da064c3b540e781ce10da15ec58f17590abe16c83bf1ba50a561e689df14e50a3607d892484f72afc0bf42798ece404a064c1d3019109c607d846281e7105c07941ad988e06b2134cbcb0ac1097e2f9858c822b17c408a425d898a10fa129ca9511d1091637c8d3e8437020c69740b3810e02ca0f6c44f1839072e646821a83672dec55741b18a8a0f5c4f741a7826a03a40ba8a4b125603544e980ff054a29142b18a47036a078206ac175149603a40d380d5148a0e3c12240d58ae204d407482d9151a03541df813481ab04d40748175141e0b6461980d513de374c1eb848506f1035609a80e905b230cc2598175118e24ac52581a7141e11c40338a470be2184c3bb86b10ee21c4c2f4831f0406202c40781990a8a06140ec81d7036606c40e58a1f090a1f340d58bf91a8603341c5827b06ae0d3c1298bdb0d8e035400641cb826a348407441a78ac605d452580e90b3e29347988777026a0b645228597041a02da0bac8c70ad215d409a80e905b2069c7b781cb151a05d20e5c48f039608220bac13501d215a42ba8a0f1256019c0d38f6f148e274c0da85e705b20ccc6938643099605d20f0c3290486389a0d3c0e9181204d2074c0e9148e165c0f68a4b034e02dc0748a4703c2158c52288fb0b1e189430c8bd30ee2251c3a0819d069a3f920f0ca0f1b7e287c54981e083db03a42b48a46834f03a42b58a4681d3152407481ed149621043b78efb149a27f471f8cb313d2013c6ee413f85ba339a074c1ed149a17dc2a48575141e04fc303856f148a097405b825f01d22fec3ca86f3034e28b2074c13505ba03a47ac425f941e36fc5498a1e84bb04fc0f689fd04ba04d416e884b1eb1097652682058bee2cea09fc205143e27f40f68a4d13a60b9c2ba8a0f026a15242b78a45125614541aa813f036a02dc12e8f8d13d10976062819906c23924247853b0716389c3a48ea30c3a1acc3628ea6840b274c4fe8575141e07b4526856f148a24ac09f80b70c5a28b409a88850ea640f433282d70f1e27a20f6c25d03da15d450741ed84ba08144a38549145a0df412f8a4504d2287c0f6892a84d3100c42a41ed8722132c0bf8a7d03da019c22d8d0c84bf15bc12ec599149609746df85f10c2a1dc412f8a45016e15c428e8dc7141d097e2f08599016e1894689425d949617c42f0862b026a097452285151b821dc43ab8dd305ae27a42cc80b70c02163c1a68c39128e2cb43e48ef284bb04d44088fdb06da15c41b9848320c1095e17f8df683cf2db468a4135826a291c0258a4b130215bc2ba8a45141e24ac28a86750e7e1a244c38a2c83c3158c5224135809615a4525409d84963214692404b930209c45238135148a164c04e80b703ce18942f88dcd1fb206640258946826b04d404ec599013904d604e8271148e17c44c080b70c4a16440f08fd90966251c09a8c9883c3) (ReplayFast.packedGroup 6 0x40ca182c03f060908067728e7704010d5e30e803886a70a7417f8342869311d401c42f194860bc41a48105069715d45204349941a15cc52042f1941a0d242b882f1147603fc6bc82f712fd0bc601d81050076167c2cc824985e20924080434986960d2451d8d4f0b3e28f42f88dc10ee2166405b858f069f3f6425988f8869718442cc819700c10d262b88a0c8687180c2be898d1dea376a19fc03b0905082e2c583dc840f01e4103820b1cf50ae623f84d483c307845eb42b7828a40942e08d3884d32a8c5698962842f1fa42eb857a83e3051c0a2801304d1063e04a87d482af15c401d88a682ab0aa404040d79f560602040c101031d01fe3c381f505ba35ec3cd407d897a1374281407b8102035c03d87711b82085a03dc07b00fa1a6404080d70f9e01fc01d88150b2616644188813009e0ae203fc0d70efa012a03dc07d02ae1a6403d831f00fe1df4074407f85ae0204316882680fb1b64040807b00fa01fc3f28b290b3220c2040c08101ae02dc0aa878281030adc03e807f03e222bc03d80d71e621dc436c8b2910ae1ca445180810076013c44c885d11190ade06b82b702ab1d643b98154856f035c0f882b710360cfc2d985bb0c2a1dc436c87290ac601ec03e808100fe22a474c8851009e222424e887a867f020403f858483e320542cf881b03e21dc43ab80d700f60c7c030860b007605ec15b84b711310ade040807f1989085e2cb881a80f701ec06b8f311062035c03d859f1b82206a03dc7eb0ee20adc10b81572092205435e807b00fe1f3c2c986770431055e3fc869902ad085e3b88757042e20543c180b70b322ac406b82d90f9e164c41882b910250ade15b833f0ee1085e3948216867f0b543188729009e374c10b42f385e610f215bc771056e00ec3b880d50d321df210bc07d0102085a15bc6d900fa01fc3ef8d3b0fc9085e3fc8769100d07c606b815582f6186206bc1f10fd60adc3e787bf00fa01ec03f824b01ae085c31a81550d3e1bc47fc40d781ae1bbc7fc41dd899e3bbc20685fd06fa114c0ee42b7856e01f4040807b100e1ffc206849a857312e440342b7857220c415b882903e23eac3f287eb02ea0b5c3be8d990d3e1fe43788789067d0cee431849f1ad50ade15b833b1f56069a19dc2b910610ade03e807f0efa1a5c7fe82b705ba0cea19fc77d0d421cf464584cd1eda1ffa19dc2b9105220c43be86a10e7a322c26687ff1eea115c0bf42b986760ae416b833f00fa01fc3be86970d423ff439e8b29108e0a2c3d2433b867607c409e80e8867702dc19d81f1068601f403f87e516521faa1a1c6dd0dbe1aac34f87830efa205401d81a6867f07c43f5433b85ae0ae6414833b199907c60f882b910510cee0378652860713245fe42b9807211d43fc81570d361c540bf808d0ffd055e25f807d00f60c2c0ab41f183e20c0c15c87b503e20c0c15c88910102301c44142b9900e0ae401c807d02fe1fe423b87ff0fe61034267865d0e561b9c3af856910350ae601c844906161f1a0f8c1f110520ae42628de285730ae451984c5079a36140538f1f0f790ae60ba856f097a020403f8d5684af164405b41f1860620a425e807d00f601fc0bf81550d2e3ff419d87e50572096c12c87df04ae0a742ad856f03e10cee30182d5069227046cc87df099a1fe443787fe864f156c77a430382ea227217ec7751dde04c41dd874285ef164c17e819b05ee16c41a682f7034e0c0c4ae8bd30c4e18a4494804f123d0c0e18189290c4e21dc4934303972e11245e986251e8e02da17ec59305ee2c1217dc2fb05f90b8e2628f2a859f0c0c3dc4271971a13dc0e681cf10be243419b42698a322d04167424d929627c20f0d031045902be05781a883931eac3e283a11855070e436817e831f2dd46c54189838a300c5c7417d873210e2092c565096e280208ec51505c5046e04587c319ea066c146405d8312061c68e8f4080830ebc0be40398556046c020805d023601cc01c817f034e115c13483a30871046e7b7805d0fc605fc0938ceb007205fc0d38f6f00ba0724138811d034a1f8c08d411d831e040202ec05d098a18bc0d38b35020204cc01c81e102fe115c1938c8b1cd6136462a8d9680bb00e40bf81a7039209c47b7805d1f2e040436087011ac2010408dc457024a1fdc08e404180821e7a02ec03902fe069c22b805d00e639ac6ee860313822d4421c405d807207840bf81a708ae07241388f6f024e401408d9001191600943b380b91bba070c02e41c99ede0934265833b1572072219dc2d90aea2a32126c03902fe0aac0d384571466179c7958bfd1bba13c4671412182fe09340908cf284e300e40bf82710676115c22d892308b217ec0d3433b9ede24747b7803904e20cec19f87f702fd0cfe775833e86773dbc01c817f1f2e1fdc7b7891c84e309c401c817f12aa0a340808d9684e305fc01c8f6f124a247443784cd1c1900e601c892684df0a145048271141900e62b48038808304040208458807315d401c41c98202048e093817e807305fc5058a311ede019c01c89cf036a09bc022807510c2280c05481c9177e048c6e2426f81ea3dbc67f81c7004a046c09340399416019c51881e11ede0cec01c826f0d82071c1a181b5139d0d0e5058d2708da069a137c0670bce33cc137846d0c362a740da8ced07e6049a01cca0b008a)) (q (ReplayFast.packedGroup 6 0x1341df8071006a15142b1803b0bd2016403280e9012616940c480b10142131452b85a303ca413a058c3bf006a15142f484cb03ca0f8a050c17b0c1602c412c80b7024a028425b88008163182c058821b1dee0f72058c60b0815024e01d856f00e200d402680650a8a067c0d085710126131452b8fe5016233e430b8b1517a202cc1548101057102ce26280f501e62d6c3ad80f5176a05fa049c05900e200ec2b7803500ca15c404980eb0165024e0cf8859011f0dcc0914065809a01641df85710ade01c401d82d7009e0aec0bd8065036e11ea032c4f11bba0aa476f4059809a0efc2b8856f0076016416b804f057606dc453847b09e2297473540598ac615bc52c8071140a27c402c8ae914c101662b780350ae2285c01d81a71056158c52c804d0a86067c0d0860b17ea28d41be805904ca238c0498a410776077202cc05910560efc2f48be50bba2d44126837308f6383a02cc4490a4e229a026c56f00e200d42b1848f0542389c090812700e200d42a285631e8e013450089d7147a1b5c4f6404d806a01c42b1848f0ade0a847138059009a248202cc0710ae200d40d0819f024e023c2b7803b0be218543b881a702761dec37087790d8615147a38563091e0a84713805902ae0194265848301cd019653481a70e261a642f08dbf0cfa271c4e6806513a1055e0da8c9f123d04ee224846108d6149c4fb892315062d7c566408f806a01c42b1848f0ade0a840478e26824f01c40e580350ac6123c2b780710542389c090c061011f296401bc9db036a24ca01ac03b00e200d401b85470456148c0c9856f0ae23d241548485114e393201bc36d0ade01c42b8803b0552055c6c14035824e158c0478037024208b4113864103d600d41ef4127811e2384090cd7d07be0f3477e408f8ae215bc2b1803b011e151c2eb83470242048e2418df08243023c09d8571007e15bc2b1803b090606ac49188a71dea217a047c571024200fc01b856f0ac601c401d83d707a6120c7c585131bbe2524093808e82430efc2f48fbd07ae343c32140378ade04846b08571007600dc453807105423932090c5710ade0cfa01bc5710ade00ec24185710242190453e81210c8215c42b18bf50ade01c401b81231246049e1548908806f32ec2b7803b0ae23584453860b0ac62fd42f4852f024e248c0d58b8d182e0d8c2a0837117ca05dc01b8aa5012a06c63dc831109de359a093ccbb10be336c11e827d044e359c04a84ef0f71048e2b7803b0ae2358445385a50c160efc2b185e9134a217a090cd610c1616941df85e91ec21664100822481d705a40d384d313f632cc4f340b387921dec37087790d861dc438986991b7e0dfc5218a29034e281c4f9882d08c20196032814a811f03ac5054071824e0bcc0918071179a02541f7808f13dd01c60938c4700e20bec21e4071824e15c409085630ade0b6401d85e9017a02ac1fd83bf055e29943218071036206240ec8483114e10f40d5827f01650766194806d05ba285c18b8a18824f15bc739412385b2224a059c101016504862f482e3055e17a42cc85a50c56311c2b785a303b20c0417c864f04022f32087c0b7130a164408780b70c4a05ec5e9410f807612f409a40ad8c1612da051cd790021026e3138744812303341f583a6809b0a8c4e440118ade0fcc1f0862b0c1617a404880110a8617747c487670832158c2d28c031b86100c04d4011807616941f08571114e158c008804d0c162fd431585e90202028c2a087a70245028e0c481ab10be248a04dc2db1ec100462b88011013615c401f804d0b321ee40558aad009a1ee4055809b0ae200fc2cc85471f12413a04dc571008902462b8860b0c5617a42ed85d901360244003854701460d8a04dc5710c1600ec2b1809b0a8a17a42ed83cf00923e2402683e1114e18ac2d2900b015a1ee40558599209d02ce0908922813700ec1f08571114e176c2ec862b0bd2158c30585a52016026c056cc6b0165013630585710ac62fd41f085a50c5617a405680a70622359c2778171134a0a6c08785d9000e10342a2804d0356049c45f440d8bb2026e1b18546800f026c003854688170c447718d66880700ec30585991fe635ac18387b9009e3cb21f9c03b07c215c423d43e186da00ec1f08b970ae215bc241404d809a0f3a1f0c5990b463e747a443cf8c56241a1bfc3c90ee2178433e881306fd0f261e486190c2a17c42f98f3102f6165c5b443c98c2a167c7cd43bd828a38bc0f840e58bd2039203dc07b10f906ee03d81ba837b01ec0de43af80f6137a1d3c07b14fd003603d800c874701ec7c9439580f63f220a0c3fd02810dee1bd852f0c22165c2bb437b8a5e041450c80b71e622dcc3b84379807615da1acc7211c390aee01d82d719320cec15d41b78bd206da0eccd790565020e1ac80830c8a0bc4297859f13f625fc0d28993207624a43a4824b0d6607645388dca86b30d5c19886450b3e020c4c9852f034a00e4178839117ea0ecc32281e705e10cbe01c861d065d020e2cc864514da020c1ac80a70b3e0bc41c883791f16001c3ec861d0c410de6536808306f2132c1ac80bb122225121bcca6d143a069c32282f106aa117c722861d1cb1020e2978083011216644438c87111e190425e872707c10d6629785a306b10d6e30e806c86b316942cc80bf01a2025477e85bd0086) (ReplayFast.packedGroup 6 0x4fa073cc9b158101fe082807f01ce283403d8a330239039e03d811d0c5a01fc181848701ce05d403d40e780f615bc03f811d0c5a2ff4265826f02fd01fe03f80e713e901fe491807f0c5a04742a489f500f615bc01c8bfd05b20824182823d058d01fe4918a0b063e047403f84d909c203a409e8a0c80ff0c7c2fb811d0246272c03f89e119363f747b1407f80f6179c4218261099201fc0d3412380f615bc6588a11023a02c406289e081cf248c03d856f063e152432b812301ce09b40da848f1515048e18f811d01e6190416b821d1416278464d8be3141a0f3410b40e79396047403d862d0bce400c558886b141a039c504412184c201fa073c31f01d20b7c50580e71751047603d856f01e620945088923023a25e2087c56f00f5041650c807b0ade0412079c07b192212fc3c68a0881d718d45fd85b710b61e540e686f315dd02c628a82ef04b617dc0da878f04ea1b3c36990590d5210ec2a8407b942e01ec079803b00f5023e42c8fdb011d01ee6488a1700f602c42f0882507921dc433e825712f102c60588035142102c603d8a170bc22094297810507921dbc3b98efb192219e42c78b2f16723a6c505407b8162284450b807b06f603ac0d38a1707921de43618ae5141503ae64880f3142d01ee50b80b101d604144d9807b097212f4178813d166501ee0588105142e28441e4810f133e1dec37087790d860dec50585f310ca2ccc35283231eea3324284816709ae08d403d410f81620a1450b80b114220dec0d38a17021e282c79a8730821f285c05880eb12f103ce1bd8a1081d728441bd82f68163285c058803b0b32080c1e4876f1df61dc439487130a42286464880f301d63ef455e8251069a282420f814b080e2b8c50640f38076069c2cc8a1907921dbc77d804f0f622832075c03b034e166450c8a8113c20eec1e6812b141902c650b80b107921dec370859912f2286403889f5169232ac073cce913c102c650b8599139617d401d8563124618540d38a1914262c4c6f28a0d009e2782049c599016e024c05883c90ee236fc33940b18b3202c406bc0a3006a0042058c599012602c407381a708c2035a073c0010b32024c0588a1f13ee05ec25b40d78002028c06a84b713fd03061338e648167119456340939f56178404983c90ee200ec0598599127e26dc0ca867c816700ec1e4877101263eac2cc86b71c0a222a049c505012616942d1859916323eac0c780be816301943268e1c81470004030406580ca182c049c00102bd01e628a851d16fd01966df860318ce019403c803514a501e630189330c16182452c803713b6187c71382a105b2166417040658c062624305860914b200dc4998a350bda019437186f30cea294c2cc8571016e235450b40658c0626242cc8fbf016d013603c82071ada35da000c04d00e20002025c0b7021e1e644b940018b3205ec00080b1159201340328093002224fc2cf8a950c262f4c025877081272af42658c5f06da29ba032c599009a1d9c032901306c90196058804d00ca17a400080a30a86024a051c0a3009902c62cc804d00ca17a400082d505f2270412289668143189c15640938ece18ac58488e50fa10196026803b0b3216942e7806505aa259c6c981fb004a0adc6ba817880cb17b40bd86130ee201341f08dbf0c1618240008ac9009626e202fc23f0a0501661fe857c809b166403280010c8a01341c882f10c4e178402c83c91af21dc40d384b50d6e19f202cc00100ca167c02f8645009a0e4417880ff156605ec30981a70ee21ca402c89ea80cb167c124804c80bf000416a82f911ea017c2d68e630b4e259c0b683bc80bf23d417c82d5000216644b3805f03e205140128f2680bf000447a859902f6259c322804d07220bc4313816d07b6387407f88d70d6e1dfa02cc0db145d01362cf8276801318ac13583d080031844000804d09de002443c85990c9a167c3dc85770986103c2f5862b0866208c417400980ca18fc02684c50002013c277859900be2d2c52b8fab063e19343dc81410b3e034c060872502f62454308862b020211fc00489311b56361c6d68db71b76306c6dc823902c60fa40dd8059072901960268001009e13bc2cc805f02f624547d586111a72040423f800917cd017e16c8c870f7216945e68fb51e0901362cc804f009a131479584ad0b8a170412e84ab0afa0c046278bcc809b131402f804f07b603fc00089b11f5612ac35b804c80bf167c1ed804f01fe00047d58131098a1adc0bd8ab30c261dc43ab86d9136201343bf84a91abe2ddc57683bb1a36270c2bf404d881e36fc46d404b952a178405b810f0b2214744b9897512fa017c4bd4001809a3eac308847f009a00047d58dbf0bd2184431584c51e563d8406b87a303c62fa4004804b00b225ec0f6897c80b3372405b40099b7e33d446c8fe2800317a42628f2b00220134262862b0bd2184406b800106d23eac242800909d63932007c1f903fa00944d540098c22003a000c5e9098a013430880d71f56151c2eb85cb04ba0164000857d0012028c3f140098012028c81140098a8e147c29281010c22302c0e38009057a0ae2000cf2b0c560bfc2758001078209ec06783e280b33eac23f404d8986077c1f0403580b2013401a854500ca087c1054065809a0efc2f487051aca190a02cc0350a8a190411183e2809b)))) (q (q (q (ReplayFast.packedGroup 6 0x24a4071810100ce1c1c6788041179629da019c03d148203fc51d807112fe274402b8a1d0076069c0008a430c4617d42b88c890b2202dc23086130eee1aa435887710e2601ec4a389290b2e28f482a8de5036a279c16a803300b63ef40cc81a303aa075c0248213008635c202dc34d0b72107a02bc001148621cc2b189e7147a3794494403d8072112401e807b00ae11d44e8817f143a28ac5cf808d021a1c6c494869115fd015e51580571486020c2b78a3a80af00f403d8039089205d44e8817f0516043439b868d025a01560338928807b0e4401e82f080a7066c7cf40439e621ddc35485ef072e154a01ec03908ee11e450e81a7097628aa017c611005e16640cb402f8c8a00c407f802f00c100c613680ff006227fa019c52b004a07dc13380c1201e2202018c26d00c2166413680ff14aa0b9c18b402f8b322ada007c00f0bd218fc0178043034a1d740c38d2a805f00c401785e70bd62dd2018c5eb020218fc018822d005e17a42f38104805f17ac049802f099a00cc0b48c54806700cc007863d14f900ce0198b5717ce00bc26685eb012618f40b4851111ed00ce1db800e806301cc007402f805e179c2f5847f006600bc01e8053006217ac20e8c41143d014e5ab8be71882069a01ec5eb00a6310401e8a1e80a7003c1da8cc2806700bc2f5807b0166030c018ccd9187a069a017c63d0a1d006e1cf807a801f003c02b863d0b8a006c257802f0ca205cc568401b8036016c2b58057005e0f3452f402f8c7e0cb4583401b8112015c1fe85c70c7e006c06e84f115a213ec0b8805b0c7a01ac2f485c10b8e18fc2f38359065a304414d80f280370eec02b83fd001e01ac2f485c70c7e179c2f580930b3219441e882cd06c20fbc00d822512da25bc1c183c4801f015c042816d001e129c5688599191e1ee2007ce7d005e18f4019806b00360d3401781db00b615ac02b85eb07fa003c0188093013d003e02d859900ae05b4017870d04820ec431e85c50a22246c068800e806740bc1ef40318bd2179c4b789d912d900be02b816d00b6170c2b5863d0bd2171c31f85c50af6297c165802f0062015c266863f173a0894031402f805e016c2e1856b00ae15ec52f816d006618fc112806b0036016c1d88057099a18f42f385eb0a22018c499895d18c100ce31f85c7059618f42f485c50063195c3f48750805f015431f85c700b600c42e1806b0ad6015c2bd8a5f059605b41c8802f1f8a00cc0298c7118ee31b41f48235037a058c3fa8bf080a7016c1c88057099a17a40e882330206014c101866f034a1b2412a831f00c630b2019c05b0062170c035856b00ae15ec52f8391193a325c6498c8118d20fa411b81bd02c61fd45fb402f805e00cc0838bde80d700c402d839100ae133431f856b030a187c11e822500c62e7462e8c4b18b230046248c5100aa0fa4118828304fa2fbc62981630379018e2f485e70bd60e0c0498062806300c45cc406382d20ac2018c05b07560eb42b58fc5072217a42f385eb0256056c1a083610062006c03586710d0a018c4b5863d0a21018e02d839119b20f9c66a405b819a018c03d805b073a0e9466340cd80c601ec02d8af3197d016e031807b177a0e641cf8bb715e62eca02bc05b1f8a015402b81230c7a17a42e085e70b8a03346508cad0a1a33646708c05200a0a9414183eb0fea32e42be8c7b0956059c11a8a5d0a7a074408e40cd8c7a179c2f5850f08fd016e084839100ae048c2f385eb174e2ef45e38b91178203341f583ad176e016c23f87f5175613f45ca9005080a05845d78709046a0eba084c12300c7179c2f58559021e01ec2f385eb0902332a02bc123024a061402b8ea10bd228bc08485eb0126018c5658a3680c717042e382dd053603fa02bc5e9024a0d8409581a50406061402b8cdd178e328c6678c7d04660e6c1f481d100c5015e02b81650882049a095c3fb045d049e6638c97176e31c406683eb046607441d14125824617a431f85e70bd60494093801b0ab608f40ad822502560e0c04982b1135a110464b81d3176d04ae631844118b1049e2f389330212049c09585eb01260f0c30987770d5204ec4ab895b0a2a26b4220854c827717ac0498109024e0f0c30987710e2602340bf412b8bd224b2093c5e90b2e167c2b5855b00f624b42f385eb024e25644b784bf05d5049e2e085c70bd603fc14d82dd1596256c12f8970824b17a42f385eb024a165c2cf856b0ab601ec00d895f12c6254c4b0896506aa3302092c9270bce17a42bb8057024618fc00d823d02b6089423783b1024a2e7462e8c631896312462c8c571f8a05941f58b251fd228fa092c5e9063503367e280cd174d048e31e84490a1a21d208ec2f7074500f62278f4c803700f400d8b9d03a2311200dc1d3003500f65d38c4b039e31a2018c031176600f45ce410f89022f02018c0330062315a007c04f001d04161c18bd881e71ff4653407f85ca0a6203dc07f142615a403d40e785161ccc77d8e9a80ff01ec41280f3023a080c08285f701ce0c7c16c807f0a3a28cc506810f142232c42c783a91ab21e0454c8ac1091a248c32d81670db6060a073c0e700ff01fc05b40e78246248c3a680e70f32272a091c07b0ade28442f1807f01e62094770867c81cf04142fb807f023a03cc03d856f142232c428a80b70b1e1e2c0738ac103b6) (ReplayFast.packedGroup 6 0x29452e8873054e393a052c00f0996016c023800301fe1e8c2b8803111ae14f455587a1153d017e39483d907761254517405b9222166406640478ad6011c1b381b8808f12240018367165a15c400780470c5e0d14005805b0c9a20ba02dc00f0c5e183c417400587921dbc77d81a708aa1ec451b4003801e0d9c265805f1f4e122448880a500e60014455847308ee025c1ec8035016a136c001835f03520d1407080c90552037c82e860b01960f1c02786d500b602e458740cb89e2377472740c9801e41243d183ef041102d602f848900e60d9c2658005115605fc23b809707b20e4401286c118f22cb42e98d21001e174c3608025122201cc1548111084e21b411e811901760f442bc80c8803f003c5754005800a0d9c26583d91222165c6684005801e017c2448095012e132c1b38fa707b218bc5cd8b2d081e419c1ae83c708e62334015801f1a420aa4002830f00b5017e1b3857100be2cb42448f471cce18bc1a280b5122e1b5205ac00f008e182c2cf882e80bf017c1618f3280bf132c1b380cb086e0eb4068843508261124244807301ba02d45a2838f001a0e442b88599034a251c0a484f100bd032e0078489068a01cc1b384cb1f4e0f641e5804702560ee42398587014a18b419e85dd0c1613c422480d101ba00341c88c790ece15c44a3805f81960e0c1588fc309a6017a06ec36709960f641e58a2501e61ad205ac00f01a20d9c265848900e618b406e80e3086a05fc1548427016a21b2071c0d106ce132c1ec83cb091201cc07180f382560cf2071c00f09120d9c2658fa707b20f2c05280730c5a15e41c885870bba038c58880c881c715c40d240dd899618b406c40cb9c26386c70f8e2319fa38646f78e1504620cd4065870e81b3003c65b40c99c66385c68180c91c7103461b384cb0b160f62052c5db162a011c052405b881e3dcc02d800b185e050a066c1931e65030e00a80170a590306262800c8097027c2b1809f018600d4060809300f600ec05985e11576184c3b887770d52069c05b80cd07fe012a066c3ff121d030e04f8035013e158c0618fbd1f120e2c0608093033201ec01d80b3152a184c3bb86b120aa04d4066893514b627740da827303ad033604f80c101863d1c006807b007602cc2b18a951626184a061c09f018201ec01d80b30ac62a54309834d0186027c2b18f8b0a8a415430880c1007636fc03d80b3079a31d46b9803f04e22e345e18c17121e08445e940c3801a1dc43b787131df6024c0a58a1f0f6228a2060c09f0186158c0608521157a3e241c585450c2200ec265861700f60a942418a848187027c06080c309960d947e08e748187027c06083e10da1030601a809e815b16444c5409f81fe018e031808d80622752044c771010700342f080a080d7003c3d1406380f6003c07f89d500c6000452a84c90f4631bc4f540638002295479881a708d61de43618c6f13d6013c5c4800c80b740640b584aa80ab01b403d404388da01ea01ec00f0e5e3c0a019c35500f500360bf804300660034178807b007a0f243b8877b0d321b845a489e71cce2e7c49f8a1d02a60564234813100d500ce006834b00f5003602d8a41205611c43098771010628ec006803312fe264c3eb8c848067003402d8a4108e2018c01989fb010628ec01e902b0c261dec3708771098e1bb402089e718722d242c78d4b148501060078842801b003c044806300b629042388055010628ec01e80f901ee40ac30987710e82131c31a815106a200344c9884300b62904238803313f601540418a3b008200f481586130ef61b8451580f701f2022431a81510ee21d041a8800d1326053c40489e71692290c58c81470642354451e80950b550036815803313f63414309877b0dc20c8c11a87710d7a1d0440182c11e0e37347848a3d0a36169c0068a430d7220840f489e7043203144bf408980b629042388083147600f481586130ee21d040cc82c10722165c1bc4083807600f202ac05b148240ac23886130ef21a3c02a812e80d700cc4fd902b0c261dec370832305ba34146078d110426274441b897e80c7016c0198b9f13f6290449f8a1d205611c404986af0c26290c3b887791042344434c868f02a604a40ae80d9022604e2030ccf3007e3e4403a85110872004c0538d6280b700f4515806108ea2874046871b0d22015402d4061945624a40338061143a016c283808c80c300f449480671456116c1c884c7066620e202dca1d173e119c097403d807a15bc51d808301c600f402d857500f5016e01e8929034e0e442368067107200fc7c8879f00ea004c0538145087218744274043806627ea01ec03313f6069c52086ed128e010c05b8e0507921dc433e803d0b1e00d451d40438086279c02d89d10b32290c6ee884480b70f242cc877b14861b84655832505ba212c4bf824b1251010e52080430b3232cc5214043806601846598a4305e211ac0564041806600c407f8aa68067010c020803314820f243b88741034e016c05b803b0b2e40ea02dc03314820004521804312fe01040d385ef007628ec71a892880af003c7294043801e010c16c803314820f243b88071147613245b9881c8087069c020c4fd006629040008ddd065605fa01ec0b70b2225fa019c03d0066069c14e856906a6335c2788e4e807b00cc6e8807b007211d414e856906a6)) (q (ReplayFast.packedGroup 6 0x1405180010096024c0188087149e205c4ea8a55085237944f5403180de0014316800d006200ec0d3800b000a18b4037800d0062415402580930146184409f89dd14b606d47138071054100c6000806313aa000c0188093144202d452a812b034d01be0378001145e01f400180931442295425f86e5089e188c7128bd280fb01bc005827680df001400585210b3200ec09a88410ee21c4c0378fbd0ae22af4128834d00f636fc03e8085129e286a042cd6f083e0034203870280fb28a47a18a3680df00142cc800b007621043bc86c30ede3bec09a8579010e15c403d808513161f2c03e8977071e01ba03ec5ef0c4633bc235807d097a00047ba85950f22341428482e90121021601d8135010e0014005859910821dec370876f1df6028c042804f071e00343d88ff9140d02160028599001600ec420876f1df61dc4394813515020f3400680db00df001454083cd01fd002e2cb800581320014042806e800b003404c80850016035400240998136002c03883c90ee21de40428dbf01aa178405b809f013225ec0d3857100f619b44be409f816e227c5e4898a8137002c06a83c90ef61b8404d809f006a02dc2c8813912e9023e001808e813f026c042800b01aa027c01a804f001a03a405b812b0159027e005803507921dec37087790d86035404280a30ae2013c15f807b001a02cc4fb8a1f1ff22e244dd409b81aa0f243b885e101360dfc33e804f15ed026e04283c90ee617846df81a7013601bc00640858076002a025c003009501be0058003081e07046f8400b8212035c06a800100de02140068a551eca002a037c0d701aa01bc0068085897226d407b406f80de013c52b406f82f6035c06a800114ea01bc35b8b6f026901be06a812d01ee0424207806f010a027c1e487770d5201ec0008a2f016e2a6c527804f0d062c54066412d8006042606b80d50d6e0f243b8800114ea222c51040d781ae035407bc00114a9035e17a81a701ae04ec006862f01ee0b64262805a81ef3cc43bd86e10ef21b0c00080f71a462b7a07bc4bd15c9035e798876f1df6042206ac0d7012618440018ed281470354096814101ee004405141418b3203da09fc00d0277134c0b4412d806a0352095c46112321de43618b888213013c07fc7b1001903de49a80f7129e249a07bc1a700760356000892c810f15c40254083965a0032017c2d704c2013c0fa888115510006000808301ee03fc017852f0c22021c084804f01aa16642cb812b137e15da095c4c50c5a238c5e887bb14e61c0c14a875b1ee6172c05e81030535042600080f7010600bc2cc800d01d20f243b78efb0ee21ca43d88a3705fa036a041c0f7079200bc29786110992165c09e8599001a020c31a8f9b0aee14441d883d9077607fc3b78efb0ee21ca43238495146d03560f98e10800303fc07b862d005e02d406a818d07921dbc77d81ad001a1ec406a800107921dc439480da81ef0f243bb802f016e08341e48771016e163c017862505b205ec5b78b7301d1036e4f980db146d021e1e4876f1df600bc04280871b22166428288330fce1fb474187ac805f042407b802f01fe0004297812d0b260bdc1c780b7099229e42888813025639b4098c4b9001904ae0958a7b088904b607b80b70b2e0424098897b1cda0034001807b025a0f243b7871d130a0c745314131825a042431183c90ee2222c299840112f904b6096852f07921dc43a0897b02760d342cb8f47130a00345dc8e25026104ee1e487710e8214ec28a8597130904b608483c91cda0034096897c821300bc000898b005e03dc1e487710b261d04000852f056202dc5dc859714b503de01783c90ee21d04000852f11420ac42f783c90ee2163c312834e814b174c08440a189520032044c00b001900be1e4877b0dc2022427e82f7005e0b6c05080f70996029409cc9771692262a07bc0a1005e0b6c54b83c9011213f417b802f097a1de436189a315ca2672050c08909fa0bdc0178975011213f417b80931316022427e82f707921dec3708b4912ed0226017852f034e0b6c2648089003e1ada044c02f05b60f243b885e101ee0282041c089079100be297802f010504c63898b1f0f6d020e0278083001904b63b78efb135d020e04183c90ede3bec4c589af12f9020e02783c90ee2164c04140a181420032095c93f06fd04a610a8158824f11e401c4125889a01ea091c04f001904762368b88816b132405a41139d9e3b242488e0681c715bc155861d1c3a11e403d847514da038c08985690e31044e0d2810103ce046c61a40e38766038a088c14d02fa21c2087c28d1161003e2598f3b000636fa004c00f001104360078d388217003c59e4109801e109a083c00f15a9041600789308207003c80540fd801e2d9a07cc00f208d03de0078c7e81e7003c3d340e3801e3eca070c00f15c10376007828e81a3003c82e40cd801e2c2a065c00f119902d60078f28811b003c781405f801e062a02dc00f0c85011e00785dc800715d42b8800300b6011c000808c808f000c733805b01fe2de402388d7120a00341b384cb01fa184c02f877080b705fc0018e6700b6011c0068f33077602d42cf8a59054a187c7138269180e06ca05ac0b5180e28d2064c1a713e2036c51a408d81fe023205ac9e9155e2d840858b7c814b003c7d8405b9cce011c02d84f10006) (ReplayFast.packedGroup 6 0xc00e8a57081e13941c3807b096629f400482a90fb100262598011000629f4207862f0012032c05780d7003a295c272838700f602d427480e903920dbc47780cc8013035c024801d002203dc06b84b30c6a04540108001026201f407b850f099a191c3c9874111f2002444d40218076035a00ec4b90245004625f8084801329ac05b40078022002402780210aea167c5fa80210022002400385990ca200742ba802b008e1874026805180f601143ec404d8c3a01ec036865f07b9011e0108603002201345f04021800e167c026801104860172003c02b0092001c2cc857d191600840324007800e013400880470c0618745f04047809a004415040078b3200ac024800700ca180c010c3e100b1001e0238011001218ac32a8051014e2b9c03b802100be15c4072800703850086015859f004101de015859f07c2017c010c57517ea008478b405f8056012402cc0b7013e017a028c0590155011e015859f0c5605b42cc80510c9a011c2b783e101010146028816d0b3e18ac326804680a30134008856f05410136008885300110046015859f002201dc0268ca50aed0136026862b00b601dc01580110b3e0b6c2bb8d6b04c20c2403b8599005600442d2860b0b3e18ac5fa80510c3a13b47bf84a5020501de01580110aea03a40008599016e0134305859f0c56016c34581db00ee0b6c1848d6b167e0c1c027804680ef16642ba80b70056004400080e90d160134315805b05aa036a026c59900560044259804d0aea01a605b805f80be0002026c02b0c16166432080690b3e00442bb861d17fe034c0d28bf500f60124315847d068610ac188865106b6041432f804d070101a62cf8bf50b3200ac008805180f615dc310865f00ea3e443cf80a7002a004c061832701da050c088404b82021f0c6cb402b8b3200ac3058603005a0022015c0350096002416b862b1ba616d402780510082167c01582251dfa3c140ed83d7012e0f5403b8b1b04b22fd42ba8068809702dc059804b006a000404d84c5036202541f1859b07bd012e02480b3016e027c00680350bbe0004025804900f102ce05b817f0b3e15d45fa804900f6189401a81a708da02b405f837d016628ba05fc625149e02ce2f1858f097a2b5c11d40ad9c8e187473040ab809213ca045c92d130632544ff40798b1e189c33f86bf019101de03b8d750f7101de2be830d0f7101a605b800d0c4e03dc000807904a6035463982ec808f051425880ef008d017e07487a880a300d416b8c86804301ec2b7861d107a01c403640098092014402f8009062616642cf86030aea2fd403d856f0c56008478b816f107a05fc436810b158601b2010c29f0013167c02886030aea2fd46ca802100be01a42cc8009007218742b78c0918320f64038c1a500f6337c5e5886d0116079a034c0ab059e3c02023cf51008d017e0288603098a32ec02f8191014e00e4034859f0ade1664024807101c212ac328832e80e3103c23e405f80be0b6c08640698aea014202fc0510aea0144262862b17fa180c03885990b4615bc0248cbb0b4a01dc05f8069012a0f7c1f18227181a195c02f842c80ef13143158bfd1bf20a7c23e8f1680e31664028860301fa103c0698bcf002a10542b784c5021a08842ba837507c501462cf861f0b3e01c400f805080e316642cf80f7016e02cc28e8087012201bc06d85ff04b616440388c67010a16043ac86f508120262038c59f00060f842bb405d8b3e014607b82a1006e389a024c0e3013216641558a6d01c600ec00080b70a2e2dcc3a6859f01ee17f42a6837d00f60ec43a780e9158900b66a9802c80570b5c01a8c87009e195c1b0805d032600ac04b8384805b03fc00fcc47003e02d421e8fb7012a0d6200fc005003e01ec16c817f090a229c54680a3020233cc0338062800b412400f802d009235e427880ad05b2374c16c807107da001456e404985b20144413402d85b20124016882680a301dc1fb891116e100b600f82b31f6e00fc0164049a092003400f82d900e20acc12384430aee167c2d084cb00d6016c5f9824f1f6e30c401f84f4803f012408480b70256007c0f7859705b23c3418a80030202028c16980628093042405b801f043e0124028820a8093007c10f80710525007e08480b705b2007c62380710452089402483d50cae045a095c109016e01c45e68095025a082a084c07100020b640958bcd02123c12095c12b01760fdc1fe81371c3a04d209bc04f133104d6095843d05ba168c03880010a6215ac07b8797022a02b47b1807c825b0dac149412b8ad615e46238fad087904260ed84d0820f00ec000c00114a5032600080c880f3000403c4037800200da07fc00102a90206000808081ef000452c40e980020e0a06dc0011a99035e0008bec81ab000424c40b380022bd2056c00114b9028e0008b74813f0004626409b800220aa04cc0011469024e0008a04812300044f840878002276a042c001144d01f60008a6080df00044c44063800224ca025c60b0612359c183859f04c218ac16b8835006a0104252833b020e0512018c40f0019002e3188261008d001601f81e08003012c002806f001600c40008a55102e0f243bd86e1145e018c0068429035a27ac5a489fe80c70f243b88729000212e42708b59092e0b7409b874a809700d403740318b320012005c06f0016))) (q (q (ReplayFast.packedGroup 6 0x203fc607000101f623b800080f300e44fb406d80720c62035c039140101a601c892080c700e44ff405f8c3a000202ec5390001010e01c8976806f2d942698b5c802300e414f400d807227e2002c00d00ba0fd480c400380060004026803100be10c449a8011008a0014021803680bf000423b804500be020c5a1806307e216fc04a406380d2000202fc00108ee01142248935002200de2b48001015a00dc47540118baa0042025c039140d010e021890300be242a021c06d00862d8a022c0450f3e020a01bc0671071007e000800f000e00140d3856f14aa28dc0bf80370996007a01bc457097a178c0038597113e02dc2c789c50f3a13343858094803f00040038a37000a069c0bf845714b615d403283390159003e00281a7001e039c0bf400f800200e42b781a7097a1914265862313f2249c517809d0bc625f402089e5169201fc17286eb0dd2163c15a8efb016e007c04d806b1cf1002650d8009001e00dc50f803913ee22b44e64037800e28a2007c00101c628a400489cd007227dc50d800f0bc6249401d8a230c6e02c44bd805713c5003e0318000801324940008009143e15bc0258a210002038c514803913ee003c50d86230bf2138404e897b006e3f5c4f1404b807200040048a1f0aea038c50d89f7009601e462a8b830bf23f5a03cc00101c628a401c89f702fe278c036806700e704bc5908b48809700042b78a210002002450f856f055601cc28580411f020694025407380021874727404b8002187470b4009800200e40078a1b13ee13f4010805f020211f46cb8c3b000e15bc62a804b0bf2002467b84d90b1e38945c181211fc5003e0008a1b02fe2494259800f00da019c53e883880e3021c19b402f805e195c062406b8bee17e451840638ade288201cc001004201ac01c810108fa018c2648a7d06ae15a46d982d100df33c40428db080d7000401c861d000200e4035842b08ee0d2401d8f8b00de00fc03880c707a6029c6f180071ce203c4046809480e3000401c806b08560b64039813280df01c40374073800201ac01c8477008a037a038c00100d60b642b78bbb20d501be000856900d62a1c01c8477085e15bc038406b800200e423b8073000201bc04185690072187423b8349000e124c02a83f1071a0e2c05d8027103201aa037c001007211dc2b48b43071601a630e8054809f019c69a4047800215a41c6403b8ad20002010c575000100762b78000800b1e34000c00100760014000808f00f100160028093003a000403c836d00de013401a8005057e036200ec021000201e4002801d057d0086023809101320b9456c401187e20252004c05f131d000600880010bc6001c03e8009000a026404980210bf2133454c401f8b52013a002c01f00f200142b18597001201a2027c4cb0062013c4ef809b809e025200fc01f013609e404f409b813600ec03c85711885027e03c809b18be01e404d803b0a8a15c42418b86812b00c404a409b8aee000c03c409781723dc203cc101014601e423f81811b2d01e601d80ff003e0694074806302023622038c0710fea213a035c06b022601e457e407380721874039879f00ea3e44053833100264094427408d80d62bf40428ed71c121244768407b80f634cc0428ec680f701ec03c8d34806f00dc020406f8182013c1ec406b812e3b62031c06300d601bc05a80630076028c08d81a5011a190453e83570ad23a1c68a82d1010a3a12046c08d00df018c03580350c7218ac031806f00ea157c287406f814600e430e80de80d7049c051406380060d2401d85770b2e0d2405b803b0002007c263806f00c601ac048406398461d6437184a300c5025e76e84911c15025602680a0803b018c003801d00de01f40498095000200ec2b881a71ff21bc4361809909b2017c7ba4095800e007403780950cea165c07b40958bc601f431180110d26002433d40219c3a00843118047800e01f2010c02100de069c0088fcb0dd6011a03dc39300f5021e1cc807a810b0e6c03d4081873a01ea03cc3a100f5019e033807a80ef119c03d406d88b601ea032c37d00f5017e229807a801b12ac006405d895e003202cc48b0019013e1e6800c809b130c00640378982003201ac62f001900b6067876c805722d43aa4021800e0076016801f012601f404882e5006a177c3118011001219f43c9801d013217e40ff8f62803b00d42ef807d0c46007c008867d0f26024c17281a70c960262008c0210c6a001c03e802b003e01bc2c98001007615c40d387c100220f347a38f49069a02644528084802300ac00f806f000e01f42c980010076069c00886350ae21f0402685010ac603dc2fb807b001a007443982d5071e021404380370c8e0cb43ca82dd0de6269c426404d800e01f4015801f00de164c000856301ee17dc01d81a70022219a015c00700fa024c015806f0b26000401d8571034e00443e08f750d861bc4023cff900c500ae003807d004200ac09e8057003900ae049802d034e001c03e809119ee0262010c0b70b22163c037803500010076006801d003e01bc2c980010076069c064857100f61ca439a811d02fd007631a809101260b945f180988023136404c400981ae041c25c800d01ae14bc0088003003a295c20784e5070e01ec259800915120a9453e890900da3f9c0e140098972003406b852f0022) (ReplayFast.packedGroup 5 0x36247fc809d0dd600e434c8128802b00546df8bd5002f0c943758c851259005610181a51b7e02045ea8d8900270844107883e801705fc03c800302020004034800b0042019c03b805f00c1002e0d3800d09760016003804a800700f40bf80030b2e3f8c087824b0406007404787c30236019c78584a28007414c087801d037e1f0a000c00700360004041803b000a000c02a800b0006000400d80830076001400e8cdf008d002e01f80010132004c08740038002006c041803b000a037c1c6838b068e000c06e800a802700fc000801b010600ec00280df00fe00540098017051203e402a40178026000400d80830076001400e884906c2021a009c001007e006c041803b000a007404c82810025005600d8001010600ec00280f50385004e0098848800700fc000801b010600ec00280df00fe0e3400180f8802700748038326801700fc03f8013001602ec04d8014800300ec000401581e60a42009c0a5007d000e130803f017a026c0494001804200fc002801b08fa01fc001800100260094014826307160a1c02a84250205000600d847d000600fc00280010a5e01fc05c80bd071a00542ce8104802b006c297805519be070a009c01b08fa000c725803f000a01fc0e28015052e024c130809b00260e3403d4015802a006c23e8005002e009c1c5805100a9005e3fa8119206a02ec044838d00aa2c5c0464015803611f4002801707160dbc02a4013803600042978cdf0386001601f807f00ea3e4405480a7002a004c0e28119050e01b414840038ba618e406f802d0055000600e802102fe00045b2801b08fa24d403380591c9e01c40014001803611f401f807f0002124c04b8035006201340818ddb010a001416287f501a1000600d847d149e1124727804f12be00dc03380450001013e032807109b2025402289690712013a02ccd031ce201d201fc01b00b200fc7cb807d0076017202cc03f007601bc01f801b1406392c5e287e31dd601ec4a8805907a6213a02cc08d00b101be1c5838d004e02ec08f403f803601bc03e808b007e1e7c03a8f91008a029c0098819109d022e01d801b00de01f40e18b43085e021e1c5805480df00ec080805d9b1601748298af905790176080810f1b15011e0378e4a807b0c2c03c401b8042006c02e85c90079006e726803b1c96006c543808a8037021c00d8ec7013e011a036c26100d9027e0438ec707f23b3c27f81a6811739340438e46810317940044071899e069a00cc01900e2217a00cc7cd066e020400c40398072022a000c8390001026e01c89bc81331a04000409393220002048c0391fd5023e2b68000810b00e47b9408388f2)) (q (ReplayFast.packedGroup 4 0x19d2001c009004205fc033803b000a00cc03b800f130a145400885350c6a000c2a5401182fe1d1c3568422801f008c005c66900a50026010800b02fe019c01d8009001e007c0bf8a23006601dc002852f0dee02dc017905300e627b2004c01f0042002c0bf8067000a004400b82dd05ca002400f817f006601dc37b80b710962e0c2a54017840a0012008c5f7000a004417280ea8023007c259804105910036033817e800b0084002801d00c5001601d806b000a007c28a806900f200cc00680430b26024429f873f0d1214bc0d285f70a9a153c1bb81af02fe01dc0008e8f17960062006c007003a00442cb800d00d5004605b8021009600ec035801f00c601e4019819d0e7e1a2428b85f700221532006c01f02fe018c034807900020084019806700ee003454683e51a86016c14083d71af9003600f817f00f201dc2a48641001a040403280fb05a236e200ac01f097e2492009c9351e9e01a2001c01f000633d2007c00f097e0022008c0650019000602f8000801700440004003802a01240bf800b0006080c0808081003a00840d2801b001224d403b8623097e005c009800100be368200bc4bf002d006e101801d034a00840bf800b0006040412580671b3a066c51080771bfe3fe200ac00b000604040408dbf003a00545ea8203034a) (ReplayFast.packedGroup 3 0xf8007003a00840008925125a24d40198003124e04942fc8005002a21fc3888efb00ae004c3244005803e000449289270812001c49a8021024a188c00e892d0066243c2c984bf1715000e00f8001000e24d449389250976069a000c0010042007c00481a7000a000c00e817f00ce1f0c08080608013007c001801d1442001c52a84bb145d001600f8003003a28840bf8451145d000e00f8007007600840018a2914b600cc28a800502fe01dc00487170d2614d431a8c550a95002600f8007084628a2002c0210019000e00f8021007600140bf80670012000c4bd8a230016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29020 : (runProg 6 (evenMask 217) (s29020,get4 s29020 0) p29020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h76 h78 h80 h84 h90 h102 h104 h107 h116 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u118 := (R u120 (R u119 (R u116 Z2905 116) 119) 120)
  have u88 := (R u120 (R u119 (R u116 Z2911 116) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R (R Z5347 u26 26) u90 90),Z1075,Z1075⟩,⟨(R (R Z2053 u38 38) u56 56),Z6212,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3034 57),Z7311,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6450 u88 88),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3388,(R Z7518 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4874 u76 76) u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1588,Z5609,Z1588,Z1588⟩,⟨(R Z2475 u64 64),(R (R (R Z6782 u16 16) u80 80) u88 88),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3649⟩,⟨⟨(R u1 Z827 1),(R (R Z5201 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z5859,Z1788,Z1788⟩,⟨(R Z2741 u55 55),Z7037,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4298 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,(R (R Z5376 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2159,(R (R Z6294 u16 16) u80 80),Z2159,Z2159⟩,⟨Z3124,(R (R Z7407 u16 16) u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z317 7),Z4672,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5476 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,(R Z6518 u88 88),Z2330,Z2330⟩,⟨Z3458,(R Z7593 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z548,(R (R (R Z5075 u26 26) u84 84) u90 90),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5673 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z6808 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨Z909,Z5231,Z909,Z909⟩,⟨Z1831,Z5978,Z1831,Z1831⟩,⟨(R u120 (R u119 Z2857 119) 120),Z7091,(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5395 u26 26) u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2207,(R (R Z6338 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u126 Z3209 126),(R (R (R (R Z7439 u16 16) u80 80) u88 88) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z334,(R (R (R Z4789 u26 26) u76 76) u90 90),Z334,Z334⟩,⟨Z1481,Z5509,Z1481,Z1481⟩,⟨(R u126 Z2377 126),(R Z6612 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,(R Z7734 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z644,(R Z5097 u84 84),Z644,Z644⟩,⟨(R u65 Z1698 65),(R Z5757 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z6858 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3776⟩,⟨⟨Z961,Z5292,Z961,Z961⟩,⟨(R Z1893 u38 38),Z6014,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2949 121),(R Z7178 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4486,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5417 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,⟨Z3333,(R (R Z7470 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4840 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1555,(R Z5558 u107 107),Z1555,Z1555⟩,⟨Z2413,Z6690,Z2413,Z2413⟩,⟨Z3596,(R Z7798 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5161 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1743 102),(R Z5800 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u119 Z2658 119),(R (R Z6937 u16 16) u80 80),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3830⟩,⟨⟨Z1032,(R (R Z5328 u26 26) u90 90),Z1032,Z1032⟩,⟨(R (R u102 Z1975 102) u118 118),Z6144,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4284 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1080,(R (R Z5353 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u57 Z2086 57),(R (R Z6236 u16 16) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R Z7355 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4627,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1381,Z5448,Z1381,Z1381⟩,⟨Z2297,Z6468,Z2297,Z2297⟩,⟨Z3428,(R Z7527 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z4887 u76 76),Z493,Z493⟩,⟨Z1592,Z5637,Z1592,Z1592⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R Z5206 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5910 u88 88),Z1814,Z1814⟩,⟨(R u119 Z2758 119),(R (R Z7068 u16 16) u80 80),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4307 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5381 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2171,(R (R (R Z6306 u16 16) u80 80) u88 88),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7416 u16 16) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4691,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5487,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2342,(R Z6544 u28 28),Z2342,Z2342⟩,⟨Z3501,(R Z7613 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5681,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5239,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),(R Z5988 u88 88),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 Z2863 119),Z7103,(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4388 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R (R Z5399 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨(R (R Z3233 u55 55) u64 64),(R (R (R Z7447 u16 16) u28 28) u80 80),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6636 u104 104),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3550,(R Z7742 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z650 u78 78),(R Z5128 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6874 u104 104),Z2613,Z2613⟩,Z3783⟩,⟨⟨(R Z968 u84 84),(R (R Z5314 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1902 102),Z6020,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2954 121),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z162,Z4560,Z162,Z162⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z6406 u88 88),Z2258,Z2258⟩,⟨Z3351,(R (R (R Z7479 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R Z4847 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1562,Z5562,Z1562,Z1562⟩,⟨Z2431,(R (R Z6733 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3614,Z7827,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R Z5172 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1750 102),(R Z5810 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R (R Z6941 u16 16) u80 80) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3839⟩,⟨⟨Z1049,(R (R Z5333 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z6155,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7274,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4288 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,(R (R Z5357 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u121 Z2117 121),(R Z6252 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R Z7398 u16 16) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u38 38),Z4643,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1388,(R Z5464 u107 107),Z1388,Z1388⟩,⟨Z2310,(R (R Z6496 u28 28) u88 88),Z2310,Z2310⟩,⟨Z3439,(R Z7547 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z515,(R Z5058 u84 84),Z515,Z515⟩,⟨Z1598,(R Z5663 u107 107),Z1598,Z1598⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6793,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3707⟩,⟨⟨(R u65 Z853 65),(R Z5213 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R (R Z7075 u16 16) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4311 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R (R Z6324 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7420 u16 16) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1464,Z5493,Z1464,Z1464⟩,⟨Z2347,(R Z6560 u28 28),Z2347,Z2347⟩,⟨Z3512,(R (R Z7633 u28 28) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z599,(R (R (R Z5084 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5691,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2566,(R Z6839 u28 28),Z2566,Z2566⟩,Z3756⟩,⟨⟨Z921,Z5254,Z921,Z921⟩,⟨(R u116 Z1858 116),Z5996,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2938 57),(R Z7130 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u56 56),(R (R Z5404 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2246,(R Z6362 u28 28),Z2246,Z2246⟩,⟨(R u119 Z3257 119),(R (R Z7454 u16 16) u80 80),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨Z1498,Z5525,Z1498,Z1498⟩,⟨Z2403,Z6644,Z2403,Z2403⟩,⟨Z3575,(R Z7748 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u14 Z670 14),(R Z5137 u84 84),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1715,Z5773,Z1715,Z1715⟩,⟨(R Z2637 u52 52),(R (R Z6917 u16 16) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨Z976,(R (R Z5319 u26 26) u90 90),Z976,Z976⟩,⟨Z1923,Z6068,Z1923,Z1923⟩,⟨(R u121 Z2958 121),(R (R Z7198 u16 16) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4584,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2262,Z6422,Z2262,Z2262⟩,⟨Z3359,Z7494,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R Z4862 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,Z5573,Z1574,Z1574⟩,⟨(R Z2448 u107 107),(R Z6738 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R Z5189 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1757 102),Z5821,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6963,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3859⟩,⟨⟨Z1054,(R (R Z5338 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6182,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4294 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R (R Z5362 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u107 107),Z6268,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7403 u16 16) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4659,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1392,Z5472,Z1392,Z1392⟩,⟨Z2319,(R Z6508 u88 88),Z2319,Z2319⟩,⟨Z3452,(R (R Z7578 u28 28) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5069 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1603,Z5667,Z1603,Z1603⟩,⟨(R u57 Z2515 57),Z6799,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩,⟨⟨Z864,Z5217,Z864,Z864⟩,⟨Z1823,(R (R Z5970 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u120 (R u119 Z2853 119) 120),(R (R Z7079 u16 16) u80 80),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4336 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R (R (R Z6332 u16 16) u80 80) u104 104),Z2198,Z2198⟩,⟨(R u126 Z3198 126),(R (R (R (R Z7434 u16 16) u28 28) u80 80) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1472 u30 30),Z5501,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6586,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3521,(R (R Z7693 u28 28) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z625,(R Z5090 u84 84),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5704,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2583 u52 52),(R (R Z6843 u28 28) u104 104),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3762⟩,⟨⟨Z940,Z5273,Z940,Z940⟩,⟨(R Z1866 u104 104),Z6004,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2945 57),Z7154,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4408,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R (R Z5410 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2250,Z6374,Z2250,Z2250⟩,⟨Z3319,(R (R Z7464 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4805 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),Z5550,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,(R Z6674 u104 104),Z2407,Z2407⟩,⟨Z3591,(R (R Z7754 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5155 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1732,(R Z5792 u107 107),Z1732,Z1732⟩,⟨(R u119 (R u116 Z2645 116) 119),Z6926,(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩,Z3805⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5323 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6114,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z7220,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4228⟩⟩,⟨⟨⟨Z194,(R Z4596 u107 107),Z194,Z194⟩,⟨(R Z1365 u28 28),(R Z5434 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R Z6432 u104 104),Z2285,Z2285⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z451 14),(R (R Z4868 u76 76) u107 107),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨Z1583,Z5586,Z1583,Z1583⟩,⟨(R Z2452 u107 107),Z6760,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R (R Z5196 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z5842,Z1767,Z1767⟩,⟨Z2719,(R Z6988 u88 88),Z2719,Z2719⟩,Z3863⟩,⟨⟨Z1070,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z6192 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),(R (R Z7301 u16 16) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4281 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5348 u26 26) u90 90),Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6216 u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3045 121),(R Z7322 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4615 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1375,Z5444,Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6452 u88 88),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,(R Z7522 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4875 u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1589,Z5616,Z1589,Z1589⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z6783 u16 16) u28 28) u80 80),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3651⟩,⟨⟨(R u1 Z828 1),(R (R Z5202 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,Z5868,Z1790,Z1790⟩,⟨Z2744,(R (R Z7038 u16 16) u80 80),Z2744,Z2744⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4299 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R (R Z5377 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2162,(R (R Z6300 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7408 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4679,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5479 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2332,(R Z6522 u88 88),Z2332,Z2332⟩,⟨Z3491,Z7605,Z3491,Z3491⟩⟩,⟨⟨Z550,(R (R (R Z5076 u26 26) u84 84) u90 90),Z550,Z550⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5674 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3721⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5234,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z5980,Z1833,Z1833⟩,⟨(R u120 (R u119 Z2859 119) 120),(R Z7096 u88 88),(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4367,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),(R (R Z5396 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,(R (R Z6340 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R (R Z7440 u16 16) u80 80) u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1484,Z5511,Z1484,Z1484⟩,⟨(R u126 Z2380 126),Z6614,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7737 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z646 u78 78),(R Z5101 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5759 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),Z6859,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3778⟩,⟨⟨(R Z964 u84 84),Z5298,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u38 38),Z6015,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2951 121),(R (R Z7188 u16 16) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z5419,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,Z6390,Z2255,Z2255⟩,⟨Z3337,(R (R Z7471 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R Z4841 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1556,Z5559,Z1556,Z1556⟩,⟨Z2415,Z6692,Z2415,Z2415⟩,⟨Z3608,Z7799,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5163 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1744 102),(R Z5801 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6938 u16 16) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3833⟩,⟨⟨Z1038,(R (R Z5330 u26 26) u90 90),Z1038,Z1038⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6148,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4285 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R (R Z7357 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z247,Z4628,Z247,Z247⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨Z2299,Z6472,Z2299,Z2299⟩,⟨Z3430,Z7539,Z3430,Z3430⟩⟩,⟨⟨Z497,(R Z4888 u76 76),Z497,Z497⟩,⟨Z1594,Z5642,Z1594,Z1594⟩,⟨Z2481,(R (R (R Z6788 u16 16) u80 80) u104 104),Z2481,Z2481⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R (R Z5207 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z5922,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2761 119),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4308 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2173,(R (R (R Z6308 u16 16) u80 80) u88 88),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4692,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨Z2344,(R Z6548 u28 28),Z2344,Z2344⟩,⟨Z3503,Z7614,Z3503,Z3503⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5685,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2551 121),(R Z6832 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨(R Z915 u90 90),Z5242,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1847 116),(R Z5990 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u119 Z2868 119),Z7114,(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R (R Z5401 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2243,(R Z6358 u88 88),Z2243,Z2243⟩,⟨(R Z3234 u64 64),(R (R (R (R Z7448 u16 16) u28 28) u80 80) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1495,Z5519,Z1495,Z1495⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6638,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3551,(R (R Z7743 u28 28) u104 104),Z3551,Z3551⟩⟩,⟨⟨Z651,(R (R Z5129 u84 84) u107 107),Z651,Z651⟩,⟨Z1706,Z5767,Z1706,Z1706⟩,⟨Z2629,Z6878,Z2629,Z2629⟩,Z3784⟩,⟨⟨Z969,(R (R Z5315 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1903 102),(R (R Z6044 u16 16) u80 80),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2955 121),(R (R Z7195 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4189 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨(R Z1282 u90 90),Z5424,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,(R Z6408 u88 88),Z2259,Z2259⟩,⟨Z3352,(R (R Z7483 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R Z4848 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,Z5565,Z1564,Z1564⟩,⟨Z2437,Z6734,Z2437,Z2437⟩,⟨Z3615,(R Z7843 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1751 102),(R Z5816 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6942 u16 16) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3841⟩,⟨⟨Z1050,(R (R Z5334 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R (R Z6173 u16 16) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7283 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4290 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1092,(R (R Z5358 u26 26) u90 90),Z1092,Z1092⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7399 u16 16) u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u102 Z286 102),Z4644,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨Z2313,(R Z6498 u88 88),Z2313,Z2313⟩,⟨Z3443,Z7548,Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z5061 u84 84),Z519,Z519⟩,⟨Z1600,Z5664,Z1600,Z1600⟩,⟨Z2507,Z6794,Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u65 Z854 65),Z5214,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5964,Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4312 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R (R Z6326 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u62 Z3181 62),(R (R (R Z7424 u16 16) u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4753 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),Z5494,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6576,Z2348,Z2348⟩,⟨Z3515,(R Z7639 u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1659,Z5692,Z1659,Z1659⟩,⟨Z2579,(R Z6840 u28 28),Z2579,Z2579⟩,Z3758⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨Z1859,Z5998,Z1859,Z1859⟩,⟨(R u57 Z2939 57),(R (R Z7132 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z88,Z4400,Z88,Z88⟩,⟨(R Z1206 u56 56),(R (R Z5406 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2247,Z6366,Z2247,Z2247⟩,⟨(R Z3260 u128 128),(R (R Z7455 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z387,(R Z4801 u76 76),Z387,Z387⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨Z2404,(R Z6656 u104 104),Z2404,Z2404⟩,⟨Z3577,(R (R Z7749 u28 28) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5148 u84 84) u107 107),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1720,Z5775,Z1720,Z1720⟩,⟨(R (R Z2638 u52 52) u55 55),Z6919,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3792⟩,⟨⟨Z982,(R (R Z5320 u26 26) u90 90),Z982,Z982⟩,⟨(R u102 Z1957 102),(R Z6084 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2959 121),(R (R Z7199 u16 16) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4200⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4590 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1359,Z5430,Z1359,Z1359⟩,⟨Z2279,Z6424,Z2279,Z2279⟩,⟨Z3372,Z7497,Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4864 u76 76),Z436,Z436⟩,⟨Z1580,Z5576,Z1580,Z1580⟩,⟨(R Z2449 u107 107),Z6744,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5193 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5827,Z1758,Z1758⟩,⟨(R u116 Z2706 116),(R Z6972 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3860⟩,⟨⟨Z1056,(R (R Z5339 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z6184,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R (R Z7298 u16 16) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4267 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4295 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u116 Z3106 116),(R (R Z7404 u16 16) u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4660,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R Z5473 u107 107),Z1393,Z1393⟩,⟨Z2320,(R Z6512 u88 88),Z2320,Z2320⟩,⟨Z3454,(R Z7581 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5072 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1604,Z5668,Z1604,Z1604⟩,⟨(R u57 Z2516 57),(R Z6801 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3715⟩,⟨⟨Z877,Z5218,Z877,Z877⟩,⟨Z1825,(R (R Z5972 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u120 (R u119 Z2854 119) 120),Z7082,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4340,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,(R (R Z6333 u16 16) u80 80),Z2200,Z2200⟩,⟨(R u126 Z3199 126),(R (R (R Z7436 u16 16) u80 80) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1476,Z5502,Z1476,Z1476⟩,⟨(R u62 Z2360 62),Z6592,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3522,(R Z7714 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z637,(R Z5092 u84 84),Z637,Z637⟩,⟨(R u65 Z1692 65),(R Z5754 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u52 52),(R Z6844 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3763⟩,⟨⟨Z942,Z5276,Z942,Z942⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z7163 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5411 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2251,Z6376,Z2251,Z2251⟩,⟨Z3321,(R (R Z7465 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z402 1),(R Z4807 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5551 u107 107),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2408,(R Z6675 u104 104),Z2408,Z2408⟩,⟨Z3593,(R (R Z7759 u28 28) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z705,(R Z5156 u84 84),Z705,Z705⟩,⟨(R Z1734 u38 38),(R Z5794 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u119 (R u116 Z2646 116) 119),(R (R Z6932 u16 16) u80 80),(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,Z3806⟩,⟨⟨Z1023,(R (R Z5325 u26 26) u90 90),Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u104 104),Z6124,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨(R Z2289 u107 107),Z6434,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3384,(R (R Z7512 u28 28) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4869 u76 76) u107 107),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1584,Z5590,Z1584,Z1584⟩,⟨(R Z2453 u107 107),(R Z6769 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R Z5198 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z5845,Z1768,Z1768⟩,⟨Z2729,Z7003,Z2729,Z2729⟩,Z3864⟩,⟨⟨Z1072,(R (R Z5344 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6196 u28 28),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3031 57),(R (R (R Z7302 u16 16) u80 80) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4282 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5350 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z6218,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),(R Z7333 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4620 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1376,(R Z5445 u107 107),Z1376,Z1376⟩,⟨(R Z2294 u76 76),Z6460,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4883 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1590,(R Z5617 u107 107),Z1590,Z1590⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6785 u16 16) u80 80),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3656⟩,⟨⟨(R u65 Z840 65),(R (R Z5203 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5890,Z1791,Z1791⟩,⟨(R Z2745 u55 55),Z7046,(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4300 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5378 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2164,(R (R Z6302 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7412 u16 16) u80 80) u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4680,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5480 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R Z6524 u88 88),Z2334,Z2334⟩,⟨Z3498,(R Z7607 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z555,(R (R (R Z5078 u26 26) u84 84) u90 90),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5678 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6813 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5235,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z5984,Z1836,Z1836⟩,⟨(R u120 (R u119 Z2860 119) 120),Z7099,(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5397 u26 26) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2210,Z6350,Z2210,Z2210⟩,⟨Z3211,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,(R Z5512 u107 107),Z1485,Z1485⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6632,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3546,(R Z7738 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z647 u78 78),(R Z5103 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1701 65),Z5761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),(R Z6864 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩,⟨⟨(R Z966 u84 84),Z5302,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R (R Z7189 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z141,Z4509,Z141,Z141⟩,⟨(R u121 Z1277 121),Z5421,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6402,Z2256,Z2256⟩,⟨Z3339,(R (R (R Z7474 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),(R Z4842 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z5560,Z1557,Z1557⟩,⟨Z2429,(R (R Z6716 u16 16) u80 80),Z2429,Z2429⟩,⟨Z3610,(R Z7808 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5164 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5806 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2694 116),(R (R Z6939 u16 16) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3835⟩,⟨⟨Z1044,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1044,Z1044⟩,⟨Z1977,(R Z6152 u104 104),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7268,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4286 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R (R Z5355 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u57 Z2095 57),Z6245,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z7359 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z261 14),Z4635,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1385,Z5450,Z1385,Z1385⟩,⟨Z2306,(R Z6476 u104 104),Z2306,Z2306⟩,⟨Z3434,(R Z7541 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z503,(R Z4897 u76 76),Z503,Z503⟩,⟨Z1595,Z5649,Z1595,Z1595⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6789 u16 16) u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),Z5210,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z5930,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2770 u118 118),(R (R Z7073 u16 16) u80 80),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4309 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z5383 u26 26) u90 90) u107 107),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2175,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7418 u16 16) u80 80) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4716,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1458,Z5489,Z1458,Z1458⟩,⟨Z2345,(R Z6554 u28 28),Z2345,Z2345⟩,⟨Z3505,(R Z7623 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5686,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2556,(R (R Z6834 u88 88) u104 104),Z2556,Z2556⟩,Z3739⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5246,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),(R Z5992 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 Z2869 119),(R Z7124 u88 88),(R u119 Z2869 119),(R u119 Z2869 119)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4392,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1199,(R (R Z5402 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2244,(R Z6359 u88 88),Z2244,Z2244⟩,⟨(R u119 Z3254 119),(R (R (R Z7449 u16 16) u28 28) u80 80),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1496,Z5522,Z1496,Z1496⟩,⟨Z2401,Z6639,Z2401,Z2401⟩,⟨Z3572,(R Z7744 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u14 Z657 14),(R Z5130 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R (R Z2634 u52 52) u55 55),Z6901,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3786⟩,⟨⟨Z971,(R (R Z5317 u26 26) u90 90),Z971,Z971⟩,⟨(R u102 Z1905 102),Z6052,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2956 121),(R (R Z7196 u16 16) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4190 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,Z4568,Z166,Z166⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨Z2260,Z6414,Z2260,Z2260⟩,⟨Z3353,Z7489,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4859 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,Z5566,Z1565,Z1565⟩,⟨Z2441,Z6735,Z2441,Z2441⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R Z5181 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1755 102),Z5817,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2700 116),(R Z6949 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3854⟩,⟨⟨Z1051,(R (R Z5335 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R (R Z6176 u16 16) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7287,Z3018,Z3018⟩,(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4291 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5359 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7400 u16 16) u80 80) u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),Z4648,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨Z2316,(R Z6500 u88 88),Z2316,Z2316⟩,⟨Z3445,(R Z7557 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z531,(R (R Z5064 u84 84) u107 107),Z531,Z531⟩,⟨Z1601,Z5665,Z1601,Z1601⟩,⟨(R u57 Z2509 57),(R Z6796 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u65 Z856 65),Z5215,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z5966,Z1820,Z1820⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R (R Z7077 u16 16) u80 80) u104 104),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R (R Z6328 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u62 Z3191 62),(R (R Z7427 u16 16) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4756 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),Z5495,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z6580,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3517,(R Z7646 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u52 52),(R Z6841 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3759⟩,⟨⟨Z926,Z5270,Z926,Z926⟩,⟨(R u116 Z1860 116),Z6000,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2941 57),(R Z7133 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4404,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5407 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2248,Z6368,Z2248,Z2248⟩,⟨Z3317,(R (R Z7461 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z4803 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z5530,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2405,Z6658,Z2405,Z2405⟩,⟨Z3579,(R Z7750 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5150 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1726,Z5785,Z1726,Z1726⟩,⟨(R u119 (R u116 Z2640 116) 119),(R Z6922 u28 28),(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩,Z3801⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5321 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1959 102),(R (R Z6111 u16 16) u80 80),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2960 121),Z7203,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4592 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,Z6428,Z2280,Z2280⟩,⟨Z3373,(R Z7502 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4866 u76 76),Z440,Z440⟩,⟨Z1581,Z5582,Z1581,Z1581⟩,⟨(R Z2450 u107 107),Z6748,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3620⟩,⟨⟨(R Z754 u80 80),(R (R Z5194 u26 26) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1762,Z5837,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6978,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3861⟩,⟨⟨Z1058,(R (R Z5340 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z6188,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7299 u16 16) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4268 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4296 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R (R Z5374 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2151,(R Z6276 u104 104),Z2151,Z2151⟩,⟨(R u116 Z3117 116),(R (R Z7405 u16 16) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4667,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1427,(R Z5474 u107 107),Z1427,Z1427⟩,⟨Z2321,(R (R Z6514 u88 88) u104 104),Z2321,Z2321⟩,⟨Z3455,(R Z7584 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1605,Z5670,Z1605,Z1605⟩,⟨(R u57 Z2518 57),Z6802,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨Z887,(R Z5226 u107 107),Z887,Z887⟩,⟨Z1827,Z5974,Z1827,Z1827⟩,⟨(R u120 (R u119 Z2855 119) 120),(R Z7084 u88 88),(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,(R (R Z3911 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4344,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R (R Z6334 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u126 Z3205 126),(R (R (R Z7437 u16 16) u80 80) u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1478,Z5505,Z1478,Z1478⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6604,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3528,(R (R Z7723 u88 88) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z638,(R (R Z5093 u84 84) u107 107),Z638,Z638⟩,⟨(R u65 Z1694 65),(R Z5755 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,Z3764⟩,⟨⟨Z943,(R Z5279 u107 107),Z943,Z943⟩,⟨Z1885,(R Z6010 u104 104),Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z7174,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4420,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1253 57),(R (R Z5413 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2252,(R Z6382 u104 104),Z2252,Z2252⟩,⟨Z3322,(R (R Z7468 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z404 1),(R Z4811 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,(R Z5552 u107 107),Z1553,Z1553⟩,⟨Z2411,(R Z6678 u104 104),Z2411,Z2411⟩,⟨Z3594,(R (R Z7760 u28 28) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5158 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1739 102),(R Z5796 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u119 Z2652 119),(R (R (R Z6935 u16 16) u80 80) u88 88),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3816⟩,⟨⟨Z1025,(R (R Z5326 u26 26) u90 90),Z1025,Z1025⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6130 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2964 121),(R Z7228 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨(R (R Z2290 u76 76) u107 107),Z6438,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3385,(R Z7515 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4870 u76 76) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1585,Z5597,Z1585,Z1585⟩,⟨Z2454,(R (R Z6779 u16 16) u80 80),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5852,Z1773,Z1773⟩,⟨Z2738,Z7018,Z2738,Z2738⟩,Z3866⟩,⟨⟨Z1073,(R (R Z5345 u26 26) u90 90),Z1073,Z1073⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6200,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3032 57),(R (R Z7303 u16 16) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4283 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,(R (R Z5351 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z7354 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4624,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1377,Z5446,Z1377,Z1377⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,⟨Z3427,(R (R Z7526 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4885 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1591,(R Z5624 u107 107),Z1591,Z1591⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6786 u16 16) u80 80),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R (R Z5204 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z5898,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u119 Z2757 119),Z7049,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4306 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5380 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2166,(R (R Z6304 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5482,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,(R Z6534 u28 28),Z2336,Z2336⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩,⟨⟨Z561,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z561,Z561⟩,⟨Z1633,(R Z5679 u107 107),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨(R Z913 u84 84),(R Z5238 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1842 u52 52),(R Z5986 u88 88),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u119 Z2862 119),(R Z7102 u104 104),(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4387 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5398 u26 26) u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2212,Z6352,Z2212,Z2212⟩,⟨(R (R Z3232 u55 55) u64 64),(R (R (R Z7446 u16 16) u28 28) u80 80),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨(R u126 Z2386 126),(R Z6634 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z7741 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z649 u78 78),(R Z5107 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),Z6865,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3782⟩,⟨⟨(R Z967 u84 84),(R (R Z5313 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1899 102),Z6018,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2953 121),(R (R Z7190 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4556 u107 107),Z161,Z161⟩,⟨(R u121 Z1279 121),(R Z5422 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,Z6404,Z2257,Z2257⟩,⟨Z3341,(R (R Z7476 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R Z4843 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,Z5561,Z1560,Z1560⟩,⟨Z2430,Z6727,Z2430,Z2430⟩,⟨Z3613,(R Z7823 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R Z5168 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1749 102),(R Z5809 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u116 Z2695 116),(R (R Z6940 u16 16) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3837⟩,⟨⟨Z1046,(R (R Z5332 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7273 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4287 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R (R Z5356 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6248,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u107 107),Z7379,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u14 Z264 14),Z4636,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1387,Z5453,Z1387,Z1387⟩,⟨Z2308,Z6484,Z2308,Z2308⟩,⟨Z3437,Z7542,Z3437,Z3437⟩⟩,⟨⟨Z514,(R (R (R Z5057 u26 26) u84 84) u90 90),Z514,Z514⟩,⟨Z1597,Z5652,Z1597,Z1597⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z6790 u16 16) u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3696⟩,⟨⟨(R u65 Z851 65),Z5212,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z5960,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2777 62),(R (R Z7074 u16 16) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4310 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1129,Z1129⟩,⟨Z2177,(R (R Z6316 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4719,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨Z2346,(R Z6556 u28 28),Z2346,Z2346⟩,⟨Z3509,Z7627,Z3509,Z3509⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5689,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2560,(R Z6835 u88 88),Z2560,Z2560⟩,Z3741⟩,⟨⟨Z917,Z5252,Z917,Z917⟩,⟨(R u116 Z1854 116),Z5994,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2877 119),(R Z7129 u28 28),(R u119 Z2877 119),(R u119 Z2877 119)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4396,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R (R Z5403 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2245,(R Z6360 u88 88),Z2245,Z2245⟩,⟨(R u119 Z3255 119),(R (R (R Z7450 u16 16) u28 28) u80 80),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1497,Z5524,Z1497,Z1497⟩,⟨Z2402,Z6642,Z2402,Z2402⟩,⟨Z3574,(R Z7745 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u14 Z659 14),(R Z5131 u84 84),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1714,Z5772,Z1714,Z1714⟩,⟨(R (R Z2635 u52 52) u55 55),(R (R Z6902 u16 16) u80 80),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3787⟩,⟨⟨Z973,(R (R (R Z5318 u26 26) u90 90) u107 107),Z973,Z973⟩,⟨Z1914,Z6056,Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R (R (R Z7197 u16 16) u80 80) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4576,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1352,Z5427,Z1352,Z1352⟩,⟨Z2261,Z6416,Z2261,Z2261⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z4861 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z5571,Z1566,Z1566⟩,⟨Z2443,(R Z6737 u88 88),Z2443,Z2443⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R Z5188 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1756 102),Z5819,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6955,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3858⟩,⟨⟨Z1053,(R (R Z5336 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6178,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z7293 u16 16) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4265 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4292 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),(R (R Z5361 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z7401 u16 16) u28 28) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4652,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨Z2318,(R Z6506 u88 88),Z2318,Z2318⟩,⟨Z3451,Z7561,Z3451,Z3451⟩⟩,⟨⟨(R Z540 u76 76),(R Z5065 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1602,Z5666,Z1602,Z1602⟩,⟨(R u57 Z2512 57),Z6798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨Z859,Z5216,Z859,Z859⟩,⟨Z1822,Z5968,Z1822,Z1822⟩,⟨(R u120 (R u119 Z2852 119) 120),(R (R Z7078 u16 16) u80 80),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R (R (R Z6330 u16 16) u80 80) u104 104),Z2188,Z2188⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7428 u16 16) u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1471 u30 30),Z5498,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),(R Z6584 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,(R (R Z7688 u28 28) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z609 14),(R Z5088 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1672 1),Z5701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),(R Z6842 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3760⟩,⟨⟨Z938,Z5271,Z938,Z938⟩,⟨(R u116 Z1864 116),Z6002,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2942 57),Z7141,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4407,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1208 u56 56),(R (R Z5408 u26 26) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2249,Z6370,Z2249,Z2249⟩,⟨Z3318,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4804 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z5531,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2406,Z6664,Z2406,Z2406⟩,⟨Z3589,(R Z7751 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5152 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1727,(R Z5790 u107 107),Z1727,Z1727⟩,⟨(R u119 (R u116 Z2644 116) 119),Z6923,(R u119 (R u116 Z2644 116) 119),(R u119 (R u116 Z2644 116) 119)⟩,Z3803⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5322 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u102 Z1968 102),(R (R Z6112 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2961 121),(R Z7205 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4224⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4594 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1364 u28 28),Z5433,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z6430 u104 104),Z2282,Z2282⟩,⟨Z3375,Z7503,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z441 14),(R Z4867 u76 76),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1582,Z5583,Z1582,Z1582⟩,⟨Z2451,(R (R Z6749 u16 16) u80 80),Z2451,Z2451⟩,Z3633⟩,⟨⟨Z811,(R (R Z5195 u26 26) u90 90),Z811,Z811⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6982 u28 28) u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3862⟩,⟨⟨Z1067,(R (R Z5342 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6190 u88 88),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3029 57),(R (R Z7300 u16 16) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4297 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5375 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨(R Z3120 u128 128),(R (R (R Z7406 u16 16) u80 80) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5475 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R (R Z6516 u88 88) u104 104),Z2325,Z2325⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,(R Z5672 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨Z897,Z5228,Z897,Z897⟩,⟨Z1829,Z5976,Z1829,Z1829⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z7085 u28 28),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,Z3942⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,(R (R Z6336 u16 16) u80 80),Z2206,Z2206⟩,⟨(R u126 Z3206 126),(R (R (R Z7438 u16 16) u80 80) u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1479,Z5508,Z1479,Z1479⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6610 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3531,(R Z7733 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z641,(R Z5095 u84 84),Z641,Z641⟩,⟨(R u65 Z1695 65),(R Z5756 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u52 52),Z6856,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3775⟩,⟨⟨Z958,Z5285,Z958,Z958⟩,⟨Z1888,(R Z6012 u104 104),Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z7175,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5414 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,(R Z6384 u104 104),Z2253,Z2253⟩,⟨Z3326,(R (R (R Z7469 u16 16) u80 80) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z405 1),(R Z4839 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1554,(R Z5553 u107 107),Z1554,Z1554⟩,⟨Z2412,(R Z6680 u104 104),Z2412,Z2412⟩,⟨Z3595,(R Z7763 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5159 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R Z5798 u107 107),Z1740,Z1740⟩,⟨(R u119 Z2657 119),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3823⟩,⟨⟨Z1028,(R (R Z5327 u26 26) u90 90),Z1028,Z1028⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6138,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2965,(R Z7244 u88 88),Z2965,Z2965⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4608 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,Z5439,Z1373,Z1373⟩,⟨(R (R Z2291 u76 76) u107 107),Z6440,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3386,(R (R Z7517 u88 88) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4872 u76 76) u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1586,(R Z5608 u107 107),Z1586,Z1586⟩,⟨Z2459,(R (R Z6780 u16 16) u80 80),Z2459,Z2459⟩,Z3647⟩,⟨⟨(R u1 Z825 1),(R (R Z5200 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z5858,Z1787,Z1787⟩,⟨(R Z2740 u55 55),(R Z7027 u104 104),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3868⟩,⟨⟨Z1074,(R (R Z5346 u26 26) u90 90),Z1074,Z1074⟩,⟨(R Z2052 u38 38),Z6208,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3033 57),Z7307,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29020 ok29020)
