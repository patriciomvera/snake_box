import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 7305793455477668479024) (lf 57349)) (node (lf 864779649745649808) (lf 131957099724906) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115288670369) (lf 9150611993433217990732) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909938767) (lf 7453376395475658784780) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1188989884648439812) (lf 1106006) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1515657) (lf 8633977040986658373676) (lf 1515657) (lf 1515657)) (node (lf 56630687948871) (lf 134702523793446) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081609) (lf 7453376399873705295892) (lf 16712081609) (lf 16712081609))) (node (node (lf 5435957257) (lf 981890280943468608) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 8634058124478226456714) (lf 7453205256490795139080) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192107185) (lf 7305676349792728727578) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738740763) (lf 105564659515436) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 900825484362317888) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948557) (lf 5534689831825006821388) (lf 16174948557) (lf 16174948557)) (node (lf 3318163) (lf 7969885242734605287460) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335429) (lf 3342667) (lf 909834889216999492) (lf 1335429)) (node (lf 29140078338083) (lf 8633913981795782049820) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 8855473099850629562452) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 828744804740546580) (lf 6913024067) (lf 6913024067))) (node (node (lf 80999653353768227677749252) (lf 810742494416699403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 9150566939844758159404) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852103) (lf 134703731163210) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962059) (lf 7305658333195195957270) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 900819986804178998) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871749) (lf 7453232278088559411208) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 8781559990880253329434) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 136351522422836) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9150566950839874437184) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 5682272791614206427148) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 936849888703545382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 118759604600920) (lf 2483101701)) (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9150621008329054142554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778552356) (lf 6272631656766815633428) (lf 6778552356) (lf 6778552356))) (node (node (lf 253969) (lf 1116987274916986924) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 7379562419573154644020) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 630578720930889736) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 7305793441184017317910) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 131950455947350) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 8855419040162426601526) (lf 12550856883) (lf 12550856883)) (node (lf 7449747535) (lf 7674638242969750470664) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 972878685319921696) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971467526284) (lf 112163608428616) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 8486457146985404858440) (lf 1564735) (lf 1564735)) (node (lf 1098995421161226388) (lf 6272613637970259607564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195163) (lf 909818390502785062) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 7969903274725300846660) (lf 13221666949)) (node (lf 11879637157) (lf 7527091331768779194412) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 1103492968507588616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433739) (lf 918834388870463542) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 8412634130898297126964) (lf 3154468903) (lf 3154468903)) (node (lf 58829174300739) (lf 6493929528659879837704) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175194287) (lf 6493974574551758274586) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230220957683957892) (lf 1080992560946429963) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 8634031091878768312378) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 62127843434573) (lf 7969876220142187741192) (lf 62127843434573) (lf 62127843434573)) (node (lf 16711884985) (lf 7453250307880231714852) (lf 16711884985) (lf 16711884985))) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 8634103157169387765832) (lf 105015911309471) (lf 105015911309471)) (node (lf 1549304248486510664) (lf 828759097855049740) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3309863) (lf 7453376411968333201450) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 7453376415266868084784) (lf 548869)) (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 106115221553312) (lf 981901273039814740) (lf 106115221553312) (lf 106115221553312)) (node (lf 1576312102153994270) (lf 7674755338759085572108) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1138699) (lf 15301640203) (lf 1138699) (lf 1138699)) (node (lf 58826892337187) (lf 9150503889449974857772) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768226848774) (lf 1103490772168654896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664420122824) (lf 909808494898135060) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9731940489) (lf 109956934729739) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 8486529193584326639668) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388921925) (lf 6272631650169745866760) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177937) (lf 882806692369694746) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008792731) (lf 11543429164) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 8633977051981774651456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027399313) (lf 6124985642184786214924) (lf 14027399313) (lf 14027399313)) (node (lf 3227913) (lf 909817290991157284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3260753) (lf 909835988728627270) (lf 1335431)) (node (lf 10773132750418740527108) (lf 8633977032190565351452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235375299) (lf 1080983764853276758) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136196747268) (lf 918828887084204043) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 9150611975841031946284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 5682227753418909384712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 7305703369191469744150) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3422740499) (lf 1080976068271767563) (lf 3422740499) (lf 3422740499)) (node (lf 12953460881) (lf 8633977046484216512566) (lf 12953460881) (lf 12953460881)) (node (lf 114912724033677) (lf 6494019600652427411464) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 17594132414484) (lf 128655075131446) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 9150666030031676768320) (lf 34088820293658) (lf 34088820293658)) (node (lf 48933972369429) (lf 7453160222693544607756) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178773) (lf 7305766428382346068006) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 7453367415764194721854) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 8634112140179386712092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 9150639028225121796196) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 7674584206371291693076) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385035) (lf 918833285130780683) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 8633941016587685855284) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 6124985639985762959368) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 882787996645490710) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981059645083369476) (lf 1035947767908483083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 7379562422871689527354) (lf 12550824083) (lf 12550824083)) (node (lf 6375989319) (lf 855785093397463048) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 981894675970048072) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 48934106488855) (lf 7453205258689818394636) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326235) (lf 7453277332776530870314) (lf 3326235) (lf 3326235)))) (node (node (node (lf 73735) (lf 12080701492) (lf 7674755370644922777670) (lf 73735)) (node (lf 1450151) (lf 8633895976193365557292) (lf 1450151) (lf 1450151)) (node (lf 8412670172895966150788) (lf 1103490769752735756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 7674638249566820237332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 1053942377691824182) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 954862082821095476) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385788735498) (lf 7453160220494521352200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 7453205266386399789082) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777031044682629126) (lf 94568469331996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1053944574500323386) (lf 1499191) (lf 1499191)) (node (lf 12396576851988690042896) (lf 7674737322161552801800) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577847487) (lf 882806693040783396) (lf 16577847487) (lf 16577847487))) (node (node (lf 10625612834976808796176) (lf 15301640278) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292335) (lf 9150620998433449492552) (lf 12819292335) (lf 12819292335)) (node (lf 136354006204616) (lf 891813890684928012) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244331) (lf 7969903260431649685546) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 7674755358550294872112) (lf 548875)) (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 6644342851) (lf 1117009263874195540) (lf 6644342851) (lf 6644342851)) (node (lf 14497218720) (lf 7969930265536739541004) (lf 14497218720) (lf 14497218720))) (node (node (lf 614411) (lf 15704612970) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 8634031084182186917932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486430125394151096454) (lf 134704134553680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 60480320978986) (lf 7453178242589612261398) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805715081) (lf 1035937872303685643) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 9150620987438333214772) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43985633099844) (lf 7305649318299359805448) (lf 43985633099844) (lf 43985633099844)) (node (lf 1085498367919390896) (lf 7305793443383040573466) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073885339) (lf 131952938975276) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 9150503900445091135552) (lf 136901614297269) (lf 136901614297269)) (node (lf 5839167571) (lf 7010429357724455305228) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 7453250308979743342630) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1071965575314260038) (lf 1597579)) (node (lf 12148056227) (lf 8486421093999130017820) (lf 12148056227) (lf 12148056227)) (node (lf 46734143692867) (lf 1080990361923141718) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 7231817312605183361044) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 94567060389932) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 7379517383576880857140) (lf 26941055131661) (lf 26941055131661)) (node (lf 396360752573218824) (lf 6272523563778688778248) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 16175177963) (lf 882806692101259286) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9150503894947532996662) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 7453250292487068925960) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 7453250305681208459296) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 125356808634426) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 8412634141893413404744) (lf 105015911276699) (lf 105015911276699)) (node (lf 46734747664404) (lf 6272586616372495335436) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326229) (lf 7674728331454972461094) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7674755366246876266558) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9150666010240467468316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 9150666053121420951658) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780423) (lf 7305658332095684329492) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647215) (lf 981883680853491723) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 900818887292551220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13490495625) (lf 7305577260705321746440) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143666798638) (lf 891795195900248086) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 99516339626117) (lf 1053967664244621323) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 7822320309438543102010) (lf 3557179428) (lf 3557179428)) (node (lf 14027448519) (lf 936849886690279432) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 7674737335355692335136) (lf 2023655) (lf 2023655))) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405487) (lf 1080973869248593992) (lf 106115691405487) (lf 106115691405487)) (node (lf 65426780905495) (lf 828753600296828940) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277089) (lf 909828291207708714) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 12483387450) (lf 8781587036667273412678) (lf 1122439)) (node (lf 11879620745) (lf 7379562415175108132908) (lf 11879620745) (lf 11879620745)) (node (lf 47833655337027) (lf 1103492969312894996) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892581) (lf 936849887495585812) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581133446) (lf 918836583665713163) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 8634031088580233429044) (lf 12819243183) (lf 12819243183)) (node (lf 129206375243971) (lf 5903651732698609958920) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 7453223280784909303834) (lf 1974385) (lf 1974385))) (node (node (lf 86871553228934) (lf 116558702215196) (lf 86871553228934) (lf 86871553228934)) (node (lf 531458844581576726) (lf 8486529196882861523002) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 114912858317001) (lf 7674755336560062316552) (lf 114912858317001) (lf 114912858317001)) (node (lf 1949886) (lf 7305766427282834440228) (lf 1949886) (lf 1949886))) (node (node (lf 1297071879269613584) (lf 16643981398) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35738356162593) (lf 954875276960628812) (lf 35738356162593) (lf 35738356162593)) (node (lf 51683154083866) (lf 101164465766412) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211569) (lf 891813893100847152) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 909831590682116158) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 7379517370382741323804) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8634103163766457532500) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 819740903416971292) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 1026915279752052780) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 1103496271203270726) (lf 1646665) (lf 1646665)) (node (lf 131407546245323) (lf 7305649325995941199894) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14027071633) (lf 1117002666804314123) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 7822284278442500816950) (lf 12953460911) (lf 12953460911)) (node (lf 43985633050636) (lf 6494001586253917896712) (lf 43985633050636) (lf 43985633050636)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 116560312827956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184565) (lf 8486457142587358347328) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107586627) (lf 7674512144379207122956) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 855785095410728998) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 1071967774337515594) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1035913683047989276) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 8486529214475047567450) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7231844334202947633172) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 1053936877918584843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26391299309580) (lf 9150404814656219037748) (lf 26391299309580) (lf 26391299309580)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 972878684648833046) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 1080980467862077524) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 1026920777310191670) (lf 12282405043) (lf 12282405043)) (node (lf 1695823) (lf 828759097586614280) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 882806692772347936) (lf 2007269) (lf 2007269))) (node (node (lf 720662262378037388) (lf 116561118134336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454618) (lf 9150503904843137646664) (lf 104466155454618) (lf 104466155454618)) (node (lf 117112149942421) (lf 7231817308207136849932) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 7969885243834116915238) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 112159246352395) (lf 7969885260326791331908) (lf 10000375941)) (node (lf 15503515811) (lf 8486313016404165951532) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 1103478674856214536) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 828755799856988180) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302673) (lf 1080962874132037643) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 8855337974269622157364) (lf 3288719403) (lf 3288719403)) (node (lf 14564270217) (lf 666607517949919240) (lf 14564270217) (lf 14564270217)) (node (lf 132507192090831) (lf 7969930271034297679894) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810733704834072708) (lf 1080990361923141643) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 8486403096093294919738) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040714439) (lf 7453340364479616499720) (lf 16040714439) (lf 16040714439)) (node (lf 8121139288) (lf 7305658340891777351716) (lf 8121139288) (lf 8121139288))) (node (node (lf 10805829787) (lf 136353133035596) (lf 10805829787) (lf 10805829787)) (node (lf 12953575607) (lf 8634058121173113978952) (lf 12953575607) (lf 12953575607)) (node (lf 66526426882121) (lf 828755799320117260) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 7453340383171314171946) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 900814489246040108) (lf 1351817) (lf 1351817)) (node (lf 56630687899719) (lf 1103490770692259866) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892553) (lf 7453340371076686266388) (lf 1892553) (lf 1892553))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1035926877187522612) (lf 16040452267) (lf 16040452267)) (node (lf 129207314800843) (lf 6493974564656153624584) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129789599792) (lf 7453232287984164061210) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1269787) (lf 128653330300956) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 9150639005135377612858) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948559) (lf 7969930263337716285448) (lf 16174948559) (lf 16174948559)) (node (lf 3195139) (lf 7969876235535350530084) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893777) (lf 128658162139236) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362469408) (lf 1080976068271849548) (lf 4362469408) (lf 4362469408)) (node (lf 14698561690) (lf 7305793435686459179020) (lf 14698561690) (lf 14698561690)) (node (lf 3326257) (lf 101166881685552) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7453367408067613327408) (lf 90117)) (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 9150621000632472748108) (lf 106115624272048) (lf 106115624272048)) (node (lf 1576312102422495310) (lf 7674737324360576057356) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1188989885118226438) (lf 1138774) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 828759099600830600) (lf 8855337969871575646252) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 1103490771497566246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040049) (lf 7674737328758622568468) (lf 2040049) (lf 2040049))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 8634058110177997701172) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634058123378647646346) (lf 7674566185375712411656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194321) (lf 7453250302382673575962) (lf 16175194321) (lf 16175194321))) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 8043681241621995257920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432081) (lf 5682263784414951669772) (lf 14027432081) (lf 14027432081)) (node (lf 3350935) (lf 891802892481642532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3178833) (lf 936856486981271620) (lf 1597573)) (node (lf 55528894275619) (lf 9150449837458353291292) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 7010438369321756573716) (lf 7181459523) (lf 7181459523))) (node (node (lf 81000833945388945089052676) (lf 819749699241558060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 8486529189186280128556) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453641) (lf 1103500669920936016) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 7453232285785140805654) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 8043681236124437119030) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 7674593206973476683784) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 8781587012478017601562) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 109963377180726) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 9150611986836148224064) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569875) (lf 828744804203675660) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 972878685722574886) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 1071975470918910040) (lf 4630585349)) (node (lf 125906229502117) (lf 8634103132980131954716) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9150639022727563657306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 6493992585651732906004) (lf 15906676933) (lf 15906676933))) (node (node (lf 385041) (lf 819754097556504628) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 7822284277342989189172) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 5534689829625983565832) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906480301) (lf 7453367393773962166294) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 131950724382806) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 5302214727) (lf 7969786148149640167432) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 101165807943712) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 8634031099575349706824) (lf 35738356244535) (lf 35738356244535)) (node (lf 1098997070629994644) (lf 828750301761896460) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244315) (lf 7969930279830390702118) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 7969930296323065118788) (lf 13221798021)) (node (lf 12416508069) (lf 7822239236948668891180) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 1103500665089097736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 7010555462912068419604) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695883) (lf 954863185889493046) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 8486421107193269551156) (lf 4228243499) (lf 4228243499)) (node (lf 99739700883462732043010058) (lf 828744803935240200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943847) (lf 828750302701420570) (lf 16040943847) (lf 16040943847))) (node (node (lf 954862087519248516) (lf 1117021359509012586) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 8855392020763685584954) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843434569) (lf 882780300064096264) (lf 62127843434569) (lf 62127843434569)) (node (lf 1121531563521802424) (lf 828759099465662500) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 8855464086054305038408) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 7305703363693911605260) (lf 14564368585) (lf 14564368585)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 7674737344151785357360) (lf 548871)) (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1035944469373567060) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 7969903243938975268876) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 106507) (lf 15301959780) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 954857684774584364) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768159698950) (lf 1103492971191943216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 936830092662407188) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 1026930675263766600) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 8634103146174271488052) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921869) (lf 6493992579054663139336) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177905) (lf 891813891624452122) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 8855337980866691924032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16174948497) (lf 6272559594774731063308) (lf 16174948497) (lf 16174948497)) (node (lf 3260681) (lf 7969930278730879074340) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3342673) (lf 936857586492899398) (lf 1597575)) (node (lf 10773348923200854310916) (lf 9150485866255372320796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 1117012562409111638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 6272586620770541846548) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 954857684640038919) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 9150620983040286703660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166948361) (lf 5903588682303826657288) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458493610) (lf 7453277321781414592534) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5570224147) (lf 1117004866834595916) (lf 5570224147) (lf 5570224147)) (node (lf 16174817457) (lf 8855337975369133785142) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323533) (lf 828755799051681800) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635))) (node (node (lf 17594132414476) (lf 136351656640566) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 7822338331533634011208) (lf 34088820228122) (lf 34088820228122)) (node (lf 48933972254741) (lf 7674521151578461880332) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 7453340380972290916390) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 7453376422963449479230) (lf 2483200005)) (node (lf 30239724199971) (lf 8855473069064303984668) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 9150666049822886068324) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 6272640663966070390804) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385031) (lf 954862086109429812) (lf 385031) (lf 385031)) (node (lf 130303739076749) (lf 9150449850652492824628) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 6493920521460625080328) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897071) (lf 7453376400973216923670) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840616371454885892) (lf 1080983766396960858) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6863008549520194945170) (lf 7822284280641524072506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449731143) (lf 882806691161735176) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7674728328156437577760) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 1026930672914841672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232641470535) (lf 828752500785184780) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178785) (lf 792726999214194730) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 12080734260) (lf 909835982688829510) (lf 188423)) (node (lf 1515687) (lf 9150404810258172526636) (lf 1515687) (lf 1515687)) (node (lf 8412670172896167501956) (lf 134702523645972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 882806691967041556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8043735278220454035508) (lf 7449600047) (lf 7449600047)) (node (lf 120410416455883) (lf 7674521149379438624776) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 6272631660065350516762) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044239291965446) (lf 100066027552796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 1080966172667199546) (lf 30239992635415) (lf 30239992635415)) (node (lf 101553901283135817486237712) (lf 7969885227341442498568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2015470) (lf 891813892295540772) (lf 2015470) (lf 2015470))) (node (node (lf 1297054836638056464) (lf 15435874390) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819292319) (lf 8855491107652069310536) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 909828289194442764) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 909820589526040618) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 909823888060923952) (lf 286739)) (node (lf 11476983971) (lf 7527082315773431414812) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 8634058127770183745620) (lf 5033746499) (lf 5033746499)) (node (lf 1769632) (lf 936825694615896076) (lf 1769632) (lf 1769632))) (node (node (lf 1155211) (lf 16107233392) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8855392013067104190508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035937878814244998) (lf 1103490773510832196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 60480320782378) (lf 7231844335302459260950) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879456905) (lf 1053952273028038728) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 9150639001836842729524) (lf 11879702701) (lf 11879702701)) (node (lf 360330306353922060) (lf 7453223270889304653832) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 974947) (lf 7453367395972985421850) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 954868679890862144) (lf 12953526455) (lf 12953526455)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342681) (lf 936859785516154954) (lf 1335443)) (node (lf 125905692565667) (lf 8633995046589074866204) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128323) (lf 1080992560946430038) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442819) (lf 7305604288900155785236) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552966797) (lf 981879285827190828) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 6493884492663606050824) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726117) (lf 891813891356016662) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161191059) (lf 1053958870097805396) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8412670160794827784246) (lf 3691421747) (lf 3691421747)) (node (lf 1062963875027697804) (lf 7674611221371986198536) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 128655343566906) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 8486421118188385828936) (lf 105015911211163) (lf 105015911211163)) (node (lf 48384216432660) (lf 6493947545257412608012) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162391) (lf 7969876236634862157862) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 1105931) (lf 909831584642318398) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 7379508371979579588652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 1103463281693196296) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7453232284685629177876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 8043681235024925491252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564335817) (lf 7453151213295266594824) (lf 14564335817) (lf 14564335817)) (node (lf 13503516619794991923246) (lf 7674755344256643710998) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670533) (lf 1080989262411497483) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 900822185827434554) (lf 3557179412) (lf 3557179412)) (node (lf 16040730831) (lf 972878683709308936) (lf 16040730831) (lf 16040730831)) (node (lf 2023607) (lf 7674755349754201849888) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 116561923440716) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 1117002666804428872) (lf 106115691405471) (lf 106115691405471)) (node (lf 1777753) (lf 7305658327697637818380) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 936849888971980842) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 12886007872) (lf 972886377472131142) (lf 1237127)) (node (lf 1450149) (lf 7822284272944942678060) (lf 1450149) (lf 1450149)) (node (lf 56629748359235) (lf 1103489670912180246) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974503) (lf 101165002637332) (lf 1974503) (lf 1974503))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 8855392017465150701620) (lf 16040468655) (lf 16040468655)) (node (lf 129207314784459) (lf 828747002958528520) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 6272640667264605274138) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100065692762246) (lf 10469687324) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091763) (lf 8855464078357723643962) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027448525) (lf 7969903241739952013320) (lf 14027448525) (lf 14027448525)) (node (lf 16510730430) (lf 7453340379872779288612) (lf 16510730430) (lf 16510730430))) (node (node (lf 106113677910173) (lf 128657491050586) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362584112) (lf 8486457149184428113996) (lf 4362584112) (lf 4362584112)) (node (lf 50033282596890) (lf 1071957875780075532) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244337) (lf 909828291610361904) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 972881985465417790) (lf 1106053)) (node (lf 15235113123) (lf 7527091322972686172188) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 8855464092651374805076) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 6124994653782087483412) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 1080958476085805100) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453701) (lf 1103500669249847366) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 7453223278585886048278) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027202705) (lf 1117002668079775816) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 8043645207327418089526) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724082885) (lf 828753600028393480) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7674755346455666966554) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 12080300084) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 9150539929242110165056) (lf 16711622837) (lf 16711622837)) (node (lf 14698586323) (lf 7969660049559096819724) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 882806693175001126) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3277151) (lf 972891881070067792) (lf 1089541)) (node (lf 15369347237) (lf 1080949679992782876) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 8634103167064992415834) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778798148) (lf 7305631310497920057364) (lf 6778798148) (lf 6778798148))) (node (node (lf 7527046286980976582794) (lf 1053936880133685292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741830492172) (lf 7379535397975390371892) (lf 24741830492172) (lf 24741830492172)) (node (lf 119311039013063) (lf 7453115184498247565320) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177933) (lf 101165136855062) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1035927976699150390) (lf 12550840499) (lf 12550840499)) (node (lf 5436465227) (lf 7231916385199915925512) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 891813892027105312) (lf 2007253) (lf 2007253))) (node (node (lf 87971467575444) (lf 12885606464) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 954873077937373256) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311307415701) (lf 7305604284502109274124) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 891803991993270310) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 9060401163) (lf 891820484667686980) (lf 11074117765)) (node (lf 15503581351) (lf 8633886968994110799916) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 134702523547656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 7010528441314304147476) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433745) (lf 1116991672695062580) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 9150485879449511854132) (lf 3288719399) (lf 3288719399)) (node (lf 7969930299079227113608) (lf 5903633718300100444168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192090799) (lf 936831192174034966) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954848892909928580) (lf 1117019160485757030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517816152213) (lf 8633977048683239768122) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071971074416656582) (lf 7305793433487435923464) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 991350) (lf 7453232293481722200100) (lf 991350) (lf 991350))) (node (node (lf 10805829783) (lf 14227783764) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 8855419050058031251528) (lf 12953575599) (lf 12953575599)) (node (lf 66526426865737) (lf 7305676342096147333132) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 7305793452179133595690) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 13691347020) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 8043681230626878980140) (lf 12416589961) (lf 12416589961)) (node (lf 47834057990211) (lf 1103492969715548186) (lf 47834057990211) (lf 47834057990211)) (node (lf 1974501) (lf 7305793440084505690132) (lf 1974501) (lf 1974501))) (node (node (lf 5435957261) (lf 954868679756480519) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1053941275965440052) (lf 12819226791) (lf 12819226791)) (node (lf 129207314768067) (lf 828750301493461000) (lf 129207314768067) (lf 129207314768067)) (node (lf 7583957040) (lf 6494019610548032061466) (lf 7583957040) (lf 7583957040))) (node (node (lf 32437673631771) (lf 136349911810076) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841255) (lf 9150666026733141884986) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432137) (lf 936823495592640520) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 882795693226885156) (lf 3227907) (lf 3227907))) (node (node (lf 10805813393) (lf 131956697071716) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389105) (lf 1117004865827684428) (lf 106115691389105) (lf 106115691389105)) (node (lf 14698496154) (lf 7453367388276404027404) (lf 14698496154) (lf 14698496154)) (node (lf 3211583) (lf 1071957878195994672) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 7674728336952530599984) (lf 155653)) (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272032) (lf 9150639015030982262860) (lf 106115624272032) (lf 106115624272032)) (node (lf 12913148743045081579550) (lf 7969885229540465754124) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 13490069641) (lf 14630871130) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1103492970520854566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974473) (lf 891794096388620308) (lf 1974473) (lf 1974473))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 8855419039062914973748) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058124478159274122) (lf 720650713478463496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194289) (lf 7305703371390492999706) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 8412616123096857378880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579089) (lf 5903624713299868942348) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 7674755351953225105444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3211601) (lf 972885284000301124) (lf 1138823)) (node (lf 55528894341157) (lf 8412616103305648078876) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 9150639019429028773972) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 7305586274501646270484) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 819749699509993516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 8634103141776224976940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964745) (lf 5460866824533992112136) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 7674593214670058078230) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3422724115) (lf 1053954470104891403) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607917) (lf 8412616117599299239990) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871693) (lf 747672311242735624) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 7305649331493499338784) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 116560447045686) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 9150620994035402981440) (lf 32439015923739) (lf 32439015923739)) (node (lf 981901281160872082) (lf 7231799293808627335180) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 101166210596902) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 130854232637534) (lf 1409392645)) (node (lf 125905692565637) (lf 8855464061865049227292) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 9150666044325327929434) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 7305649324896429572116) (lf 15906676901) (lf 15906676901))) (node (node (lf 647185) (lf 900818890580885556) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 8043645206227906461748) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512009) (lf 5682263782215928414216) (lf 13490512009) (lf 13490512009)) (node (lf 8855504637150434525356) (lf 7674728322658879438870) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182836931262867980292) (lf 136348502523990) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 9150611981338590085174) (lf 12282388627) (lf 12282388627)) (node (lf 6375989323) (lf 792708307516522504) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7305766425083811184672) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 13422477384) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 8855392028460266979400) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232775721031) (lf 7231844329804901122060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277083) (lf 828759099868315690) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 936856480941473860) (lf 7231862348606289805445)) (node (lf 1368229) (lf 8043600165833586163756) (lf 1368229) (lf 1368229)) (node (lf 8412634141899923931268) (lf 134699301978120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 7305703368091958116372) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302663) (lf 100064886964278) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 8633995059783214399540) (lf 7449468971) (lf 7449468971)) (node (lf 99740291179273090748661770) (lf 7231799291609604079624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994799) (lf 7231844337501482516506) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 1117021359777448042) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 9150539925943575281722) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843418185) (lf 8781532959386884407304) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007277) (lf 7305703376888051138596) (lf 2007277) (lf 2007277))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 9150611991234194735176) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 7453277316283856453644) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 7969885246033140170794) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 7969885249331675054128) (lf 155659)) (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1053958868151484500) (lf 4765294659) (lf 4765294659)) (node (lf 14564335777) (lf 909804096851623948) (lf 14564335777) (lf 14564335777))) (node (node (lf 221195) (lf 15436144742) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8043735273822407524396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113812943986883) (lf 134703463465030) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 6272586621870053474326) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 1026930675532202056) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 9150611980239078457396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 828752500516749320) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 909828290133966874) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 9150485886046581620800) (lf 106115288719541) (lf 106115288719541)) (node (lf 8855378520966094717072) (lf 6493920523659648335884) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293449) (lf 936838888755429412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3178841) (lf 972886383511928902) (lf 1204363)) (node (lf 10773348927598900822020) (lf 7822338307344378200092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 1035953265466703958) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 6493947549655459119124) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 954857688062918700) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 9150638997438796218412) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 6051162634893771505672) (lf 48933703852041) (lf 48933703852041)) (node (lf 1062978719843958954) (lf 7674638250666331865110) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 9150485880549023481910) (lf 132504104607889) (lf 132504104607889)) (node (lf 130305886822541) (lf 7231889363602151653384) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 7453232291282698944544) (lf 2023603) (lf 2023603))) (node (node (lf 15944663597068) (lf 116560715481146) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 918844280918343752) (lf 32438948806682) (lf 32438948806682)) (node (lf 48384216547396) (lf 6051225687487578062860) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227925) (lf 7305793449980110340134) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 7674737351848366751806) (lf 4630683653)) (node (lf 56628540203047) (lf 9150620974244193681436) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 9150639029324633423974) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 6494001592850987663380) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 954862082686615563) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 7527172400960118521908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270277) (lf 828743704423596040) (lf 14564270277) (lf 14564270277)) (node (lf 13503521126143666995246) (lf 7674737329858134196246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 1117012563684425818) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 9150449853951027707962) (lf 1482805) (lf 1482805)) (node (lf 7449862223) (lf 891813890416492552) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 882793494203629600) (lf 2040055) (lf 2040055))) (node (node (lf 2080595991) (lf 128656283091016) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 1035937872303800392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232641372183) (lf 7305649320498383061004) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 882806693443436586) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 12214919222) (lf 7969930297422576746566) (lf 319495)) (node (lf 1368201) (lf 7379535393577343860780) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 891813891221798932) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 1116992772475125814) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 8412670159695316156468) (lf 11879702699) (lf 11879702699)) (node (lf 129206509478091) (lf 7969669054559328321544) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 6493992588950267789338) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 8634058113476532584506) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716465226540220432) (lf 891787499318853640) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16510730430) (lf 909828290805055524) (lf 16510730430) (lf 16510730430))) (node (node (lf 10625612834976808796176) (lf 15704342614) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084410014100092207262) (lf 9150639012831959007304) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 8781559999676346351658) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 7969930285327948841008) (lf 548883)) (node (lf 12013854883) (lf 8412526031313100505116) (lf 12013854883) (lf 12013854883)) (node (lf 6644359235) (lf 9150566961834990714964) (lf 6644359235) (lf 6644359235)) (node (lf 1704096) (lf 5682272796012252938260) (lf 1704096) (lf 1704096))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 9150539918246993887276) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278150) (lf 1103500669115629636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 58830449360938) (lf 7305631311597431685142) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14026940553) (lf 1080973870792310856) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 9150666023434607001652) (lf 106114751783085) (lf 106114751783085)) (node (lf 43985633099788) (lf 7969732104954111623176) (lf 43985633099788) (lf 43985633099788)) (node (lf 974931) (lf 7969876230037792391194) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 109963242962996) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 8043735284817523802176) (lf 16711622839) (lf 16711622839)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 7305703377987562766374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3162463) (lf 972888582535184458) (lf 1597587)) (node (lf 125906229436579) (lf 9150503880653881835548) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 1117021358502264918) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 7453178241490100633620) (lf 15772442787) (lf 15772442787))) (node (node (lf 6346382602072256233604) (lf 1026915282100977708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 819754093999734836) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 828739306377019400) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726093) (lf 909828289865531414) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 1053958868151468043) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8634031089679745056822) (lf 3959857203) (lf 3959857203)) (node (lf 1062962225558880396) (lf 765686709752250376) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1108019663920054450) (lf 7305703374689027883040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86322065875085) (lf 136351925076026) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 8633995070778330677320) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311307530437) (lf 828747003226963980) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 100064618266635) (lf 7453376426261984362564) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 7822230229749414133804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 1103464381204840456) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 7674593213570546450452) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187979) (lf 1053941275965161483) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 8486403092794760036404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311039013001) (lf 7674512142180183867400) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090855) (lf 7969903249436533407766) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136348821) (lf 1117018061242564708) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 8043681238323460374586) (lf 29140413874196) (lf 29140413874196)) (node (lf 13893198023) (lf 101164197330952) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 909815091967901728) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 128656551526476) (lf 6375596055) (lf 6375596055)) (node (lf 12953575611) (lf 8412697192288196706376) (lf 12953575611) (lf 12953575611)) (node (lf 48934106603593) (lf 7453232280287582666764) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 101166479032362) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 13422878792) (lf 936859779476357194) (lf 1368199)) (node (lf 12416491657) (lf 7527172396562072010796) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 1103490770423824406) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711999689) (lf 1071957876316946452) (lf 16711999689) (lf 16711999689))) (node (node (lf 1140957193) (lf 1035930175722176523) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 9150539922645040398388) (lf 11745452199) (lf 11745452199)) (node (lf 120410416439491) (lf 7453178234893030866952) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584202832) (lf 828753601236353050) (lf 7584202832) (lf 7584202832))) (node (node (lf 100066162565254) (lf 119857237147676) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091751) (lf 9150611983537613340730) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595533) (lf 909801897828368392) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162371) (lf 7305793448880598712356) (lf 3162371) (lf 3162371))) (node (node (lf 10805829789) (lf 136354072559706) (lf 10805829789) (lf 10805829789)) (node (lf 4362584096) (lf 8855392030659290234956) (lf 4362584096) (lf 4362584096)) (node (lf 120410684874907) (lf 7305766414088694906892) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260721) (lf 936849889374634032) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 104465953439806) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 6272568606372032331796) (lf 7181475939) (lf 7181475939))) (node (node (lf 42333143932933) (lf 1116978478823964700) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 1116987273641639980) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964805) (lf 134703462727750) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900334251) (lf 7674584207470803320854) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 7674638256168252833928) (lf 954875280248963148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 7527172402059630149686) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323595) (lf 7231871349203642138632) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 7969903251635556663322) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 125356405981236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 981890277923536960) (lf 16711688377) (lf 16711688377)) (node (lf 14295916739) (lf 666609716973174796) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3318163) (lf 114361558089808) (lf 872488965)) (node (lf 12148056197) (lf 8634058096983858167836) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 8855464095949909688410) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778798116) (lf 7453205263087864905748) (lf 6778798116) (lf 6778798116))) (node (node (lf 7527046286980775231620) (lf 1080958476085461003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299260428) (lf 8412553066105004310580) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027399367) (lf 7674476113383164837896) (lf 14027399367) (lf 14027399367)) (node (lf 16175177901) (lf 1071957876451164182) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 125353654517846) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1080963973643943990) (lf 12148170915) (lf 12148170915)) (node (lf 5436465223) (lf 7305703361494888349704) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 909828290536620064) (lf 2007221) (lf 2007221))) (node (node (lf 87971467575436) (lf 128655746220096) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 8043735289215570313288) (lf 102816283967642) (lf 102816283967642)) (node (lf 1098997070630109380) (lf 7453178237092054122508) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326231) (lf 7674755353052736733222) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 15503646887) (lf 9150395803058917769260) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 1103489669972656136) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 7305676346494193844244) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695889) (lf 1116991672963498036) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7822338320538517733428) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 6051252716781923729434) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087519248530) (lf 1117019159478976523) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973625493) (lf 8855337977568157040698) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 7453367386077380771848) (lf 1712209) (lf 1712209)) (node (lf 8121139288) (lf 828755800930730020) (lf 8121139288) (lf 8121139288))) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 9150566955237920948296) (lf 12953575583) (lf 12953575583)) (node (lf 1549287205854937160) (lf 7453250294686092181516) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 14228185172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515697) (lf 8412616112101741101100) (lf 1515697) (lf 1515697)) (node (lf 56630151012419) (lf 1103492970118201376) (lf 56630151012419) (lf 56630151012419)) (node (lf 2040037) (lf 7674728321559367811092) (lf 2040037) (lf 2040037))) (node (node (lf 2214731785) (lf 954868683179196480) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1080962874132316212) (lf 16040452263) (lf 16040452263)) (node (lf 8043708269824413548682) (lf 7231844327605877866504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194349) (lf 828755800259641370) (lf 16175194349) (lf 16175194349))) (node (node (lf 50031738724379) (lf 98967589650476) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 7527172407557188288576) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579145) (lf 8781587002582412951560) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260675) (lf 7453376408669798318116) (lf 3260675) (lf 3260675))) (node (node (lf 12953329821) (lf 136354743648356) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389089) (lf 9150566957436944203852) (lf 106115691389089) (lf 106115691389089)) (node (lf 120410617757850) (lf 7969876222341210996748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244351) (lf 7305766433879904206896) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 7969876242132420296752) (lf 286725)) (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 106115624206496) (lf 9150666036628746534988) (lf 106115624206496) (lf 106115624206496)) (node (lf 1576312102422429726) (lf 891789698342109196) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 900799099506311300) (lf 15301927012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438747504683) (lf 7822338316140471222316) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821732469624815622) (lf 1103492970789290026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2040009) (lf 7674755343157132083220) (lf 2040009) (lf 2040009))) (node (node (lf 5436219409) (lf 918844284206678088) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 9150566944242804670516) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 6125057697579801018376) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 7453277323980437848090) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590957989897410068490) (lf 116559775957036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 8486403099391829803072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16174948553) (lf 6051198665889813790732) (lf 16174948553) (lf 16174948553)) (node (lf 3211529) (lf 7969903257133114802212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3244369) (lf 107764488323140) (lf 1204359)) (node (lf 55528357404677) (lf 8486403079600620503068) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161633475) (lf 9150666041026793046100) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 7674521155976508391444) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017453136398098442) (lf 900814492534374444) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633859947400709554314) (lf 8855464070661142249516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 5534653800828964536328) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690250) (lf 7453250300183650320406) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1812127763) (lf 1053954472319729740) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8486403093894271664182) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323589) (lf 8781397851398063046664) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 7453223284083444187168) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 12214517814) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293674) (lf 9150639008433912496192) (lf 34088820293674) (lf 34088820293674)) (node (lf 1744981) (lf 7305586270103599759372) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7305793463174249873470) (lf 2483134469)) (node (lf 125906229436549) (lf 9150611967044938924060) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342723) (lf 9150621013826612281444) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369543845) (lf 7453223277486374420500) (lf 15369543845) (lf 15369543845))) (node (node (lf 253963) (lf 900818886352863243) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 8486367063997741006900) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013061) (lf 5903624711100845686792) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 7969876227838769135638) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 136347495612427) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 9150639002936354357302) (lf 12550824099) (lf 12550824099)) (node (lf 7449731147) (lf 8781442887394336833544) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7453340377673756033056) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 119860189937736) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 9150539933640156676168) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232775720983) (lf 7305631306099873546252) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 7305703380186586021930) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 11543863340) (lf 972885277960503364) (lf 1105927)) (node (lf 12416589991) (lf 8412535047308448284716) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 1103463281961631756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 7453277320681902964756) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 981884783653765174) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 9150503893848021368884) (lf 4228243495) (lf 4228243495)) (node (lf 99740291233317385855918090) (lf 7305586267904576503816) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943823) (lf 7305631313796454940698) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256632915856606773254) (lf 1117024658043895920) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296204436) (lf 1026922976333447226) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 62127843385361) (lf 7453376393276635529224) (lf 62127843385361) (lf 62127843385361)) (node (lf 1999084) (lf 7453277329477995986980) (lf 1999084) (lf 1999084))) (node (node (lf 35736342749213) (lf 14630469718) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 8634112164368642523208) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 882806691430170636) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 7674755355251759988778) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 891809489551409200) (lf 286731)) (node (lf 12013838499) (lf 8633850931400998748188) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1080980466318360660) (lf 5033730115) (lf 5033730115)) (node (lf 1769680) (lf 8781559983183671934988) (lf 1769680) (lf 1769680))) (node (node (lf 352267) (lf 15704342539) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8486457131592242069548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927851487757353094) (lf 134703731900490) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 60480320979018) (lf 7305604289999667413014) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14026940557) (lf 1035937874518523976) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 8634112153373526245428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388872717) (lf 7231862342004387381256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 7453340374375221149722) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407060603027) (lf 128654404042796) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 7822338327135587500096) (lf 12416639157) (lf 12416639157)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 828755801064947750) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3227993) (lf 108863999950918) (lf 1335435)) (node (lf 11611185315) (lf 8412634117704157593628) (lf 11611185315) (lf 11611185315)) (node (lf 42336097181763) (lf 1053967664244621398) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007363) (lf 828747003763834900) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 954857684640038923) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 9150666019036560490540) (lf 26941055131685) (lf 26941055131685)) (node (lf 396360752573235268) (lf 6124949611188743929864) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 1071985919098699946) (lf 855785094336987158) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 8412634131997808754742) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062963875027697860) (lf 7305676339897124077576) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859795) (lf 7305676353091263610912) (lf 1859795) (lf 1859795))) (node (node (lf 17594132365324) (lf 12482953274) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 8043699260418551283784) (lf 105015911276715) (lf 105015911276715)) (node (lf 48384216547348) (lf 6125012663782550487052) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293461) (lf 7453367402570055188518) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7969885257028256448574) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 9150638988642703196188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 9150666050922397696102) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 828753600833699860) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 98961818288139) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 7822320306140008218676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119310502109321) (lf 7231790284410349322248) (lf 119310502109321) (lf 119310502109321)) (node (lf 110620845065368920025317422) (lf 7969885235038023893014) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 1035953265466703883) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 7527172404258653405242) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448523) (lf 909828288926007304) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 7453376406470775062560) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112411) (lf 131954818023496) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405495) (lf 1053952271081717832) (lf 106115691405495) (lf 106115691405495)) (node (lf 65427317907479) (lf 7453223273088327909388) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244321) (lf 891813892698193962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 12214951990) (lf 936857580453101638) (lf 581639)) (node (lf 12416589989) (lf 9150422824656682041388) (lf 12416589989) (lf 12416589989)) (node (lf 43435608825923) (lf 1103490770289606676) (lf 43435608825923) (lf 43435608825923)) (node (lf 16175128805) (lf 909828289731313684) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695919) (lf 900822189384204346) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8486457135990288580660) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221763) (lf 675614717204676616) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855513644349823500462) (lf 7305649328194964455450) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 819742003734659206) (lf 112160655638556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65424633159703) (lf 9150566947541339553850) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396716465226540187664) (lf 8781541966586139164680) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2015422) (lf 936849888569327652) (lf 2015422) (lf 2015422))) (node (node (lf 1297071879269629968) (lf 16107044950) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1581121) (lf 9150666034429723279432) (lf 1581121) (lf 1581121)) (node (lf 50033349713947) (lf 972878683977744396) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 882806693846089776) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 891817192172601406) (lf 548899)) (node (lf 15235080355) (lf 8633886960198017777692) (lf 15235080355) (lf 15235080355)) (node (lf 3615931174303144902723) (lf 8486529211176512684116) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 14497218720) (lf 5903633724897170210836) (lf 14497218720) (lf 14497218720))) (node (node (lf 1400971) (lf 16644137080) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 981879282807259180) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035941177349128326) (lf 134703328510020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245347) (lf 7453205264187376533526) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879587985) (lf 1117002667811340360) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 7379562420672666271798) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336164282380) (lf 6272640657369000624136) (lf 42336164282380) (lf 42336164282380)) (node (lf 974899) (lf 7453376403172240179226) (lf 974899) (lf 974899))) (node (node (lf 6862900449933387776138) (lf 112162266251316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 8412670166292385923136) (lf 12953526453) (lf 12953526453)) (node (lf 5839151171) (lf 7453151215494289850380) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 7453277330577507614758) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3211615) (lf 111063023206474) (lf 1597603)) (node (lf 12148121765) (lf 9150539909450900865052) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 1117024657037197398) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 6272613642368306118676) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7526974222789667537028) (lf 1026915279751708683) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299309604) (lf 8486322028001467220020) (lf 26391299309604) (lf 26391299309604)) (node (lf 13490512069) (lf 7231754255613330292744) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 936849887629803542) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 1080980466318344199) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 1062963875027648652) (lf 8781415865796572561416) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2040053) (lf 7453277327278972731424) (lf 2040053) (lf 2040053))) (node (node (lf 88521223348365) (lf 109964048269376) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454634) (lf 8855355999663247949896) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311307530389) (lf 7010456379322219577356) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 109960223064075) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 12282290339) (lf 8043591158634331406380) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853765) (lf 1103473177297993736) (lf 117111478853765) (lf 117111478853765)) (node (lf 531485236082262086) (lf 6494019607249497178132) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1187975) (lf 1053941278180196404) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8633977045384704884788) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 7969660047360073564168) (lf 14027399305) (lf 14027399305)) (node (lf 16175194347) (lf 909809594409762838) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136283269) (lf 1053968763756265483) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 8412616119798322495546) (lf 3557064724) (lf 3557064724)) (node (lf 16040714443) (lf 1071957875511640072) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 131955086458956) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 8486484168583169130568) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426882133) (lf 6494019602851450667020) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 1071957877793341482) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 13422911560) (lf 972891875030270032) (lf 1630343)) (node (lf 1515685) (lf 7822320301741961707564) (lf 1515685) (lf 1515685)) (node (lf 56630151028807) (lf 1103500666028621846) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040039) (lf 7305766418486741418004) (lf 2040039) (lf 2040039))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 981883680853770292) (lf 12819226795) (lf 12819226795)) (node (lf 129206509461699) (lf 6125039683181291503624) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584202800) (lf 7305658335394219212826) (lf 7584202800) (lf 7584202800))) (node (node (lf 819742003734659206) (lf 125354795368476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 9150620990736868098106) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448521) (lf 8781559980984648679432) (lf 14027448521) (lf 14027448521)) (node (lf 3187075) (lf 7453367401470543560740) (lf 3187075) (lf 3187075))) (node (node (lf 12953329823) (lf 126459138850916) (lf 12953329823) (lf 12953329823)) (node (lf 35738289045536) (lf 9150539935839179931724) (lf 35738289045536) (lf 35738289045536)) (node (lf 14698561738) (lf 7453340366678639755276) (lf 14698561738) (lf 14698561738)) (node (lf 3309873) (lf 972878686393663536) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 891820490707484740) (lf 1204357)) (node (lf 1351717) (lf 8633895967397272535068) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 8634112170965712289876) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 6493929535256949604372) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 810742499986800684) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 8634058105779951190060) (lf 102816082649251) (lf 102816082649251)) (node (lf 40136939708425) (lf 1103496271471706186) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900137643) (lf 828753600967917590) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1204243) (lf 1026932874287022156) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 7822320307239519846454) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 7305658325498614562824) (lf 114912724082829) (lf 114912724082829)) (node (lf 64877763379250) (lf 909811793433018394) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1286173) (lf 128654940913716) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 1116998268757917760) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14295916691) (lf 8781316788803793485836) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1071971072872398928) (lf 1409359877)) (node (lf 15369412773) (lf 9150566931048665137180) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 9150612001129799385178) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531914428452) (lf 6125057704176870785044) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 139275) (lf 1116987274648551468) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 8633913994989921583156) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 7969624018563054534664) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676941) (lf 7453340372176197894166) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 126450683002891) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8634058111277509328950) (lf 12148170899) (lf 12148170899)) (node (lf 6376005711) (lf 7453277314084833198088) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 936849888300892192) (lf 2023543) (lf 2023543))) (node (node (lf 86321998758028) (lf 136352327729216) (lf 86321998758028) (lf 86321998758028)) (node (lf 855786745484361882) (lf 8412670170690432434248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1098997070630109332) (lf 693631314737446924) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162395) (lf 7969903258232626429990) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 136348502523915) (lf 7674755369545411149892) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 7379517379178834346028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 1103490769484300296) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 7453250299084138692628) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 918833285802065972) (lf 7449485359) (lf 7449485359)) (node (lf 58829979623499) (lf 6124994647185017716744) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 6272613645666841002010) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087049461892) (lf 1117019160754192486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319140) (lf 9150485882748046737466) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 44535523156041) (lf 7674728314962298044424) (lf 44535523156041) (lf 44535523156041)) (node (lf 991320) (lf 7305676355290286866468) (lf 991320) (lf 991320))) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 8486529204579442917448) (lf 105015911309487) (lf 105015911309487)) (node (lf 12691900403601495457864) (lf 7674611223571009454092) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260711) (lf 7969876238833885413418) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 14228217940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 8486403088396713525292) (lf 1450121) (lf 1450121)) (node (lf 56630687883331) (lf 134702523777060) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876169) (lf 882786897133862932) (lf 1876169) (lf 1876169))) (node (node (lf 3288473609) (lf 105562176667712) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1116991671688151092) (lf 16040583343) (lf 16040583343)) (node (lf 8634004080183119200394) (lf 7305631303900850290696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192107217) (lf 7010528444612839030810) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 32437673615379) (lf 100067101294636) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642742935) (lf 7822320312737077985344) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912724066449) (lf 972852292611670024) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293443) (lf 7674737337554715590692) (lf 3293443) (lf 3293443))) (node (node (lf 12953329809) (lf 136354877866086) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 8486529206778466173004) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410617757850) (lf 882782499087351820) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277119) (lf 7453340386469849055280) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p37436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466e8cd87c4a43b023403682e706da3aac6748ea71b5203fc1d18209007a0a4c3f4884d0f1201ea90dc1190b19200641e8800a4330b9c03681cf2386486487d51a7a34e1f8290cc7dd109a1ff290bcf9f242b0db475a521383a64422410c803104115f62be852ea423213c3df520f811603e415a8047014148360908166a41700d4234520983b603c2903c03708d1444e8898292a12b015c84a520580da09428c6c60701a6463441d514180e24502901c1070a7e034a3d1c7a301a546d603691b4a403046c2a880f0a3ff164438f5151a2a202928fec27d080947ee1f881e8a3f3043c0e051f7901a1e123c1c06901221e0c8e951f5a22e203a8f9c19f040147c6283858ca397104c8e5512da25a034a8f7c2e121f547b608d91ea9037214440d51eb812e0bb40784501813214028f1c06901a61e74427878500fe001c87e4327864e03c2897c0d3225e05a2408c0d30f3a1e84427884d0f0a20448f184828a0b026428251e9895215a28f3c08323cb45c40f751df839e02348ef51e3801201fa8f0c36d2211477e093836d22d9477614980130305476e3a5871ea3a3474428251d9807a02928ebd16f0fd1474e29d80690826474a8eac06923a7128c24251d1805603c2881d10301a51e9e3d380d2a39f034c3ce884f0f0a01fa8e6c06902d1472e34684e8a39345bc41351c78f3a034a2e5c5cb0e3d43f687e8250a36f46dc0695193a3261f828e2c4190b76118a8ddc0692375470e1d183c6a38345bc3f9448f8832123a8dfc0fd237b01a404151bb808201ea8dcc0fd05b6442289dc06922414426034913b107a1f841278013000e442289dc0690f1a1eec89d512da25a094a8dbc7a30fff211c3ff511181a644440f751b5824e073404783a306da060c8d9d19d236344c43e151af907a1fb28d5c1cf011a46aa8d6c84d101145ee096917a902f200c40b51ab878e060c8d4c801234f20f43e35151a2a2034a8d2c79f01a544561d180d3222a060a84ec0d30ade42743ce51a3a2e207a28d0c06901ea028403e919fa2de1e528cec12702cd0a36047828ca337211c3f551999056200c3cd5197814246563f69193907a1e628c8c093021a0b1c8af47818f0220aa8c7c9e1028625e28c6c8470f45462e25e858ca31344c43f451878f4a034a861c33506a51f963f290c30619461619a83aca2b708248ad90fa84c309841c2518383fa101a893c10b224d460619a83a8a2ff154c078517d821244a2879c0d901be43ca8bdc07303c60ddc0b7517987fa04441005177866a0d42889c0d322261f9a8bac84f0fc945ce42687dca2e31f3c8b7c84d0f11458e0369162a2db01ac069912f02d945ae20d8536a2d309dc16751678fce44dc187516580a642fa8b1c03f00f51e4e4288792a1f343e418751618f3a1f9406981810525457e02d80b4a2bb023c03682092286456e14791598fb6455e42887e6a25b44b43ee515583fa10228a9c06d228545463ce884f0f21453e07c82b5061d44a6049805101691e0e40b878181a61e0c3d347778fb21f843bb87810f0a2054894514d8f42034a894d12900fd452e4268810a293078c8a3c07306ee05d28a2c7d922870824128514189ae021a89fc4130b9a122a89ec0f1005a05c289dc07b000a059a89cc0a1061a1e4c89bc8510fe144d604c91338a9e03c2895d12b01a544c642687b6a25f1edc896c84d0f4144ae3d190bb02cd1fde3c087f6a25300242425127812606dc87947b3909e1eca892c06b221d448e035804101fa448603d90f781a643dc3c2511f908e1f1288ec4b308c9441688287d8a23707340b35119909e1f6288bc8510f812036427880ca22b1f04889c8510f3d440e88187a4a22343dc3e5419b812a066a887c0d30f3a1ddc886c7cb03d5442e096816e8f731ee442387dea213059c03d91078f66441642787848f5721443d55103849e44063c087e0a1ff187434750fd8fc2034c3c087a4833b02540ce50fb8412093a0cec135033943e606987ef21ef213c3ce50f584e61022879c059016943c604a819ca1df1d043ad42178e7611442de4215842a085c39a50ed86521022875c7410eb1439e39e90e6a1d30c041f950e786720d82872c737073a1d8a871c74d0ed943861dc83bb068e0a9a196c32d063603c286fc6fd0ecd437601980350c6d436e05581fb0379436610d82f9054d435e17b82a4a1ab0bd415350d38d7e116429750d18baa433e2c885aca19b007c01a8462a19737f415a9006a1930ee41de8097041a0bdc153509988424262863c0990aaa108428250c58e7a0e5c1af50c3909e1fba860c077091d42fe0388111010d42f640990bb908e1ee285cc4910cb7196c3318734a16f0cec1af50b581c603a401c50b3841e084439a50b180ee155424750af86ba0562553c6bb0d862a9a856c0710232135404350ab822242a60ed8200a14f04cc2d250a58a7615b2851c11100e2133c0434835909e20d2850c7370e9a1d8a84fc569101a42764278822a1371d343a88688a13302642aa84fca127026420d9092a12f154403b84b30832124284ac071022a132c04350938a36153c27e50918aa212fc247508f8e4a1d9a846c2130549422e39290898d861d9a843c4df0be542162bb858901e1420e09e81988ebb1d143ae50818b3a167c01c507f860e1bea83ec33707860e9a83dc21305ea097a83cc307056d) (ReplayFast.packedGroup 6 0x477610482dd23ba37ac79e80f90562068c8fd521f823e04b458d9213a426068c0d08d96a42737240d28e3ca3bb08248ee82b1055e09d46e751dd85ba023c1d182930fce21443f887e9109a1f548cb8dc901f247ec0d291dd00a638f28fdc08f07460a4c3f6883d0f322c6c00280a0a32f0b748cb51dd833e37240d28e3d025a05641a6835d1e4e011c1145129a2520a0478651298412023c16e81cf07460a4c3f388510f9a44a41408f3d233b040c8fd51298212067c89482ad050246728d4cf3d034239ba8cec7e710a21fc416e8f3d232f040c1f8830ca2c30a3c3f387ed10a220f43f88799061a02841f791f2a26f0ac41578dce968301cc0ed81749637023c0e783a31682060a217c2dd1f223be40e783a3085e3cb41f8810307460b7458d8f9e8f83023c3e887cd108e21443f587c123b92c6e04782751eb6081c15787e50525202689b87e6885f023c03981db02de00cc016801f023e04dc0968e53085e375407c82b1008a06943e2d197052110be0398111010e32142178b1b225110be24c8111011e32140cf81830f861f14426884710121fac1498291002e001c10382ad1eb602e413a850706c2092431c845308823eba041c083085e1f828adc2af04ea3dca8accf7304ea40623f0c281203110be2178f071f2e3f24755808d039e0e8c173820906da48b414947a59ec209d47e847a181f201b40388205056a011c12787e10fb220f442787a50efe1e643dd87ef01a60064052816d061e102c23d85611fc242447f3442f84a210bc24bc2811fa110be16e842f1d220db4104808f00da43ec3ee884d0fd20a3c157848f9de209d4786442f8412023c16e83a305261fa442687dd00da0b7487d8281242d0f260e7806d06da4672128c2811f3d020e21783c91f563ffc7878fd91ab23afc80c87a1039a03fc104808d05b601b41288e79092e094473c8059039a03fc104808d05b601b40cf81b71e8e45148dd807b0106123c7b980430932043c055904920a2128c82584190c8e11928a2c1cd01fe42be3c4884d0f9e07aa247c0ff091e0a3c3dbd0af0fcd123e07f807b0086412404982ad0172141c29490510f3a414a128c12701fe082404682db00da00fc8b18785109e1dd43ec91610032094429c840b08fa412c03b848e8f43073407f8209011a0b6c03687b71e8e45640cf81a11cf2125e24b915d051e19343f487e7109a21443c4879f0fe201ec04180d3061e010c23b91a8892f03fc10482db00da024c15682af1ee6016c05a80bd01ae0374087835d20a2456c42687a101a614f482591b3091f01b424784970f0a19344279144a36700dc01a824921a60582247c07b0106010c24c848f2091456e03687890fba020c12884990946193424a904a8f3b480c29f879d109e1f2c41181ef060e15b28acc127039a02340c287c1215f21443e681ea8f6f049c0e680ff0412023416d806d22b24574147864d0fd21f9c3f6884d10a220f43c487b70f3e1f1c8b191bb00f6020c0b480d3030a39e47b9803b093211d429c819f215e412c01380350921456608580ff011a024c15682af224e3dcc73c805b22c602d43c2819f109e1efc0c24ed7811a45621e4c42f1dae3e5c7c88d211df23a8c16e808f0746073c0938601242e456c0c3818323663cb41f892130fce21443fd83c8a427023c16e8293040e46de13b8f5aa367067c04782dd0216487c8afc08f01260a4c1488207055a457c7ad515b81fe01a41d1808f05ba1f0c3e2884d108e1e243f58293000e01ea7e0c06900f5180609381cf01fe01a41d1808f05ba456c0c38fc10c0205b43dd880190020f32300c601236e0f328adc06923653b5e03682e722b60db47488eab19d23a9c04681cf0746082414987e90fce213442887890fba1e7c3fd82510c9a484c76b521d87e20f22909c0ff01a6480c2a48ed307923b2c84b83f11d863a5c021807f0956183476a515b85ce456c67a8f071d22470e07f9212a2b70b9c036808d2442073c1738fc91d4e470c6984b1ba11202da217c42f1636456c90e8f971f22348477c8ea31baa0b7404783a3039e049c1588291243f1fa43f3884d10a21edc3cf8fc101fe01a416e80d30c0205a290ec36d243a3a428adc42f22b610bc04681cf243e3e5c7c88dd505ba0e8c1588291245b1f9c42887fb0799487e0e7808d00da0b9c90f8d3f1f923aac6f283a30412049c07a803d05261fa43f3884d10a21dec3ee879f00320954069922b881611f4326853924534024913c077092d487e173806d011a487c910c3a304120a4c3f4884d0fba43ea90fcea71a62073c17391c381fe44223fed1310ff910be7d58fff1e1e3f646ac8ebf1bee01b416d808d041203fc0e68127007a0ac4147915d0fd21f9c3f6864d109a214441e877b0f121e7c3f88799003201fc069830f014a10bc23791a98ac64124825909720a12c6e9108b1b22b73be47838dbd1e0601b4173808b0562456a58dd221011a073c90f81cf011a0b9c58d8fc91d560e8c104812722b3061c5a0d19b05252c6e17381cf16360fbc8ac80ff22122d028acc1cf011a34c467483a32386049c8d4818696830b9c036808d1d4e36a41d190fb056245641484b1b8bf62cfc58d922316820c1c53292258d6e0b42911c6d70ee148869108ef906da3a42910c08d039e487490fcf971f223a8c6ea82dd0746049c15881870522)) (q (ReplayFast.packedGroup 6 0xb6c03683690f8e356478780ff21621f6c880917322ae1e3414782ad224e39e4091803f0ef201f43f0914d03a2414a3f0c499081614e423790c120951f1e1b4810b0412023c16d806d21621f6c8b9915705260a3c1d182ad055e33d477880ff00b602e43e3914d03ae3c7a3e3cc7b246a3c6c29f8f1e8c03048c58d43c7852201fc1b483c7092f3ffc7838fc905c60e8c104848f85260e263f49173049d0e0e1c1872d07110f1e24b829105b601fc1b4820921621f6c8ab8293051e0abc3f083a3091d0a4603f83691df23eac7c88f9707460b8c0e783c71baa0ac49168290878f3be47d581cf1f220b8c1d18f9700fe0da404982511a4203fc3008ea300e61f1c79683f1078e45e43fd8e5322ae016409682930522080c0098207055a00e48d58f5b033e457c05e810f22ba0d747cf47c79df2180475181db039e0e8c40087c7036e394a3e3cef90746073c3008ea303b61f1c400c10b05c608048af83ef0fd61ffc1e347c79df2048c0e782e30746067c0c188010f8d1e76083879ca2f3071491c512583a244928b1c06923cd1e7e16c879ea2bb008c8d95139811644e28a8c08b22a143f603690fca25b01b489650b980ee42e23c1c5430f051dde0378776a247071c8914b1b85c62c6a8adc10123d1450e29f856ea27f02448e5511b85ce477a87dc545227d436604591a0a1af071c906485180ee4802427c1c7239921360e391b8909714f48ea484981164762423c2e122b90206034808080fb01a403e4183811a060a127c06d049d029604580a48153022c054428f811e0a3a0c2c08d0309061e0468186890f01bc243448580de1212050c08b0141139604884e4890701bc241448b80de122a244c06f09110956036825484a701b4129416d80d605b20b4c06b02d105ae035816a82cf01ac0b344e38122138a273c09109cd028e04580a2814f022c0534293811e0a4a274c09109d10a4604782908ef721343bd482f909a20ba3eac84d0fa91eb642687ac9083213c8e34775909e1dd241fc84f1081206642788189007200c425483d900620fa419c803106520ae401882a9017200c405483b907a21223ebc83d0fad20c6423883a900f211c41847d1908e1f423bcc8510ef11f4e42888068eff21443e940198efe00623bec77d00311dee3bd80188ef31de400c47758eea006203dc0fd00d201ea86ac3a3039e0b8c1e350b780d2071407f803f034201ea858c06d23dd428e093806b223542461ae805f02b10efe0e283bea11b07748bc5083812e436283dc09721a92d0604b90d6954f1afc55347ed80ee424227ec09909f902f604980bc8173024c05c43638e7a0d8a1b2c73d06c913fe04c84fe8a070264281425f80ea097a155c09705550a9604b82a4854f025c15347e7812e4232154c097055116fe39d85be892301dc248417780e605da043c071010d02de04980b6816b024c05a40bb812602ea0b8c07302e1192e39c864a8b871cec2e145bd8e7616f22e0c73b0b810d8639e836086cf1cf41b3435f8e7a0d7a3b1c7370ec51f9604a9082833302540cc4197812a065a249c0770925125603b84948fb31cf485b47c5884242c23dfc0572145034e03a907a81070bfc8bf407f810601fc7d58fff1e1e3f6416d808d04122d047a3810301a637dc15881a3051e1fb441e8799014200f402391591ab1034e7ff8b411e8e3c3c7ec80d31ab21e248f28e788f3f1f94147478982060714104808d05b601b409181a1007e458c3c2884f0eea1efc3ec80190f120efa069c05102123ffc5a08f4702063c3c0e28fd90412023416d806d00e6021c82980d30f3e21443f3828f22b64062069c0d32406152482884bf20951e260c2914321f618842cc83a5085f1d2438f41738d7e1d9a03fc083085e01fc0b98f071f2e3f246f2808d039e0b9c1d1820905261fb441e87c7244248bc8c7417385ba2d040b98ef91b7a3c0c774808b056208248cb4173839e1f140b987891a6101ee8d1807a82e70b740398209243e05ca3e2c08d05ba3e446908f2d1baa0e8c07f81a3007a0ac43e2510b99a6069465d416f83b601cc885407f810601fc7838f971f9202340e783a305ce082414987ed107a1f1c0b7918f9e6e0efc8f28e66877f023409181a1030505be03981db02de007c08f8137025a0efc8c7407f885e020c03f8f031f2234c40e78b410f133cc41f8878923ca397a8f3c4ad23cd48763198038a3cb04b43eec07302e51e2607f81a12346458a03fc42f010648c4039923d00fe33d47748789247638d23c4c3f1039203fc8f2916280ff01cc03f923b243901fe16e808f04120e8c14987e710a21e7c3f4884d0fba1e243bd81cf00da048c58d81a11a0203fc01f80d32286006403f85390c9a102c239849909223d3a90ec2dd011e08241d182930fce21443fd81cf243a38f291ec2dd00e6348477c8f2d01fe073c1d183f12472394c91dc12d02e548e60d087c103d148de07f9162a46b14ac3b352338ece1afc1cb8248a31f042c04983a31636067c05b80b50d861d9c39e873b0e4631c4356918f157d48c65a0808282eb01cc0ba51298216024c05b9089016910be2179128a45f01cc0ed816ea443023408f812d03060694733512985023fca217c083085e44a424b51fb84ea3d828eec6c3059d44a616e808f04122d0489491dd1b7a3ba41589197851e1f9c42887f1232d) (q (ReplayFast.packedGroup 6 0x78c0ba5129a25200648f38f3ca3d3193491351e7879609dc793519b8306466c14951df8742060a8ecc35d23420b2e1658766a2530064128912900fd471e8b7807ca35710642485129a38e476402d83cb04120b6464787e1225239bc0cf91aaa3b3471c1e58f6ca38f042c0ee820905b20ff4100819f036e28044c791c70f0a4464127836923971d9c39e8737073d471e085898f040206dc91b8c710ecd280610482d914020abc72391ab824648dc01f91378f0a1e1c8ba87ab0f4a0a4a500c0ff04120b648c7828f1c8e1fa48b7923686170bfc3b5401980fe006407c8a011b9232ec18582751bd526062068484861703e40838e09059a44dc6f583fd211a26040df830b22ca161c4c84a01803246ac03f82511402471c07991cb1a9d47563688d76a39b48d405b51cb98c20ff47de51c798c2082416c8d13055e0a3c3f49173049e0da48e387e119a5471e16c8d13055e0a3c3f5911f0fd21f540838d7118c2048c0258d4f04520d341fe81dd018203cc100839f033e1a0c3438183246a1634796c3a101de0fb2642c52b01712806028810701e6021c14084d7206500661288209011e01fc1e08f2d00321e7e6e482b114010066104806d05b2023c3cf8cbb0562211c147864d0fd246bc89891730f32093c1b48c8502de33a40e6812702d2461c24085391ace489c2058419003201246ae4c859976442c8e38cd28f3f0f043cf82751bd60ac4104808f14011e7e1e0820907ea023c642879f0562373a8e3c04501413cb6128807f1e5a46ac104808f03ba042c89381b7055a1e7c1f782009e5b3cb48d5d1ab1a01459e16c9167051d10d610482d9055e211c21a828ea3570a0479e4f2d84a201fc79691ab1a9d46e620c84b708cd46ae66991ab055e46de13b8d12a3671ad43b351ab87fa048c10482d9051e211c630810b03ba08040cf84351a263ef64c78766886b08243f487d50f5a46bc036808f08693cb679682af05023ef28cbc033026e0d841244fbf80a2021c7df84d909a2135c7c385c30a5e16ac35a89e0a2f342c43dc90a29e5b01fc79682509f7f0144043827909a23dda7dec2791ed910d602580190456051c31084350c753cb6104808f0f3e394e1e083f49bab191c233449787420fbc1f64251892e3cb4081807f04a234847298dd50562068c01e8faf81423d6e3fd87949ca7394c7cf4ea3a2de46f2729d1791ca645ec75180590206465c15682af1eb60d748d0819f228a3f048de80431f5e3efc7de810f0a5202e27dfc499095a128c7df8fb50b76191c8d1c41908cd468602c816302b202d405e8033021e434c124519785b2040c8db918f840e01041c45179820607148afc1a1227300fc85bd0af1f813ffe02382071fb302848ca828e990b023c15782070f3d125e03f84971f3e0f046ea91b701f20ac40f2808f040e28061fa879e892f125c03f8c851f3d107620f841d0e69263e02d82cb140202e435a898f060e26f27b0c1d11081280602d82cb01721aec35a8a00990b0da464283770fc23a8c72982811a4203fc01f8fc1220e428a24bcf9f04a2348407f807f190a0f2c24b87e11ca5125e1fe810b03ba08040cf849702ea3a8a24bc03f024607347e087850f0e1ecc3d58167028a123e1998350879703fc16c8041055e081c1c4c28f0ff61fa2148c2290faa1fa203fc07f05220e247838fc91ffe082417183a306d2123a1e3c1a50c010e261e3829100fe0f2c1c48fd91fa2377479883f11e06068c24b8f6106d244e4698884d216e3a9c72f812d00be0d740de8158a273377479883f11e06068c8fd849785b611be07c8047056a44e21e5c07f05220e2478183c71bba11bc7ec8369092e34c41e58fd08f4343dc91b43cb807a03e40e7808d05b601b43d087db22021e4c3c6918700fa14e424c915f1ec20f2c05185070abe3f9c08c858d1fd615343818feca2bf00f407c91010f1a01f488c87ef0fb61dfc3c982db040a0ad41158849061e424621c85118aca14423d0c1db039e0b6c1b4824f04a6004c1028f6107961e8472f8fab825a05c23d0c03d01f2023416d806d0f4244823fdd16f1f811f1e21b85ac8f4300f407c87a10f0a1e1c90887ab03061e968bb81448f433eac03e43cb833e06941e58e5e892f1e9407c82db008e081415a824f0fb644643c987ef01420c340cf83ef215511be7ec83831d4e0da407c82db039e0234093846f1a6200f48af806d049e1f7c88090bb0f1a461c0b6853900fa006424c847508161fea237c2db04ea1e847b043cb825a42421c4c29104120b6c1e3807f06d20e246de82b1051e1fa48b990b08713082416d838905260a3c1d182b11bed0f1e148807f06d2125c1e3829100fe1f1c7818fd91a62073c2378f3106d23f6416d8fd10796093c8afc20522bb09dc7b043cb87e21f7c3ff83ca88df3f640e7808d190e0da43f08e5f024611bc1028f6104ee3f42829c60d1fd614fc7f34fab8a72193424c8477092a3f82400d2350b1911be64387e11cbe00fc07f82db00da093c3ed91010f1a461c29c807d0ef21264205846f0ff743047f047e180b206dc89447c785220b6c1e3807f06d208243e387fb1ab23c3c7a3884d038a1e248588ebf1cf21f6c3ef91570fa20a3c15687e1033e03fc0f547fb84120b6c1b490b10fb61f7c8ab87ff05260e8c77483f103920f2a3f0c12d21e605c23e3c209011e) (ReplayFast.packedGroup 6 0x82415880f903ba0a3c3f491af22de1e646458cf5007a01f442491670aca458408c8f1a991709d48468ef1033e3ffa23fc251086a01fc00c8ddd08fe3cc23d0c4670d7e14ca23fc2811a62077407c82db08fe451c753447f807a3f043c287b3011a01b40e6812702d221048298fe90b8e3faa128cef904a23e4221ac07f050210d47cb8f071f9234fc23f8f370f42322c8084f2d8aa24302645c0fd038a023417082090782322c7e08785223245d4858915305260cdc3a48371190f02340938c869917043c170820900da00ec02190030a5202e4156828f108e1fa48ab864d22de469484b91bd08ee4022643c2e1041201b47e08785223221043ba922b22a51e8607e81c5190e3aac8bd8e67007e071404687a0990f049c0468c87008209dc7b34c8785c208240368fc10f0a4464420877522a614e429e840b202511fe7838fc9191619243f08eab1cce00fc23f477d82d242ec3be447f811a0734643812707fa0774170820900da45e41b48f2d01021e143d99119245a1dd40b4915301de102c23f90138c9a48a2796c3fd03ba322c24c9013033e466c7968feca027042c1004fed9fce042c4004fe78e121d9a643d0110f430404170806d1f821e148098840886b0a0403f84351f22321c7818d3105b6023407f87a11cbe45ec75381cd024e1f84798915d00da08148dd804122461e143c387790a721ecc88c840b02d2481423f864d244e3f823d0cf030782048c01f87a11e62068491b87850f0e48443d58fbd877e0514789c335074d1e863d08fe7021e3c0c07f808d05b601b404981dd0c923a9c0e692370f0a21047898fed0a9a3faa789c53905fe03c403b8fe10a923faa3d0c0ff1e06023416d806d0f423cc40e292370f0a3ef442047a181fe3c0c04682db00da3ef43248ea7039a1e82324c1dd228d10d6324810f23b2082416c828100fe0f0489b8103086a33d491e8e3500b245ec748884d038e0dac8b182ad017214a478980431f821e148ba83a9052510d6324810f226e476403f843523de45ec02c81c5021e0f2c8b182ad016a02e40cf852924760f2c08191a1008645147e051a184ee3dda8b1c103021e082403682d9011e0a3c42391670fd2455c32686f122de46947e091bd0a72010c24c84770b1a14a424a90549403010c7e04649850248fc500810b2486476403f86490869417e3c2878b245a1f441f781ee9f0f458c25683ef237a3e169168784993f10648604649a3de45ec02c80f30796158c3248c9f033e02ac13b83cb1d363e1c8a28fc1237a010c24c84a31eee47147be4c9f855a01640e2806d05b2023c05e85070f3a3e241ae91a08c9345ec2b182ad079601640798c9f1f0a3b4c1ae91a1033e02ac8a28fc1237a010c24c876720be19241249245806e1192921c0191dd13e1e1e581031d363e147c39145248312b48de4563838a040c104806d05b2023c14788470ac61fa48ab864d22de46948de853908ee126424a906894030a04500923f99ea0f2c13b8ef0a47b082416c92370f0a44648ba824f052648e619b83a8940344dc8ec807f086a48e402c805b140148e68f7917b247148ee13b8e9aa47308240368277079607140818f851d36158c15680b5033e45147e091bd008612642568f771f0e48d62dd92318ec217a22b1c2d9011e0a3c8b387e922ae45bc8d28563237947be13b8a01879628040d08e46a26f476410482d9050201fc00c8c7b19ea3ba40ee83fd04021f840cf8e35228e00fc7488121079644dc91b51d984a23be2809c53f20253efe2e6816c9f7b14fc7f5498f80a2021c0e2820900da135c0288087093201c40f28fbd055a0abc05a819f131e3efc8f7498f816a02e404991d90a5e10244c751d9888e114422991d902be00cc12451d9829a08c401c4fbf9f0a14f42628f7c9f7b040c16c808f051e455c8d290330a7a13148144e898b56051a3dbc051010e135c0288019020607140f28251041201b416c808f0f6e461c8d7828f055a06ec05a47b780323a240d0805104a208240e287b7055a0abc05c82791f7d1ede08182d90f6e0a3a21ac01904a201fc21a8fbd01b60364084810f1ae2040c0e2820900da0b640479201230e210488091af0f96093c147829306d20ab415783a11a260fb41ae83ef2342067c0f64fbd84a2006421a828118c2016408181c5041201b416c8fbd240235c48ec819f236e0a3c1569235017147661288019086a0a04630805923b13ef6630805902060b640479187108246bc3e5828f055a0abc05a8d13033e07a41f78fbca40314fc6ba51ef82060b640479187108246bc3e58823051e07a415682af060e02e47c285070ad546c60b491b1030946de0e287b69d133a1c29f8e88a2530da41bb917919d10c2e18583ec886b0a0466981a1024610d48db479f8832489a1c4c1b7040100661288209011e01fc1e0801901fe44a43cf91290032094403f920101b6046407f820905b247bc1c452039f8200f46f551ef8796077407f82d907fa48b43c28fc1237a480c01e917b1b5238246e79179095a0d741b491ef1c1548b6104911922ea4886127829306d248361d083eca40703fc91b8fc1007a365a900d12900320944900807e871337ac158803d0711480610481dd22c20f2c6e782771bd547ee32692271c01458607f82d9011e0ac401e9160a3b302d405b91d923b947be3b0839ea3cf)))) (q (q (ReplayFast.packedGroup 6 0x45bc8dd8fc11d3600f4809447b85c226cc884836d2032049c23d903584de3dca23dc2e122120db4104808f00da01048dd87850f664464420877502d2454c29c840b08f61934913904aa02746446d446ab855a0b1c8c78f7288231edc00c86ab08221e22808c6e70ed53c862a6853f1e421c1c78d441185c2082420880d90226043408b811b197634046b881a3038a40446748d4f22f63a5c66983a10246466a808c1c505e20b84104808f00da049c8cd83a120220fb41b490a3217648043d1501187f6353a801c2f122f20da46a78ff387f60fb2208c27f0822321e67491491a9d10466a782e1082232ec6bb8d010346321c1378d129aef0fec0ee91f30f8110461fd82f105c208240478ff31a0210448db828f055a0cbc6ba91250a9a14fc6bb87071ae110461fd8ff31a02049c0e682e10412023c036819f1f2e06848c882ad19a6344c14780590fd2455c05b9131234a428c0b4920106de0dac6b885291aba013c3bd859708221c7a7f9c1cd05e207743e0819f19ea07740498c6105e214e490080f11ae2006c8e64f678f66443274bc1e305e20fec1bb83ec99eb0b84104808f00da45348c39173235e48823e0c1dd07fe0bc41708209039a049c8cd83a107da0da48bc46ab8f6e0b8400c86ab0226043408b8cf51ab2340465d8fc90746068c3e046ab80321aac3c4c78919e9382603690d70f764404858478984f63c32355c7b705c2006435587891f92379480182e1190e09c413d8f6c9bcb026c1708209033e068c9098d011e8e014c1d182930fd244c43ea83c91d2e487c13881591e4e0d3402382b304511e2617082090ffe1e246ac83a3078e46d41498cd319d21fa47b3816e8f130b84643915905c208241d18b1b0526047c3f491731c121e2491747ff81360b84104819f034a3f646ac910b07460a4c3f487eb22621ffc1e48de5215233a27eccfd905c208241d182930fd21fac8b987ff1c1242ac2008de51cdd382613d921721611aae3db82e10d5638247e48ff32007356468083a30f831f040f54ff38f6e00647ec82e104120e8c58d91b50526047c3f491731fe63ffe85883690fb93fce13d8eb49c131aac3db82e1041200647048d5919760e8c58d91b50526048c67487eb19a6076c3ff81b71bca0802704c6ab0f6e0b841048e091bee0e8c58d91b50526047c6d487e9245e3d9e8b987889c131aac3db801904f63d9c7f98e089ecf006413d86ab0f6e3d9c7f9c1b71fd740641048b1b024639ba355c0190d5609fc6308cbb1f2e0b243b34fe984f637aa7ecc27b20313e1e18e917c8d571aac0cf87b705c20824047806d1c12356465d83a3039e024c14987e922ae44c48d283c90a7233a4707c073241138263db82e10412023c036801900e238246fb83a3039e0a4c3f49157226246941e485391b52076c07883bb10e13826170820922fa0ab414787e922620c74855827b20320f2475a49b3839e073475f46ab833e1edc00c82f31ece38246ac8cbb07463e5c16483bb0d5626ca704cfc905e60b84104808f00da38247c38df71c1e484c1d180530526455c8d2854b1c023c1e25f80869c130bcc170820900da3e1c7838e089f0f067c7c34fc9839e07147a34fbda2620f227cbc19f22fa02d468080590342334a7b3c0191ece3e4607582009f0f0c4c8be4f67862a10046f5917d1a9d3c1e0478df71c1e0e8c0e7854122253c0e38687669df3186c31f4eab81ea3be2753c2e5229937961f7840121aa0da40b79216931f263c3c28fc1000a001c58d498f87460b8c9089175131e004c1494c8b87fe0bc4086805b058e02e41978a018d761d9a4c7c3a3039e060a3dbcf9f0f4b09f400c43d387a603c23cec15b02c604c41af46d9881a120a21ac6d901e1006621a80191fe5020e0f1807301051e660b8803521811e261b490b08ac707ac05185618f261f3200cc43500323f4223fc41d08cd01ee01e81a300f5094631386ac80ff1eb43ca4019886a3c34128820905b601fc158828f235e1e6407c808f00da10d400c81c50346322c8c38ea7014e01246a79021212a40cc2b0916680ff10d403f8f0c879746f48e4856880ff10d46f5801904a210d403f847f1a9e1e241e58eb503c63eaa1e5c78900b20f2c0e2810305b63db42b180db01b2043c8198f87206a1e747e091bd0086128c81090290c8e16ec8dc479d82060b6c82f45638f1201640e281030ac6458c15680b50172067c2949145140240822b1c1c5011e0b6c03690330ac60ab405c85070f3a40da3c4c7891cdd11fe3d2843504a211fc00c47a582121eda23fc109131d10d603f843508fe1e947cb4c8785663ffa3d2cfc91e0e37941408d3f01ea00f43d28e6722f63aac0e68c869d4f00f407a8fd88f4b0694091803d01ea08241708fc10f0a1e1c8ba87ab051e0a4c15987a488ff10d403f825105b611fc0818ea71e0636f410482b1051e1fa48b7828119ea3be601e8fc09d4f3be47b38ddd007a068c0e28103078201ec7e087850f0e48443d58f911cbe45ec7538127109a41f40c14f9182463ef27b3c2db04123d9c01e8c8a9ecf0f2c13b8dce9e6f154464f4481841201b47e087850f6644644208775109e454c29c840b090247ea77ccef9050234c2798c50f01453be610482db0502040c65d82b1034646dc1474c8b8206068c1588fd888ff094416d843500fe11fc7818dbd1dd2) (ReplayFast.packedGroup 6 0x38d402c836f0ecd05be049803f02de0bc41ff81dd10a248b478b8785010212943068f1c82df3c3c0b78e9103b631ec2cc416f86da048485887b902cd02fe03d804b01ea006405f827d1bd502fe03d804b01fa03cc00c80bf02de18041ff838882df02fc03d804b01fa1edc06180190c02082489382ad05920a3c3f4917321620da40b78381242e40621c0c401239502fe03d804b0f6e006405f80fd0702180613e8f3c8703040413e8e6f20660bc40ee809310a2030c1ff922d0f0a00fc040849902461ea410480c10c42067c3e0919b028e3ad41d08c8f2052169c1f6849f07020df430090208c4307741ff80f30401180602e852902f7107423140bf80f6012c08080fd0f6e082405f80c300da05ec7a38e3d1ea60e8c091803f05261fa48b791730ef6102c0409153093211cc32683c71e9d05ee03d804b020202fc06180f30f6e00640bd827d1cde048c01f9019041201b41d182930fd245bc8b9877b0102454c205849908e619341e390288b331d9c1b783c9803e05c21e3c551092105ee10490511d0e0e8c091829316361fa40cf913107923b4c0bd9032809700643c4807b01e61edc00c83c70096166413f8cbb01ee34046a7917b1aee33a22ccc04b04fe353c02c814101e60fec8bd8ce9071234040828d71024e0bc41fd826f1a26082406080c301e644a48bc836b0c02466c1d083ed01da35d42cc913122e605a48a985c70b9a19346b98d6709761252300c19f1f2e02dc1568529051e35743f4804f0faa1aaa1c4c1dd07110dbe1648c848097012c1b7910b197603dc68087c1190d0dbe13d836f1bd603dc79e436f84f60ffc1b781bf21550dbe0ee83ff01e647cc3e08eb4809702fc06080c304fe334c1b78c7d1a9e030c06080bf06de34040828d71024608248cd83a105e201b41fd914904de33a46898e0900960da41f680ed1aea1664898877b02d2102c2e385cd1ae6359c25d90c08b33031406180f30fd2210c14782ad065e1bc438391d486df353c6308c8b1a26012c0ee81230c9233a4104806d22f2400c1b7836b07420a4c76b87e922e61dec8a986210b321c7a1e3c601078e1edc03d80c30032263c1048d5907460a4c3f491730ffe04b47ff498f84f6406410480c307462c6c149811f0fd245cc85883690fba4852300c3c702821edc03d80c301e600643008de5131e3fa465d498f80321edc03d80f301860f1c0a08601131e09fc6a7498f81e63e5c164827b18c21d9a300c19f1fb2263c6a743c78f6e006403d80f301860f1c7f587b70412006403d80f301860f1c13d8d590c02334a4c7c17b04f61ffe1048d5919d20e8c1e4918905250f1e4d991a91366353c0cf87ff131e42ac1f78f87078e37da4c7c209131e37ac8be82ad051e1fa480c8fbd1d6926ce4d9827b18fb334c0d08d009367067c0bd827b131f3564674836d22f11e9636f876a8d57067c05a82ad06a608a203dc07b0f4a3f42240c20523764414127441186720d7a0b2c4c3010d01ee3db80190822059403d84811b7a00f417082091f821e148ba86aa890301ec786810d05e20b841fd826f1de246ec2408785038648b2240c2f105c2023c036918f23760ab43c2832f10823c8478f407b80f607440e28f55131e09f403d81c305e20b841ff8480931f09f403d81d1131e26cc7c48ca1191526ce0e881c51ea9263e0e281c305e20b848dd8785245a0ffc79e447d8a8214f481c90290cbe12dc248407b88fa263c03d417f8a7e210203dc17f07820c046f58f3d07e601ea4c7c47d02fe0bc417083ff03ba12069168785240505fe10482e11bf60a4c1d08e97131e09bc10482e11bf60a3c24089b30f161f44793817f03d51206170808f00820acc6d48dc9024e12024d9d1bb1f8200f46e7498f9d2e0fec17882e103ba48b41f6826f0f0a0da48dd91791d3511f623e82e1131e1e141049175051e0ab414983a10f161f4488c90b106d209f479e89b322be39ba4d9c2f1021a016405a819f03d20fbc19789b307d931c603981e301e126ce02c90f30172067c35d876703d631f24c7d1bb04fa09cc7b6447d85e20b841ff81dd1f0a46ec7e0827d007e3db46459191036e31c20b2c16508fa0062355c28f05663bc41378f0c88fb09f4786447b807a12a4287807d0867467c051417f9b9e068c793417b83b61004100416588221edc1708209011e01b400c847b02ca11f40e78fc90d5637dc01e8fc10f0a1e1c88c91750f261eac8588293051e0da40bd817f056605bc05187751ee639e4283840b028e169c219904900c6191c23446ab839e3f2417082090d56449c73c803f13663f0223ec0190f6e104423d82e10412023c036898f1bf60a4c1d18df7007a3f043c287870f16446442087930f561f44858915306d211f473c816f1e8e3afe0d181ea88fb484423e4dfb85c2023c03687e922ae45bc8b991a51f8246f48a98539008600f424c84770c9a37ec8d58e00931f00643db841108f6263c80c898f02ca3afc81a4f778d6a1ab275fc2e1041246ec4d9c785223245d4858915305261d241d28370931f0b84104808f00da0e8c4c78293033e1fa48ab919122de45cc8d291bb1f8246f48a985390086126423b864d1eee46ac7be447d824606943ba81850146051c310847d0b3210cc20b43c7841248641b48deb02de0f1c737447b85c2082423d8ebf0746263c149819f0fd2)) (q (ReplayFast.packedGroup 6 0xdb415a8ef304c63baa445c88b10c522461129176911700b400e839702b20ab404c8093012e00bc04a8dc1051638a46d78db7112221ac1288249111608946d64e29a47605f44424db785620acc0d38ee104de3b726d7c093012a360c15882b31c5a09bc7144da19b4236bc1b68db69baf024c04b8dd7034a395a6d9c093012a0acc1578db29c57026404985810a65370604b8e2b1b82068c0d28e369b8338ac04980971b1606846e04e2389be1a3a70ec099012a486270ace1d1c2a0ff4711487f90c621ac0a1887e9c2b38546c081a31c2d387670e83a31c2948f64a6923b813202542fd522b82860d4a914c1bf02820d4a910c61d0516137c34a521f812602540de4eed8126025c04a8dad1dd60ac4776521d843e45da90cc59b0bf9485e2ca9086a42b196439a52138aba1bd276fc28b075938ae0498097012a36c476f81a71c55482619b92009dc7187431e43718e8a0dc2717c093012a3b8c6da81a71c5d480e39e8766a40305f41d4519f807a01f48cf8848a3f70cdc1a951f3805a037c0bb51ef8b2616ba8ecc05d0171475e14583a68437086410d8734a3ab023c16c9186a39b01b41028774a397049c88651c58122151442051b781f2040c6554229840a08a28dac10d058202e28d5c1e10766065a8d4c11723430774078519b8a421d9a8cac5590929463e35886a6a3131c3c2a8858ca2fb0834152517b83ba0bc41ff83eca2f30154043491f8c3a18fa485d12901e202541de49079216241c21d891e921710f421b890aa2d7142c2848d92a2cf2a846229163860e0fca643cc870905457e2f088330f1d457608c810b1b31456601e850b014545262f684e2a28b0ac48a2514780be057a8a2c0a1232a0a3289bc1cd024e060a897d19f01413a260268e88a253025c17b80f0a24b16ac2ee51158242049c6c15113827643c2886c06b225d442e8eb828ca20b0ac4881c209051943ce0318038a1ab081c159828ca15718bc3aa8734a15302b4168480985b20c34404828ca12f0b6410382af051d42360ef813502ed3fa62aa8fe8a0eb07841d982f707d941ae1d98b40a0bf1d3c1c88762a0a70f0414283b6a0a30b24825c10d0171412605981c0a073186c38f50358c3618f280cc39b06c1404e11b835e96ef1d6c5bb4163825e065a0aec163003e0572801c59b042d3ffe2cd85bc9fd71ac43b34fe9884212427ecc5910b613f46045808f08d7089415d446188c2008c2354fc9821e02e27dec59b0b7d3e5e19d83bc9f13166c2e04f8786760d927c2c0b31efb06440df4f7388aa170a7b6c23f06cd3d562c386169ea711643254f47853a0ef279ec5d30c1d3c862eb85ae9b7f189c353495783fa10124a7c4f30bed25260c885f8927f0cac204493188a614da491c5af0e2a1d6244dc1530b8118a63158629007121762cd85f687571cac2fb4327862e0c9a0d5c6690ed5022604680910356163c04485f3129102264ab81ab0e561dac36b86df0dc21dbc42e8089011a0244045808f0b42168c913893f075617ec27f85810c2a07746e48dbf1b7617340b88da08757168c395876b0dbe1b843b785f503c2244407881970b160ecc30a8dc91bb906ae4ab885d01120234048894f126206ac44d8dfb129217e41d5818b11eb24443b843ab878206ac44d808d011e17e40c883ab11e9244637086df01e23c3c289c58b0c2906ae4a7893112ae024404581ab0aba161c2c08911124610dc2894f1f8dc203c20d5c61503ca023404581aa9e1f07ec0fa80f0929f1cec4a789569e1b079430a494f929e1d9a774c15506c9257618382b892af02440478ee91292255c2fd85f70e4a1cac3b7876b0d8e3c3c0f082ff10ba0224048808b011e1b9c07887670d36377408789599b9218524abc9591e1a24c44ab8f1f0ed61b1c34c8f2112ba3c9e39b8766835b050c0d64f218dea157430785d30eb21d0c49f49578122023c4ab8f210d8e1a4a790c76b1e3f1cfc3a6893f12ba3c762eb87589e3708fc1af4f0f8d26255a786cf0d0e7e1d343ad895c9e1b166c2fb873b0ede1dac17f85570dde3bc634c87669dd3023404885f30b2a24fa74dc29d0d513a5e3a187589d230a741db4325864a1c4273cc20d054d39be048808f1c6938f618e8402929f024404786b90d62253c4ab8e358c3a1a52704c5570ddd37ee2c985f29bef01b440a914b2202453400792049bcb02442a388409b93024c08580f09b7b106425a90c09aef017405b4d738a0245ac2824d598f26203a689c06b0b9a43ec85e816c99d3069c0504ca18c5a1a9a647c043093e322e2428c87a3ee01f2642cc7d201a12ac8004c7d893e12948034c7b80a202da630c2f30e0e2c6e2a986ee936704d4917498f83be04d40cb48438d8614d22b0c0a10ac207aa3ffc1d306da059a1b5c2e1041248dc3c2911922ea42c4149836b06da0ea23f4c64708ca11a426685be8f8304bc0ec81b1032d1ede07d80490a1e0292128c6b304a11e260cb819b027a17da355c08d00da0b9c0e791028cd31c843b3466783c605c2324c63524391886310853f0a9241a2310d0750a7a41aa300c6670cd21cd22ccc73b0ecd0e26178832e87031d4c3b5416f884a108c39a40bf811e0b8c88a404b811e0b8c1d1911280330064025827d1fa101ee8829204809701ec06080c301e61edc00c804b01fa040407a80bf18f63ba478d8dbd02de) (q (ReplayFast.packedGroup 6 0x3f2c15386b10d661a7c93a80911ab93f2e36086bd058a49d40458cb69f1b16ec9334f4d804e006c39e8f4c9f07480c013801b0b32057a7a6c73b02bd3d2e6b8850d19793b6e3b084990bd121f61ae807100ee35b21aec35d10fa1794768c5d324f9221e07480d70e1214742c6487d893e12a424c80e901ae01dc7688c9d10fa1d9c7f3843b0b1a1afc4434ed180ee41ba1aec35d0cdd325e7a484a31e950d7624c802b00360d7476884a3192e41943068f4c9da301dc015801b20b6325e2dd846708c61afc095435d80ee01cc013801b01fa325c82d902f1da216ec0e3815f02b60d740cf90af1f05325e2e9849909463b6c64b85e524f93dee74b8894992f03a407380d7004e006c0148f8d192e409c0af8fe70ece0d742c6852b0d861ad47bd8dff10ca0a9c13e82b505663f2a7c6c02b00364a2a76dc0fd00e6009c00d90651db616ec0e38dd502b63e340cf90afa15e46ea945c46708c605ce39c8172a5131c5c1a9525f80ee01d47dc925f1f6d3a2e7c084ad1efd3a163b0927c9cff49ac24c802b0036119443c85650cf6224a337c0770cde3a12636cfe70b1919be24c9289093e128c6368e8b1cfe19bc446c5270ecd19be07480d70056006c2c684650cde2232944c07119b13326038807519920b6c665c27d19954a1e2e488808ba317443ac5285856a4542095c0270036480c0af412985b6019c8d292530ef21954327812902561c7a941c2e723c1392613b8e48a5031d7c45f4c6d8056006c39d873908ce31b293fd02b1dcf127c8114dd58056006c6ea407f834e01fa6ddcdbb1dce06946e34dbb834e06846dd527d8ebe225293dc67b08c949d6344827d04ee193469d8d0f239708149294cf181d200ac93a4cc78826138a662c1cd239532ae2c985ac995332a46638ca503463312654cca9195606946784ca9834e06846545279844a190293bc02b00361aec321846480ff028c03f8146a4eb1aec35884fe8e0b0ba416d8d570e0a34e2939d2691a99322e00b8007191549c6021807d24df11043e98786a4d701dc935926d894612a473d526b80ee01c4668849b199d49a625184a9203d499e015801b0c86119a932c4a3205d498e3608766a4c346ec3c2824d1081323e2068c8ea4bf01dc03a8071094212b468f525d8fa610fa92dc2550f7205b2446c88d10ea11e444052598e8e40e292bc78b1026128c241800900f94956883816aa4a70b6c87e47778eee4812928c72f0e660872927c1df02e14936206849d0905492e102924985d24812923c569238f471c413524380a2042404344918ab2124291fc523247b106c27e5219824606940c2520b8ea61db28f9c2df01f245328a2c5ed030d0f360eb82eb079944f616c91449e3b0734093816c9dff01ac0ea91869dfb042c0d980b49dbf10a439a4c3385c20952423c1b502c50c2632980910d1a082487e9205108e1f8c18488030d9d30c622f805f0c9530a60ff85830c292cf60de81c1025e43c251dc5570d4210a427f49438e821d0c3a2873f167a30c44a18c290ede1dac1e083e30d8e1b8c5b58c330e2e1c4c1d4868f02f213742fd49438e821d0c6188745167a3b7c1e083e907d60f8c5b5894312821cfc3b586c70dd61b8c51d80f097f3160c54dcf0f0c2928ee619871723ae2a6c77e8bf90d8628ea77ec7131c453b7e39f876e9477160c61985eb14763b7c54d80ad1ae614ca51dc17902fa436c51d4efb82fa3b7a779c39308093bb60b8838a9dd726744bb814313b921a6430887d028621a2770c073227917c60be85f09dbb1bf487146dd8dba3a363a8876a9cc71d3c1ca87629cb710ec725c61d0c751c5638a85ae9c6f1d4c1ec876e9c5f10e431d4e2d8e261d6a715c1dd225138a60de81bb00b202e270ac4f30a69376630d863a9baf0cfc0a783649b6f1b246dac61f0d1d36be36180b305a1253600f920a9133346c7cd849f1f3922167c78f9f0d1a3e9a43dc4010126025c18e8863846e0b323d0c23706cd01ee03d807c880321c444c886710de218c200886f110a05f48508095012636d404f802d003a17942f3815b1c5e183443d8099012600c400e87a10a61221691d888491c70f0444ec74d0edd2266437889911c61004460889d129a48f4460886f113a0cdc0be8daf1dbe25926d7cdaf0132024c04b82510d6a14cc356857b0c5a1a224a6c093012a24b404f923b129a05f46da48ed8e7e239e1e0876c91cb0ad46ec48e18aca1bd2452c8a51b5614246d248a58a161434762489991c623b420088e510de22640be873711c22292472d23b11cd238e200886710de368444c8db711c623946e0c7431e3936de39d8e1d11ce05f4470c093012e025477e8db50516027c47491b311c136ce3638770918710f431d4401873a225c20088711186219a6d7c6bb1c55230e18e8093012e230c1664dad8bc616f2461c21f072e1d6c3a29177118536863a2875a924f0ccc1a9488b812602540df440190e21004437c1fd243d10061cb82ad23e60264049802d003a025c017809502b2222c20083fd10c636b4145886f1b6e36bc6d9887f1dda1cec131824924663684128809f124d36de016801d02b2024c0be83a31b8236441588e629b5b0ff4200886f005a00740ac8093012e02546d6817d1bae37046c582b51b6d370643f8e1d110936de70a8e5b1c820db41318e4a9b5b36c47468efb1dfe) (ReplayFast.packedGroup 6 0x23fa665c07700ea3eb410282771ee90b1603b80751f5a0b6c0339173220245348ea808b1fb637e41629126999301dc03a8fad01ce039406b801b00521c2c35886bb0d7a1bf46789001054e02e482e90551fb637e41048c9b8d1a45822e7c12b128201dc0398ec106ba173c239901f0ec2174c3ac8894928b2504239855d0ba612ba4a0c35d08e604ac24f8c990ba601cc7428eb08963183479c412b88e625043b084990056006c25884630b7611941ae812b0ba603a406b80731936128c33d858d1c4e17343af8944993711cc24c801b005612c403884630b7604ac1ae8073198632662e68880896325042398499246a12c22b3c07300e2072c0ea8cda896311cc2b3842d0ba612c4239894106ba04ac2b38cc90b9a07542a4807504fa326466585290a4639547348e870122326a665c07500ce36646c48d8d0a36365c0488c5e993315242838cc903aa09f42e6807500ce022c07a8c990a3609dc6698e4d1c86332c8dd926124a9334e07a803d011601d40338c5f1f8238fc3c382b50f260292665c0671cce390c87d91f72375326664c8e689993141c0398e270a5218346c08e170396332413e8e1e999301cc0388cc301ea00f403a8e1b00ce11dc13b8e189937019c62f4c9981ea00f403a8e5500ce11dc724456786ba04ac2a4894100e601c42518cc30b9a01c464d8cc900e6330c0ea850700ce159c3c0810719951e063c0856c8acf159c64c4c9b81160244652852319a532660388cc900e6330c0ea8067045b31743d3412b928211cc1ae807718fa04ac741807700e2334464d876100e638940ea853f020201d4728849900ce00ac00d8cd7193245343d387d522e620ac11684650a0e15b437886890c9a09dc90282051c8908b631c86471c8a0104102822d2246093c1a68e3b06d20db41cf83fd1ced335e3b084991a0a17a42da85f7233639fa64dc07500ee394416d827d1cc932660748077011602446ca923f1d0104ae239849902553226145907c9283250463ec499251d318e6828766928311cc24c8941025639c24a0c941093201c423984a30256333262ec83d0c112506239849900ee04ac736489391263534255901e9127129424e8d4a88e7224c3074129a4a611cc0944893893201cc4a08893093e129464a8c5d10fa3b1a62ec35d1126126464c8941093e129462e8499251e216e42d8c7c98bb01d49478fb29127250424c807700ea224c7dc84ab251e3eb2449c941093201dc039889318ea3b3c255887d1d81224e64c8941093201dc4498c85191221f249cc2b11fc9224e16d894101fe0d740ea8c5d23c24a2c24c80771936413c309876707fa21cc38480e901ae163436189391125216e2a4806703aa173442d8c5f81fe0b6c420910d0f0a00147e04c5d928201dc62e90af2059317603b835d00e612949464941893201dc038929119320d7424c80e901ce035c03b807300e2006c0148c5d18c6350c6b58ced0b9a3f9c2c68c5f0d861ad429588ff11620a9c4a08cbe98bf01c4631876698bb0d7466b8c9918ba3d347f34c5d893203a407380d700ee01cc038801b0052163462e8c5f1a7a339c2e387670d861ad429588b111fe0a9c4a08cb898bb035c24c80e90b1a01c42e2849d251e317469d807101ce006c01487670d861ad429588b111fe0a9c65b8941a4662502947cd0510f9335e24c807700e233446298cd7093a21f46674c9986ba126403b807104fa326494792919a9a354c62d849d10fa352a947c07700e642bc816928d9d664a2e2e38880a15f326424c849f094a325443e9024993301dc8578c99094a40ee251903a993340b4632c4ad2055219664d84ab192519be64c84a919250d761ae8c650cde128c2528865251609f481d528b8932127c2528c9510fa3e2e13e902490cb3194337835d10c9384610490fc994708941ab48658932127c2528c951946219264acd051929328e252849f09321d9c933906690cb129424f84a3093200ac00d8ca320c640ec80a876704ee190c7c584650d8614b470882b510c9454e1709152a4fb10b4257466f86ba19bc632527ba4f61632933c0e901ae149c93b858c92730c1c43248fd91fa0c1c49c507392ce0c1c4824c9d81fe01dc03a8f591ba6010415a8f5b109119be24c80e901ae01dc8398c9d095612b482d866f20dd42be03b80711a9a354c2508d5098cb0d746324f8d893a34f26bac01b1f92351635e876688ef0b6c10282b522a2029423b87951a6b45cc9024c5d80ee01c46318c5f093a3172684c07500e20b6c16c8d1692830ac415a8d0891ff250447f830711613496371876c9a0b00ac00d873b0e72119a632c07100ee35b46bf849d1ac612846bd8c65093221f607480d70cdf3f9c3b385270b190d76337849900e20d7443e860d1aaa34140388d2504fa3512692c07300e233bc0e3810300e2319407480d718da01c4632812b1ac61d9c283807100ea349416d80771ada039c0338029110e1b0c35a852b1aea0a9c66085431a6a01241589150825716ec095487d86ba19bc24c807110fa35ec6aa849b0ec2358c2dd85e882573e34095430985c201c41844d658a7a01c40338fcb1a5a023c17088410f2242bc933927506131bf4678870b1aca35741848d3aa4cf03a406b80710056006c35f86c10c8a02e427f8d0f196e3574159850b014942be35886b324e93f2e07380710052))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc03b8ecd00ea3edc80587fb246e47843c2904d22ea46ac8818fe286bb013c0d3819f025603f403b80d700ea01cc033801b09521f841ae8eb31d42369c76080b7016a148c156827d1d963aa43fd80910a7648dc3c2878d10821fdc0f3830c86bb009c0cf80e5009e04ac25487e1032e069c03b80d700ea006c1ae8f9d1ba63eb405b80b504fa148c2968f951f6a024429d836b08e60ecc7ac8fa905ba448a1b5c27d22d10d760e3804f0242067c013812b09521f840d081a701fa00fc03b80670cde37a413e8de30ff648dc8f087850f0e37d43d991ab109e376c047836b06ba21042cb84e10c46105a337c5630256217c06b801b016e02d436180770a4619ba42fc0d7003602dc05a86c30932318c29747fb80ee009c16d82e705c23ff48d58fc68fc306840cf80fd00ee035c03a807300ce006c6dd8ef71e163a3c78880b7038e148c78b827d012214ec782923705b643da382c1c7216d173e07e90b68ac7173c0e3807300ee31d4027814109321d9c2b18c53038221822e7c12b009e03f401f85cf0ff61f3a2e7c12b01fa07ac2b1c077009e04ac2b181a700e6369c09080751ba637a407e803f0932173c9338df9095638143b0888704ee38047e08dcd10be103c8e687848b9f01dc63487668ac706840cf80e5004e158c0cc80d7003602dc28f85cf0e4a17da2e7c4991905158e03b849918f2320a095c12b11010b160d382c488e7035c00d82c301690d7604782090ef10b1607b80a2825701c403b807319ce0b1409543098f5a1f0a162c5d300e201dc6a68edb0bca3dea116c1a70ac501fe02280f700fd04ae6b685c71ad504a639785c0809f0b14095847306ba039c03b807300e2019c014804f02521c1411683091ab633fc6738cd10c1a1d9c0ea8d690fc214fc65c808b009203ec287827d1a7a0b6c3c091510de60ab41588d6f1a5e1a6c1534309845a126403980710a92173c6678ce519fa075430687671abe1f843b08cb7011603ec6b28fcb008e34b468783090c8a49d22e7c071128218342e7827d19f1173e4a0860d0ec208b424c876705b601c40398cdb0ace15240338c530b9e221c8db864d1a0237dc87d494189361524116807100ce250462c8d0303aa17343f08cbd04fa350462e808b05b603e43d3470582520b14095847300ee01c46a68d4b19f6126c3068d508253013c162812b06ba126403b8071039604a462d8d4d1a96152424d8d5118de1c146418cb48e0b1e6c07480d700e2019c013808b01ee01243d3870505ce0b842c68d491a56141c051819f034646ac6794c6f80e201dc6a6807319c617342a48c5c8253013c162812b06ba1264116812900ee01c46ad8cad1972012407b81cb03ca18547f38c6f0ecd32b60f286151907314c3b34c6f81d2039c06b807700e2019c014858d0a0e1b0c35a851d054e359c697854505c2454415882b31a7a09bc6884c5381d2035c2958d750b1904a61ae81e502560b146298615009e08b40e5849901d2039c06b807100523f9c13b827d0b1a1b0c35a852b054e11dc09485cd196632c465682af11613166039807119ca315e24d8cea98a70b141168766928301c49358cd4845b01c4013801b0e7a1cec0af8c52825311cc3b080f7011604ac162804f06ba072c23b854900e208b413b827d1a1e34ec1028047025108b61ae812b058a013c13b849b01ee022c0e584770b9a15240f2849901d2039c06b8071005209f41168c591a82342c1028fe70ece16342e786c30d6a193415390fd05c234a2116c0f7011615240e5806705b608b22e7c0e901ae1d9430a8fe70b1a1afc3444477893203a406b807300e2019c62a8ce5194e126c02480f719d63f9c2c6827704fa141c66e847719c1013e162812b08e60d7424c807700ea01cc0388d1f1a36337c68e854903aa126c691860d19ee01c403a8c5701d2039c06b806700521d9c7f3858d04ee09f428386c30d6a14ac6838d19054e32bc02781031a124a12162c49901d2035c03b807512820b1425485cf1f3a3edc64187671fce163413b827d0a0e14ac64e8f948b9f25042e780771f0631bc3b3466f8cde1d9a64dc36d1099173e16284a91282126403b8c9b0b9e08241028cc904ee3dfa664c0e901ce035c03b80290e12163413b86c30d6a0a9c7af4c9b858a010c2548941025611cc1ae849901d2039c06b807700e6019c014927f1d661c24443860d03aa16348148f3b0d861ad4048854501fa0a9c7e782e12241173e2398761058a010c4a085d306ba126407480e701ae01dc039802904ee09f42e786150e12221c2c686c30d7e1ad4153868910be193464d8ea91e6a3f1c80481d501fa0b842a290fc993703fc16d9205223225163c28fc08b9f0b14254894108e601dc3068f7f20160b142548073128201dc24c84730c1a3b3402185d306ba03a401580ff05b6173c4a2864d240a1f6c880879310be3bfc2a2854d0c4241c434c84ff0a0e14947018c93856a029242fc75f10bd173e07380e501ae01dc00d80290e121ac435d86bd0dfa33c42e7494581d2039c07280d700ee00ac00d80290d121afc35986c10b1a13fc37785cf854e02e483490711fc6326c70142c5928204ac239835d093201dc03a8073203e39ec6498ec11f5a07544a29057020214fc3b08f0d1e921d9c2e78ccb04fa332480082db058a093c902836d0c9a411c34483fd0d82) (ReplayFast.packedGroup 6 0xac00d82771d3a081413e8ead01fe0b6c3b392770c86119434485070a5a19346d592052326324a258c07318b2127c2518ec488eb126c6bd4471836602da20bc0450459049609280670ec2225407285d30ba222021c1c55d0c290d760e0819884570da483a412b8b4a1cd2092c04f0242019c0728075024a1294251812b1f8609f480a92370f0a1ecc0f89076825712640728125094a127c64a887d024a039424f84a500ea3ecc8338f8b10b50496092928701c904960728071193235fa033c07100e6019c67180e5110217346aa406780ce03f407f80f501ca128c24f8499024a3fd47f78de10abe3cca092c06701fa03d4072849f094a126407480d7024a1c3c2c6812b0a5212c4812412b9b8618346f74125893201dc07284a324fe019c07a8ded009e01cc75b812100ea3e84648803f04e63dbc10284e101ae00ac00d84650172105c31c82ad0f5e1f5c1154067809e00fc7e087850f660394251804f00e6019c75b812103e240f2033c12500ce039425280730256183475c412b81ca1294306812a8497411481b868d1fa904ae0728c992081019e63e804f00e6214c3c287b30f0e0394251803f00ea019c79f8eb71f42435c0e3812102d211c423a812b0ef107c60ea85cd02d104ae1258840824b1e143d980e50946127c252804f00e640948118eb1024218348138f390b9a213a072c0770256049407281f106ba49a4306902a86bb07c4027807701ca04ac092803f0c1a40ac080894501ca04ac027807300ee3acc0908499024a07c4306902b020240bc0ea853f070632342b18ff107fe0d743b3456380ee01d47ce807100ce00a418082db1082023c045808d1f9e37a47858283058641aa1c1c07300ee3acc03a8f9d00ce0e0c80b82e706da215489541f180e601dc0728eb3205a4a2c81740e5824a04ac027849901d2035c03b802b003609f40f880e50ac64034256900b24f601dc2af8de301ea00fc28386230f0e3f02311c0f500ee01cc75480751f2a00fc01387930146029413b819f034a3d9478282b30ff63f1c24091ab06da3ff22b1c0e5093207c46828125009e04ac01f86230242158c2af925f246e1e1c3d584e1082f035c015801b016e118c0cf84168e0b146c849866f9f7a118a2b1c62301fe00fc24c80770cde497c91b87850f0e1ecc3c9877f04ee3a2c2b18e03095a38122b1c2050056006c2b182b50a0e08ac31c84648cdf03a406b802b003649ec28d850701fe00fc7e087850f0e1ecc3c98277193a0b6c337856380ee00a405180a5034a324c15682b10ac63bbc8358f5e8cdf01dc0338e071c0207548e2462381fe00fc03b849900e63b3c2568ecd1f821e1c3c687930fee157c6d386230a0e029415a82771d31188e039807700ea3a8416d80e901ae00ac00d858d08ca1bc4323830f056a3a622afcd0501d23fb2114c2b5040a0b6c237847307de1e543ea91730452093c1a68369073d1386296876688e70ad405040e58256013c092827d00ee07c413b87610ba600fc0a0807308e604047e087850f66157c2708ea902421ffc7fe80e506d2403c2cbc1d502cd157e03b82770ec209f401f814100ea01cc7508f95024201cc03b80751d42040442980671f821e143d985971f520b740e988410abe14ec43c8c9d0a463ed22cbc07300ee01d475080e506d2059c0ea8fba89c3040444a81e505b648dc3c287b3223209dc3ae84e08ac701dc0398e991ee204843ff40e581ce03941fe83ed1f0e0e7a270c07700e621b4240824f07263a6400988730ffe0fd2239c1f10ba649f21b5c5d30ebd07c60958077009e04941b581f10ec23b42218c27706c90dc618383f886d709f403b8141093203a407380d700520dc43068c850b860dac62987090b1a1afc36186b5054e10c447f8473116a22b421d85d520b111ce03b88fd0baa24e4702443183fa0e5c43443718c1a21921b5c0770c1a21943b3435d81ce035c015801b24ee0cbc36186c108c907c60f884ad0956415a0f8d059095241b2092c077024a3cec0f8827d1e6907c6027807700e6049474a812100ea3cac79d812b01ca009c91b82db0f0a45d43d987ff1e8a07c40cf835d1b8e36ec8d581971e5e0e84882435d809e04ac09280771e7607c40cf80731d2a048403a8f2b246e1e143d987ff0f1a1fdc16d80ff01ae006c05a82ad07ea0c320f8c07700e63a54090814100ea3cac91b87850f661ffc7a287870efe1eac3c980ff007e12640a385a703e23d441ae8f49086e10c40518dc704ee3c948e6809110b2147c7a7435d80ee00ac00d84630a0e14a40518dc683e301d403b8f2b01fe126406b802b003600a42ae84a9192e375423184671e4a141c31c8205014608ac6e382ad055e02d4797906b03750496027812b007e126403b807500e603f42b1835d06d611cc06680cf038e07247598ea11d9a3aa425484ad246e3b0476787850f0e1e2c3c7876122321eac3bf87d1105607c427085a7028e004c092824f06e22252270c07300ee01d4750802b0036375423184671d32141c31c82050ada0c1c11544738256013c07e9138882f169c0a3436b86ba04ac07e804f007e01dc039827d0e0a3aca1aec5630256013c07e80e501ae01dc03a8073004e006c0cf81a703420d747db8ecd1c063c640e380b5032e0ab41d0836b23220b047bf8fe323760814170910a86d7009c07281970742)) (q (ReplayFast.packedGroup 6 0x16162c2801b0ece31ec39083e70ed6155c2828ccb0836160c056853699b74a243ad4cd7924e2d1a669c61b0249332e282802b225132660a18a488b0b32642c24cc9a14e1cd265ec74d0f4932662ab857506421c4263ac6690f491616190801b18ea32f41618c990a0a106c01585370b0a38ac6654c998586141401582950132332464c4ccb87721c9c7f34cc98b0a09e408e4cbd8036141401582d501320a540568c9981e2324e1f38c5c98e716446494bf98aae1c4200dc01b18e52dc617b8bf9225113be71a869316e61b245b8401b813213bc059801b197a06fc2fc85a319920b54106805f1931332617682ab0042057a65ec01b09d613bc0c7818b016632f466482d4997b026465e4cc999920c7c8f54cc98052039c1554cbd841a08e464c401b816613ac277809903220a647c281bd0bf204cc39983b9197a006c0af4cbd807224a402f82d498e731cc64a4cb388f2195a657c43b21a132b618e82d4993b12f48604c998556039c01c4c978af6179c3074a219e262882229c4530c95325684785f89927050c7904c9180c614da646c143124d0916122864a98e731d4275809918f231cc27580990ee231ec17c8581055618540148c8b83b203c2641c14306ad31f611d864a918b013c462421384260bd41554c7b8ee21dbc3a8885e98f3036c06c82ab0066065a63bc68510bd31d61d98c5c98e70bdc8d581e1004e03c2637c2f90ee131a65768e3515e11c7638e8352875b1a5438d861d075a2af2631c6950c3a2c3262ec7670e421dba62dc43b1189316608092468fd3018c3f4456181ee158205fc1cf017d012e0e7804a98ab04b48cb40678206019a20bc0f7082d314e0809256986703e489e4c03811647ca4b0c4391bb1254e07e81ea92a314fc304494583aa344a3c1c1010f0511de35b84769283011c649493983a2451249ac0fb1e6124be08d918892530bc48d44925808a33a223dc0fb08f5248608291429233150c89f490980de43ea481c03d21b11c2629d870888e7043423942c5808a0b1247fc1db02e123f609a924e91f30e5c7b6436f821e0dba424c0f5109123ce19d83b691b31acc6df48bd8d46420a3f3c2f50fcd21f67f18fdd093e34ca439c6bd0d621aec439887d01ba02ec05c88af0046140a43ec6bd0d621aec439850109fe22bc01180bc90e711ac46780b881130224358887d0d66254c43986b7117a089446c48f180b6092246cc08b011e0aec45e48d58a0213fc2cd88d388361702468c50109fe00dc21389490551233e0108023054e03bc27f48cd8ed61dc439583b30bf123263298776918f1c642f948b9832217ea457c19110f317e439983bc88d7036c06e82a7006e13fa044c87d10e6022c047808912c222bc35c846b12a10226439887d10f2024404786730112228630f869490f321e445c85070d8a024404786950c3e228245cc6c10d7a39bc4a948af92c21af445c488f844a18f2444c72d076d21f643988790122022c43e860f0aba145243ec87d118e22bc46488890d66223a464c8790122022c21e8516915f022c04789350d6e1acc457846b125d231e2e988790122022c2f185e5110e246474b8908916f178c30748ad83fa1852454c1910fa921f6048808f0d2636dc3638e8d011121e6048808b011e21f435986c10d721afc492892911521a4c6db86950d8e022438d87510eda0ae41e0830711f2475c43c487d90fa022c04789210d861aec35a88b712a6254415c830712060234048808f0d2636dc34a86c701121c6c3a8876d075a0f54479487d9fa222b435b86c310f922b645486b5115922d61a08384915b39bc45c487d9cde249243cc3d511e121ce43c8091011621cc463887d110e2362450c6710111221e2b2851490e719fc469887311921ad444348738122022c28a867f11a622b4048808b10e6232428b842d087a2284466487390e621f446c86f30122023c35a869311a922b6468808d012217cc2ca88ce90f3232435f86b510f122862f18ffe910f39bc46a487390e6236443ec6b10d7221e646a8e6f11a521ce43988d510f20224737867111a521e643988d5012236da439c08b011e1adc15c88a090db0f649054869a20e01f2432c33b0771121e206848690c3043c05d485f8aae0be435286ee8eef322c3bb485b841230ca42cc43d123d21561de82bf2191214e611843d1805158e01e85628ff7135492147e1840a0b9c12747d7821231ea3eac59b0bf11ebe31880388eff3fc479b8ff48e13103c28484e28c47197c24845d1822a45022b3c21320f5158e07a8fae8abf0e041f644b18d6a18cc27886a68417082c12f4477853a0b3a239c2c100ba02d2116c05709a2021a092c3330e3d03963299248809f013c09280e5093208b4252807309463b6424f8ec724ce31dc3b3422d80e601c424c8c5519da128424e8ceb10fa3392033c1a708e5013e09280e5009e12642588067093e11dc01f860d00e603a406b87671906499c7498ec91b4a03f40e5870923e208b223bc0731a0a31ca033c4b100e601c4092806701ca31543b3860d00e601c4677856719b601d466f8c550932499c62984768963174c0398071024a019c07284990056006c258855f0ec209f467085630c86119429686c304ee329c66e82b52501158e092849901ca318c258455f8932039409284b100ce013c01f84a30ec201cc03a8ea51a0a) (q (ReplayFast.packedGroup 6 0xc5e50a88af050a318a0d7ca5914b906b635d8cf10d7a02643b888890aae1b8423580f0813b1d3444e8cbd0ed613fc51d84270bf20ec439a4089833e0a4463986bb0d7221cc04486bd09ba02740a181af035a328c59741af828631cc493897e813b1b7435d86b9035e027442c8ae315c10ae61ea8888813b0e8404e8b08835f1b7435c86bd035e342452e41af8d7a1b7452c41ad813e050c63d84dd035a05e428a81af0bf221e40e28105084e0a142b388cf09fe228415c82bb02c214e48e58d88852319ec491829118e60c5c5b781ab0d8e1b7426e8a0e9487064c1f38a418bf2287e395876e941f43fc6da8c1692470a440d586c70dba13745788db515dd0a4633d8b7318e60c5c1488923142e283c5218ced143d248e0d586c716e6137436e90ff1b6a2902148c291161e13744918c730d06050c5338cd6924706ac3638c731e4e43fc0a18923124e2d12587c6dd1a0e2c3c34190ef1625341e36e84dd1a0e1d5c684c74d0ed61b1c87f8b089a0f160430785d318e61b743ae8b0d1cb61a1456d4d0387f2340c15e4d05878243a2681c1a706ad33de195840299df08946414c3d8b021852491c143124530660a18cda9247248c2c08f3c95db07941fc4a338e9a1daa148c3170cf60a446398a3315da2dbe5488b3519da3062576cc7309ba29a45768b33a1fe1b1c3b5874d166e33b454a4aed8dba137460b8d03183929a636e8a6921fe1b1c3b5873f0eb529a660b8a09166528ce33d829118e61b7426e8af115da2bbc5598a0919fe2bd2504c7490eb50a4618b8a690dba0a445b78a091466283c5248a43087a089477c4a0989ba31cc53486dd187a1b7467b8c7d19de282267bca411a06291a61eca1d18fa33dc5044a1d9482287430f8749066604943ac85a906a52dbe5348a13142e31f450a4a69915e31d4468429198e60c5c682829114ce050c26e8c3d16de249c4ac8a68987b1a0c6244a67828630f44914291862e341463984dd0522050c5338c7d21fe1b1c3b5874d124e2cc2533c143165e299c04f8517086e249c5a286811649299e4938a668523050c49382911946248c2eb8b389a0b137451086dd0742137404e86dd15c231f4584cb09161a340e30f8d018e9a1dac363868e95c32b9c5708cff8e9a2c06580876a813b2b8c04e90ef16112b8e8778ae294b343bc52c4cfd844a3b8a67bca2f19df286c676c225091d216621e8e350a2e0acc42c4b6f8d063012530c4271dbd0a465338c7d14c1027671a843d21fe0b9428b8859013e0274103829121a92c2e2ab80f0916b1d5445a4ae58e5617e2510ca5b16162b944acc43d013e145a18bcb6f16e6288418b888907ce256255bc301059d256604c8c7509fe00ac07883270b162564168475d8eba43ac55b4cdf8a9e183a18bc0db01de0c5c27f82d1004602da64cc43d02861c7264ac10f016d31f630e88c2944319ec5104bf98a9e2fe263dc5a3032a17e2597c927165d30be2a784fe94430a145b984dd18e63c9c36e8a21185e38d463d8c2521de307a63dce3518f6293c6468b4698f738d436e8c3d1c6a248c8778c98985f1b745108c7b185e306263dcc7b1142305a63dc8a1148232345a14a219442318e6318e3521de2c3a639c3e318d31d4c3b74c6396162284584471d8e3a16c262ec43d1fb130f62e985d70bb6183c2c38bce985f31246178c73148530e62c88c1b887a16b25bbc4210aaa13fa5b9c19119292dbe00d88af01ad2dae20d8c7c911322243b740d79926035a5b4c33316c7165438f4b018d8e43fa06bc01b01ae0ef4393876681af035c0cc803518ea1412525c3b703c2066206bc4eb003602646498c5d07ca0f5452580d70b022936100861494970c9c85480f0948b1c0c3b545378a0a153c29b48d3813200e40ac88d29137116c44d4a3f8f82184a489c04f0eba237a47bc04f122d161602788f6864b013c489401b80360c940598585147e291487881bf228e057c16a802105da0aaa522c033006a0aac0778504947f03ac0768cee947b05048614a2198c62c4a463c03321e115fe2bf80f081d300ac074471383ca0fd2349c5810c1d13be19082d4875b00d4011815e81d303a42824325803616141d68325144228f455f8213218e0a1426e8cf709de231c6348a3f0d261a5436487130eb6293251fca5121de292a463ca3f118e1a4c34a817d0d9218643898abd16ed28fe5808b7b16c6164c0a18f2116d513be71a8a3f118e1a4c34a86c90c322af4277817d148128fe60d8a4519f22dca51ecabf0426431c14284dd19ee28f45b48c3916de33b451f4c3999da30525b7c33502861a5430c871919bd2da66768b6e947b38d461e86930d2a1b2430c8abd1871288600d8585075a0c945108a3c96c316546064a2196c20a1451083c118f52d8667b828516022d845bc859302862da42d74c698ea218943364b698bae2da251ec01b0b0a28f41d64b6d8ba616ba580c17d230928f65b68a3d182615d60a190c2864b2afc3b882f7055600dc28280ed0aea0c942af4abf8aae0be467748c7918e1a521d6c01b0b0a33741d64abd8ea219b21d6c28509ba31a455f8e35075a2af4580817d14292afe55f8b03142e33e60be8dfa99ef1d3444e876b05ee155c677c2ab006e1412676ce2d0d2933a62eb85db179d33860ef81350331337e1aa85b1043e10b43254cdd8e721d9a665c3d518f5) (ReplayFast.packedGroup 6 0x385c0784e3f8e6638fa59ace3f0b812bc682983f292bb0f545b7876d03122572548caf1166a33b454847af844a247a317c62f0f5d38d622585c08e370d5c1a881410e3639542e04d7f82aa35fa59cc231047a00e2586d0c903620d8200dc6bb0035257636f8b0c8df71d0c3a28b38844f38d430e86910a8e396c183907912ba392c37d822701f624d421e8ea9a33215a274ac2851d2a1a42598cae719da2cc2752c8190f213a861428e189d3b3b8c37b82af1c313a666228a0117f93a5e0a8823d06c93a5636387729d2730e45fe4e8fa2c6264a586c6e1065a2c340784e8b887a10ec5db4e87850a0ada742c7a31062181270fce1f21fd2fe60198bf89d030e6c3b14e7f8132474273dc33323b539de199874b23fd39be1db8e698782458a732c21f06bd387e26e8307057a026c83c891f0d1a10b470f86f89cab10b431f4e518c3a1c7a726c7610505392635d8f269c8b1b2470c4e3f9136112c5da4e27844a38961a8871b0c7928c61839163078228c48714e1f8aba14c26dac347075e36d270dc2f921c5386630e86909c2f13ac2fd4e078aae2984282457f8ae215fa6fac0370b4937c61f290e305f223ca6f1c8cd0b593756568822514f12b5e5948a8119da2b5a680c43b1955145626f8e350a2a34026e9c7371b9b1a0c6e3c6c50ecd370e2ca91da9b7f282c1de8033006e169410d4db5a1c60be41534da782822db26d2c05902bd2e762c88b9c9aff10c41b04d75860e1be41f986c70782438a6b7c3c1050a23ca48ac04f1229359e2a785009acb1eac4074d0189be421c38c8d009a931b1c5194d2f89be36da68cc6c914412b861f18ae096df0f545b74d13886e4342450c56520fd027630f88a10e3e0a1404e4d0b9b422c7a684c1bb037e042c05c4d078b26421a681c021006e118a678c6bf004602c422e8536804b0ee41dd8025068e324a43ac04f10e9009604a802518c5335e5da83b69927324c60b402f812a00bc5054cd39d723e8c6a98ff720360b9c1b691c299973ae47d18d531fee3d0464d901a8afb42340bb80eb21c1006e00d857c997b155c5194ca38c3e1b243484ab58e8a1d0c55a4c9381ce0a9a63ac40504de101a631c3b90776025c5da4c3b812a025c1dd4c17976a00e45fcc18d14152836527818d149e28340c481708a33159428c4bb5868e0d2401c4b6f87760ee404b872d16dd2dce1ea84048a6f14dc29a4b7185da0a9a5b7c3d521c20eec5b4c2f90ed928361a083e30ea628341c548bd876e22f439a4b3f87aa1dba599c459165f106c27f4b0fa06e409c2868df0961b07e42034b098ba6170a571c179210d2b863a78341153f0edc1dc8567031206347764a69878207941fb4a67860e340a52cc179149f0d041f183b8949b0d041f183b6949316ac3af4a318d8e1bda37cc3070df1288618386f6943b089481a4a1b8836140a15ccccb0571285e54f8c3b19da2cfa50ac7430eb528460d881989247016405a4193843e0af2074c01b0e76064c07448a9a0ca41bc24f8d7a835b16543a58cd28327006c39d859b0bf2064c0d6801b0e76166c2fc819318f622a4500892281d303a41488615141214042818037006a008c213841b11a617040d887670d7a282c39687a4941f18c439a4a0d8ace0eda505c3bd07720bdc1534a098d7616620d6c1ad0ecd25662cd85bd1f7a106c0308464835b0f540d64923924613fc01b802b0046234a491c0dd0a9e293243cc34107be0eda35cc21f1dc50c5e35e85988113166c031805f0b81006e341801b01121b74639831681131a0c04441ab8b2a2a2a044c67b0d72006c04486dd10f213740d586c7141d21e663985010f4a1cfc3ad8c15183a2cdc608861d16d11d762ca8c108d73006c57a86dd21de2bba00dc68301121ae435d801b052221e235cc75d011214043d2872d0e7e1ae4281803701de0a9c26e83bd02f21d6c6fd8c428ebb1a0c33d808905221d7435d801b10f3185449188788ebb022414885010a0603bc01b8959054e1d7245ac5930b2230aa3aec7a50e7e1cb426e875d0c1e0ef42e9817911691d763d2872d18e61b7426e860f077a174c0bc8dfb0eba2c1a4acc0890d731ae428041ab8d7606aa491c6bb18e9006e35d808901d2026400d8c9318ea0c9a45ac7591bf622d235cc6bd0d71234621e8caa919b10f421d8bb48523153c14848b5954233f461f487981d202642828d730046042c3b38efd016a1c9c1de83b903ea2dc242cc06308cd1ae61908bf88a2b05e414283bc81af097445a401b81ae006c6d7446b864236ba148c5810a0106be21e85b0813b0cc41de408989ba0a443b286bd0d721aec04486dd18e602740d78317983e2cd45048c24835f1b740d78a69166630720d7caef1566282457a408985221aec35c86bd0eca137436e809d10e602240d78317149e43bc524431794ce30146248959155906be5108a1681130a4435e86bb10e61d9404e8089035e0c5c35d86b909ba11ac5238859146911ae63986dd0d7633c404c84dd08d6216428a4873915e23442ab88cc8a2b28c45048a1a88d731cc36e86b908d6287218bc6dd0d7a137418b8a11155622bc14288a0862f33c404c83170dba1af426e8e3521de0a144578a0c862f1ae435e846b141506be3b286bb013a1b7435c86bd09ba0c5c0d7446b948622bc48888cc862f0c5c573885916190c5e18b885915c5)))) (q (q (ReplayFast.packedGroup 6 0x395430a490186a2006a46dc4df17f50d4619d8d7e863707f418d87270e5a0d443b3431b90de07f41ea88db076e101c390831b12ba23ae01482a6879f0f3c77948db83fa0f542038f031159232e1cb893e917f1d4c1f18a9e80371d7c00d48bd96720d7a113c227060e2bc228ac593173910a621e842886a30f5420387010ed9006e00d851506a122c63b3852b0c290aee54a82bb15e90d461a0833b06621ccc4a488b106a208944c948b1960e2c4c57f8ab90eba18748ed45158a2a374a447c1f500551ae600e815f1115145628a834106761a1c548888f11621ae450b48b19e4e0cc439981910bfa1494914488f86820cec44746b98b261ae2447cafb0b221ae228ac88f06820cec198873312921a1c28a88b1117a164c30e8cab087629e473d8a5e917b396c52948b199fa164c30e8d0115a2476c55845158a2a33f472d8ad2911f1c9c500834106760cc4458861d111e2a4c5458a630e961a1c33b8a77151e22ce3648cb2911f1874459888f15d2370c55948b38c3a223c57548b18e662522451d1990ad9227e8658f788d7316b421d8ad68d0330d461c8c048ceb15ec2f445f3860e2bb228ace5b14f5027639b874d0d720f9404e873483130f9c0c483b8885310ec5dc40e7887a039a202c3e50dc21db215dcced166d06ae81a8ba4813b062439b8873005e10a420286870c6e00842338ece8037006c43981ab0e421d343b386c505761d743a687510e7e17cc04e88d1195610ec3428bb8813b2fdc61184df210e05e404e42bb8e9a1c845508c15187230aa0d5c01b03560aec28a8a9511a22a2228ac1ab00360aec3ae85f30c3a14541a6867511a22cc452683e31d2919d63ae8c1117ee39ec8438a59166d17ce6128c1b180914560d5801b057621cc017851511a22b9c495873d0ece36fc3628189005514563ae8af517ee1cf45718dbe857721cc39b8dbf031200bc15d85150b262d8228acf270d8a1a046f1893300550aee15d85930b2a14545f842bb9e4e1b1434088730e6e36fc0c48179005e0aec2d6890700550aee0159087123906ae00d88731ba630547498c2a81cf10ec5d7402b92221daa00dc873005e141c00d802b0e421d34550875d01ce07f45b783d5080e06241db82ed054e00a4092ce551159039e3a687530e7e039c5568a6b0c3a0492073c8730e9a141c3908aa10ea600bc11280e702f206242f984dd035610b41088ead19da23aa108c3e518de0eda0d5c5ad123e3092073c74d0e4228043a8802f0772282c1e083e507ce00a445e402b967e006c01580e713261d744398bf9005e08940d58179031217cc26e876f0ed60f9436382110eca0aec2bd88f71ca90aee30a81b30a6508460c48a011d621cd430c863f085a3ab44b189051c3e259a0d5c873005e0ee450583bd21b636fc1f283e700520a1489487651caa0aec04d876b0aae14ca073c87317f200bc39b8ae11b7e3ac439a8619111e06ac07388b11cf6228a073c737005e2fe44398dbf1d621cd430c81890d720f9444781ab0852101431b802101cd06ae2c981aa81cf05e42f984dd192e119c756402b803621cc4fa887317f200bc39b8ae11b7e3ac439a8619142e33f45328a8d1cee2a5a00dc0e7042200ac59f801a80571c843a6875114022c4c52e8b111c2e2c5200dc0e7042200bc0158af514ba236c3ae8acb195616bc216843b02822b6c00d8b15060e19d40bc81891bf6137475683e50edd19d61dc8a69037500ae4398bf9005e1cdc6df817903123ac435c83e50056296c52a889f1c9619d46fd402b8e6e00bc5fc88731b7e3ac435c83e507821cd40c481791c9200ac4598afd15e6165465585f30ceb10b426e8eac805700a401588cb0c6e19d462d8caa916700bc20291631592385c5634405831239541fcc76b0c2a1bac7874211842207f41ea83970809084639e8a0104221d343a883f912c622fc4b38e1712b50fe6480818902f21d443a6873d140200bc1fc8a95155a2abc55586c91c9637ec21684dd1d5a0f9475083b687f324040c4802f0ea21d3439e8a01122a0edc14283f918a236cc70c43f991660c1c1fc81e50ee2185417c8b1a8ebb164c3ae49158ea21d3439e8a0107820f9445ec8bd1caa3c32480c7510e9a1cf4500802f21920ee4505836507820f941f380290282395430a81e5117a47bc54a48bd87ea22cc5d442118e7a28044398bf9005e36fc75885850d720f041088905117e41cc1f942118e7a00bc5fc88731b7e3ac435c83e51d2e1cd40c48e550852305c1088ec906c910a620e84291d5922ce5d38e171749161639e8735140237c4765802900560a9c31b83b7078219d40278915114e458c2c240e790e62fe401780e7160e2bdc57587371c921d342c88b051b7e3ac44598a57158a0c1c6ba85ad07f2157421d81e50c2e179c56940e78a0e21cc5fc802f0e7a2a846df80e71d6222ce1ea86b9917a1db2073c8730e7a280435c802901ce22cc480894b054e39ba550c74d0ea2310c74c8aa11882385e3648e9c8d7321cc39e8a011c2e3b2c6218c15185616442d781410d720d92765c189005e37c476590189d9f3ab465e85049d973954764c1b10c293ac60c4872b0b4a00ac20e84271d5a2da61f28b69076d3ab672a85310366185272ac5830ae603c270bc73d077236fc1e0874d22ce2e82439c02f03220ee45058a4311720f94014887321b6) (q (ReplayFast.packedGroup 6 0x19a36ac6b10da9210e0598842957f1a9455f4ae98d7e3d4a4a0c0f912812b9e35a8e14925f12f4497492581ee2492571c12d11fd08a607a822895c301b49304ad780d644aa23ec53b08f92b2e170922c9593071c47b484f8952010c03e47df8fbe1e2c7e080072409001662984a32176213c00a8005190d2b1e0468cc4862b0c8c18a80f0958b0184866815a95731d343b582ff11392a7e2ae8a9e9567014c0434ab18bc6184a557c7510dda1db2550cc610ee12a7e3b58a978d8e1bd2549c06108c52a4619f8360951b174c30b4a6b823245fa534c1ff14c50fde18383f694cb1b7c78f4a6387ba0f6c0784a5b8d521f9c3364a598126026429a4a57812a02642fe4a4d821202e250bd1170f0d28360fe81c0911f117c44749bb83c206f24b3c1d921e125960e081bd025e451a4b1c06102bd25761a290f0929707740dc49358072063463145db85160ada18dc31b0bae176c5c04901889e16742e046d58daa1aa2472cfc511ca3d72463c8c705491bfe04c8900831f063c37f493385da0a9248ec0491269244e10682a892170cec1b0490583c243c246dcc2b11b630d2480c41b007123de09081688c43151431048f585ee0aaa213c42709f923ae1c38667070923a67e68d2b093e3f3a46fc5cd198923766a09005093e402a46bc18b0bf1231601f807c91830e1c45dc1390e6922c635686db054922be0a68038914f0cf419f8038911f113c447489b80da317a447c155111d21367d28d551ff23aec4268f42911f375c1b2833d007121ce0aa83668b0b16144df4867816614ca3d7c13102661cd2380c12f0379012e104804a8dff168c2fc43d3853a22bc1e986b7053a02cc11d82d28d7345d43e543d3853a189c35b86ad0d52155c5b584fc87a30f441e946958d6e1d9a320cb0d06bd16164dc85d7137500be2d084fe804b00940fe83d523fa101a012c01b0ba600bc012435193c2175c4f6422786a22792017c341005e29341f1920b03120be445d40258036174c349801b044e00921a3c5db13b5089e2e982270afa0d1c4c485d913050d1e2c2834713d916162ec89cd19fa26522b1c02d0d7111464c385d713110d1e67e899a844f174c19d822702aa0d942e1821f064b10b432042278ba615f411383250bb6175c53c43259516176453b4227844e33a45e185d91819089e19d819f064a176c2eb8bd1044e2e02192c9c30bb2276a18dcb7f0bb22e4a15dc2bb0bb6175c5e442bb981217645de42178a3a1d9a04ec5d5133500960128993004a0c6c00d85d30d0e158c2c28987013a1ccc2de88671c7d009618d801b004a174c10b8f3d0af60d4415d4217813a1ccc10b85bd11ee10b471f89650f5e2372012c31b0036174c3438025064a2a444f685d513990c963438325013a1ccc2de888f1c7d009600d85d306361a1c1a38451004a0d246da861303ea1ae438083e511111146462804f19da237a1a3c5d3013a1ccc1a3889b0b7a33f422588c510d6305a04ec451118100963a6873710e6009404e8dbe8b0b26242ea89828637006c2e986130036174c18d83cf8e9a3a0218dc1e506350d464e885d513e10c6e4c9835106361cf419d802510e61d342c28dbe863726fc1b88a04804b21cc5fc802f0e563ac46df401b80361cec0128767063600940fe83cf0036009437f85e3114e244c4588694914f009400d873b0ece229c18d48bf9d8a33942518ec0914f229c458c72d167d229e37f85e30bca23dc34a431b86361b1237fc73b0ece07f430b85270b7a1ccc1ea88c08d2b21bc0fe89048afb15ec30740258ebe00922b1c04f114d00a61428028880b0ad42b142118de61e02014c4dd0d290096480801b0e761d9c1088025005215f4399872d068e16fc202876d054e1bfc46b83ba8afb1cec3b380291dba00bc5fc83b9076e22fc2be85670ede1cac2df85bd03620e7c30b8f03212a332a014c73b0ece00a439688b0805323a42df80290362184a014c3e707ca282c01489070c1d23a639d87670e5622c630786ff0ed50096108801b0e761d9c36288b111821ccc2df85bd1136112c293802511af06c430b48c1805e06241db88bb053e0be43b6872b0b7a226c2258c92917723ac38048b180361cec3b386c50422240422887330b7a149c307488f91ae23a467688ba88a30f9c1f283e3005e1c040148a0b116206c42e18451111d22c630b857b111f231402788df19da229a380ce550c1d0846458872d0ede22c439682110036178c2f288f707621c04445888f03751c0645883e7068e08443968405054e006c39d89010bca28341cf85e311ee1d9c1d081530b7609240cf86dd00561dac12f8093118223743808225121522c600d82110bca178c47b802f031223d40c4802f003608442f189010bca23dc1f289071162247430a492b8a12316248ec3e50bc6223c787872b0ea21da4074855b0b82245620c84929163178c2f288f703120f9448388b10c29242e7ab8f631b963d747b48209009230ca483c5790b16242a458c3e5005e223c0d8860d1e1e1d443b48a0b01d2156c01b84928423006c2f285e311ee1cec3b386c504221cb43b789150e662524396873b07ca0f9c1d890db120e22c40de49078c1a241c1fc876a922b1ccc4458b34920f16ec0db853087f3155c73f421180361cec3b386c50bca178c47b802f120a1834108909b07f21a22482c1890422) (ReplayFast.packedGroup 6 0x4dc45d4e499b2e34046ca449785b20abc72484970519403e2e6900ea09b14fc84e5047893203cc6cc8115206f46f46524ff39fe6363a131cd8f04c6361a814c68b05553f2e7e58d86a03701c408980f08393072416e8840a0330b6c1708d8d23da362a80bd15d1f8b14f429d85411b2a365c6cf8fb98cbe34027c2c4bd1e593c1621087ec936710748794815826a05c2355c20505b614f4037810701ba155c6ce8d9701221aac6c281cb1082208c40a849b045a364a40ac53d0ad208b48b546ab812214f40378ffd0d5620548a59101229a093c0ea81d106d236044d98d8286ff3ff40378d8d020e010403e878522320dfc6c482db040a3f541278d9f06d2155c6ce8d97238a07540e88fb91b010dfe7fe8d8d020e010403e878f10561e144068539202e19347e28d9f0aae36746cb8091173a17346c08f0511fa0dfc6c18d91039e3e1280bc539020e474c6cb85571b3e4056379856ea01f05dc6c0500d8a923672355c4130a862e7424286ab1b3e194c1368d888d5740347708d8103b61aaa770c5cd1b391aae088817111fa05d4770801f1b060da417982ff05f20bf42e88d8d1b22362c6c48d99020e0824355500d81da36742e285cd1b36360426c81712017007c85f5009820201f2802cd8d04f6363a7fec4a30942126c6528d9b0f7e364a7fcc2f90aae1a9442f84ff006e3514153437986f2363a1bac3751b1d005e03687a721fa208400b84e88d9b0ebc06e82f7057e2154197868b0dce1bc43668d9e9c23023c7084fe59b163f8e83a8d829fbb3f547e64fdb802e03927eac10705d2128c4644de38a36378a7e8c2db00da43f48c390f90406082441d82ad1b161b3c8358b410d160ebc5054fcd994a3f2e13a8d8e80f7000c007807a9f8f47846c04fc59b1a0b7c08384a311923f0e6c48fbf84d6363a7ddc1c302e93ee68468d829f6b03946ca4faf8502363a7d4c65d24293e5e25b86229f2b1e940784d799af2358425190629af3126c24f8d789f170cdc8eb41e981fa07a24bec98712d2050c4be4f8585ba305a665c101238e332a429c853188d3e0e03184689eff03d48cf4f7b80c20582665c50919953dce08084ad238e15ba7b8d1990ad53dbe00a84829ecb0ef40f083b69ebf3d3c39a4f5d8276065a4b9c115156517564b689710baa25ca7acc1551115390e35f845914b138ce2f18f729b77178c2df4d2785660ac4721487b9ea221ea070cdbb1c65037e07080df08020fb268bcd170d1a349a7a9c5bb08cd3d4604b80951f2d242648491f512713d3e01b8035069504a622c812915d1283e3a88a0e98c7318c14c8cd698c700e40ca8c629e9b13ac2fb4f49812e026412842458d82117c122462b853a11dc169810d016d08ce315823315d13d1611b82ce9e8719e43e24f41822245e279fd1c106213cf6406882c9e6b38b431d4f3381023cc68fb8b9c9e5f147c087854f0b193cae0fe86129e4b09fc2044f21901a201278fc5291aed3c6612f82829e2f04044274f138a163162788c14314553c364d0822513f93c160bb803304bd2d860268b609dfb0e5c67b4ef987aa227277bc62d0dc61aa255bc3c320fa0fcc1428ab6949f0f8c1c5c341149e23f41c54af586022bd2779c7af00713bbe39d88c1870a0e1c0f188c102e138f61ec8e3c9ddb0f5420140d787c6035a473c6c711cd3b9601092449dbf03fc8dd4edd80b202f2436c6e310d93b6e3718a329db301a4035806f19cd3b4603480ff05b21e8a237c3f105ba11ba724ce49237529360288a4c9d9f016c7e446d58c5a1b52765c12f026617e2764c38f08213b1604b82f914d53b065a082a71216236412448c98a962322758c043081e14349378ead81ea01f2750c2f905553a6e2a884949d33298c3b74dc58c1e04643094db99b7206940d08dc49b7336e40d38ee49c67365471d81a31c651fd63e887f486ab0cd41aa4e978062119274ac03d01413a4e09381689d03049c0c24e7f84360a9273dc1e107661e2273bc5eb0c0d39be10d8b409c9347041864e3f85ba4442259c4b31e6d387e01e807c9c2b0364076858c9bc7153c5974dd3813e264a6e1c1971b6b007c6da4db1811e02346d84dbfa22e1f32404c207055e20226dac03508c936ce7ce836d202d35fe02b9095010e133c30b480b90161e6a6b9c6b71e4d3506029815e9a5705d43ee80d9003e021a680c5550842489a008c011002e43f2598c6b316611b4e2a686d299db490c1414ce989e617f266fccdf0bed0f461e888f323d6100a105c2fd0415339603192070491332e29d856a998b018c1244cb382aa439a228c4511325325e3028185222e20da649c6b51e4d321e33e86c498c308fc6294c5f89f617da62dc38d21cd314e1c6841095eb187457a863c9887018c37f4c358bda3bd2619c1d9012a04648994c2b83b2065a60dc1b50331305e03491ce8ff320ac3fc4c1192162d02606c03f0246068407e8c09830a285c03e4bf983aa171c47b4bd18a9249325d4c09705ea03c25cec5430826120a5c0c123038a06125b7c1cb12a52dae0ea8fbe96c3103424e8b358b5610fa598c6270d512c4e36b86a896231a6c3b34b0d81fe01f2583c62d15d52c16395894895ff13743534afd8d4a13fa57dcd1b0ca6353257bc5cd00092bd670c821f050a0b3a578c73b0e6a16dc1b24aeb8d6e3a6a148c5010d760a446b94067808a))) (q (ReplayFast.packedGroup 6 0x12c3e4c5f90a09012e036868b0d4a012c6c5477b9b3a1524335d0631b29124601a813702720de43c581351b06073c04680c9068a362403685470f4600b401380050a7203c46ce8c670a7e15246ca8601208e12422a3c027005a0014079889b01e2154c6cc4379826a360c0e783c1068a362409b80c9004e00b401980051b3e0de4079889b01e236642a8854f1b2a36746cb86530bda151c422881f0da624642bfc68b06ea362a2a3c89b1b3236742a78d970bda0314418860686f3367c2bf81351b06023406481cf068a362403685470f4e20848c3883b006a36741bc86531b2a34042498f851b2e12dc6cc85ed0e12364a1bcc0c90da61a2c1bc45478a96151c724457f8ea215fa1bcc1351b06073c1e083451b1201b409b80c900660de22bfc64d1b3e04d46c181cf07820d146c4806d027204dc064803318ce1cd4316837986ea362c10483a306f20a4c3468d971c2200d4013802d000a14e42a0854b09fe36646ca857f1e590de604680c9023e1fac8ab911f234a061c2a585470bd636548638d9686eb0ee4155434586f2099a15fc4e9074240a2133c00502e9032616b82bf1b3e00cc06482670cc2097a133c0c904ce363416e8374864f00d433542bfa0a603220b6c16d217a2e72068c4a320e5032606182d7023e00d400f8027005a00cc0028d8905d20b9c16d82e11b3e36446c68d8b0192406c65282bf07422ed41d98d8301a20a9c42a83271b0e1bbc6ce83450b4614146cb91bb142e24e21a2cc671f5103466ce8d8905c2362c1748d9f0d4a365c34582e71b220afc1d98d8307420b6c6c68005005a0b5c064901b194a009c4948d8501a2047c01a85ed12721f0c3e4916f104213a400484131b2a188c24c800c857f362416d8d8d000a00b416b80c9203632941738d91004e24a46c280f11e3a36641708d8b05d2367c06880c3006a00cc63382ab16820c8c1f683451a561b8c6ce813920c6360457b8d94819336241748d9f0aae365c2ac8d95082636741708d8b05b636341738d910196032416b811f00661b9c15382ab057e0e841d98d871b06081449c87c30ef601048394f1d85d2367c0028553203134ae3b486a30e6925460ea81d11b02360c09a87ff800a05c23f0c1cb2099120617485cd0ca63c720f1c5410a96151c6cc8d951b2e026442841c385e645fa006c0fd00f90016839800d090236640028d9501da12b42549066801b12046cc8fc50019004e26187c4801b12046cc81c3002636440f181e11b0244546ce800d1b36171c0b487bd107a2542006c00d194a00146ca84c301da036480240138902366444d87e1001a32940098d2b1b0a3efc6c4806d03860b9c3d187d10ffe07ba802d0c110d3008c04347ff87e24012009c4811b32226c0028d951f7e36240768091011a03246cb8d830842077c0f08d811b22367400985c72182130c6cd400d8902366444d8fbf1b12420c0468003001a360c0ef81e11b02364443487fea10734ac6c284811b32226c3f08fbf1b12070c8f182e705b646f43c587d107e607ba83bc82b0ad134ae2408d9911361f847df8d8903863ebc0ec81dd194a360c6c8808d05ce478a44dc10120e51f8632680051b2a1f8465284c5000a365407684948fc31f847df8d8905ce09346c8909d20ed1f8632680051b2a03b43f0879f1b251f86021908e800b12046cc80051b02076c6c281050a7a077c6c1808d03863efc6c4806d03c636441738841104636743f08ca5094615a428387a3106203b430385eb0bda365c60b923d0086364a3f0cfbf1b1201b42408d99000a36040ed8d85020a14f40ef8d83011a070c0f18d9105ce45348b9889b0fc20da4695506989361b6244dc4811b3214f40028d8103be360c04681c31f7e362403681db1b0a04140f18d9105ce1e8c4188d9d09b2366c2e28950800b3b8400247e19f7e362406c91790fc100162408d991136361429e8105000a41ca44dc4811b3214f47df8d891f5e07640ee8ca51b0636746c881010b9a446a3efc5490fbe36523f0c7e11b0d12068398fbf1b1201b40e184811b2207740f181e11b0a36046c191151b3a03f40469069113636543ef8d8f04fa3cdc6c68d9305b6010c89047df8a9a15146cf87df1b2d226e2408d9103c2360c04681dd1b0a03f46ce81e31b0244547df8d89038615242e681f1113642ec6c6878b237642da834c499099212f46c98d95008621a40f844818902413a3efc4210c4512062408d8103b6361407e81c307e207bc2408d8103b6361407e81df1b0602346ce8fbf1b120b9c03681c30f961f4442087df0a9219348418d9489033efc6c4836d05ce42bc8348d8501fa326c24090a8a16f09cc6c350af8f7644047df8d8906da070c94187e101fe42a66c382731b19427688391bca11f3efc6c4806d038644840468d8303be0784847421b84360aaa847cfc71b21420e2a28d011b2d41fe07f9072a0f7366c6de8d94a0d3076c0ec9068a0ef078c0f09069a0d236021bac3751b21121e2438d92a0e73ebc65246098b8a2f443048831102541c61358d88a0df12ec3e2505385be414a834d0a31b05099e1338d8ea0cf366c6de8d92a0cb040460b466b8cd6418e2ac9226a0bb078c0bb5055822e383a829c2691b19413e6c6825584fa363a009c1d300d60db4827914d22da45cc0098254a09f0034007925a9e3b09543dc8f1c9177) (q (ReplayFast.packedGroup 6 0x3efc6c48653225904f60078d950a963efc6c48653002e36040e6808d01920da489680bf801e365400b8d81023e009c016800501e6226c0788d990a9e36744a28d96801f04f400786651b11003e00b8d8104c600d401680171b0202fc1b68d91019204f432681e31f5e329417a8369000a363c0078d8d07f60fb44288d99113601ac7088d8b20ea360c04690fd23c6461c10284991076361c36690c0801f3ebc65281e3027a1934064803520fe003c2ac90c1093201ec8f1400f819241fc0f1813d0c9a38446c580171b0202fc1b68d9106d2367c15f8fd1001e02341f78fe2857f367c01a86f3057d003e83f8fd10622003c69a87f285eb0bc417b8d8d1b1641fc70841e383c60bbe7e28d9883c700d429c8c9c830f36448948d8a827b00d491380171b02032408f85390aaa15446ce8d971b320754048889b221a15446cc889b002e360403585391b3a075406485551b2e02444208785006a171c2498d9b096a130c6c9884f194902fe00b8d810192047c01a80bf0a7215542a88d9d1b2e36640ea8091113645b42e38d9b027a1304249413d817e367400b8d810a7207542a88d99113603242aa8d97012201ac8c391010c9a19941298d88817f00d48608499027a42ec3c58faf194a0bd46c480bf1b1a41fc8de40bf800a02fc17781e3030d0bd67d78ca5027a42ec3c587bb2202126406482f5065a363406280be865b1264064816782ce01f217acb0d02cf001c127413d85ea005c6c0811f02cd02fe00b8d8100d6032401a813d05de0bc41768d891b22362c0e9808f017e453444d8c9d1b310c9e3dc885a827b005c6c080c9023e00d4013802d000a319c078901b01e6045c6528d85038e059c56b90bb011a000c3c58d8300fa04ec09e849921710bd600b82679b02098e0ea8d9c830f0c9c6cf40bfa2e647a442d4017806a02fc6cf82f50cd6005c05f8d9f05fa36240c382f91b1642c41b48266830f005c05f8d9f05fa362403681351b060bfc6c882f91b160e8c10482f31b1a41fc19680ef011a032408f80350fb645cc8ab9117229a0a4c0c385430d16098a17ac017017e367c17e8d8905f2362c10482f31b1a41fc17f8d9101de04d46c18139026e0324633864d0c0236543bd91a7240902fe00b80bf1b1a0bb41778d8b1b120bd43ed83450c9a454a1a2c2f50fb6005c05f8d8d05de36241768d8b04123ed400b80ef006a489a17ac1351b06005c05f8d8d05e236441768d8b07460bbc6c48209065a03bc064811f006a455c88b8293030e1a2c34682638bd614146cb40bf817e36541a28d89002e03bc01a825b244d02fe1a28d891f5e329403481351b06005c17d8d9105ea362c1d1907f01b6047c002854b017e067c13183ef07e208046c24263a0fe20241314375a0fe194c8e58fca868b00d41a285410a9636647c28d94868b41fc839832d026a360c04680c9002e03bc01a8005068a3654329912d06d205d21a2d2272182193424c91e2865b04d4025c4911b05005e09c8137006a319c02580171b2a196c91342bf9f0a36620e7cd970c9a340200bc1cf1b3e00b40138005009603c407980171b220d146c481351b060324329854b065a36140e282be865b03cc7d7915d1ffa232465242bf811a44b41b491e6839f00b40138005009603c407980171b220d146c4806d026a360c0468139026e032408f80350066319c3b487351b3a07440e78d970a8a47142f687a3230e1e9c3f7911f2202208449c83a1057e0aac6c58e11216219341b486ef07da1bc41f7832d0622363215fc68b0c5a1faa0e7c6a10f91012e1a28d8906ea012c6c582090a72005c6c8806d026a360c04681390192047c00283791b2a15542ac8d9d0bfe365c6cf81d10bda379434691870f4e0afc3c28ed719ea440441090b1039e23e48fd8b0286f312146cc83451b120dd40258d8b041214e403681351b060234064811f06f2367c2ab8d9d1b2e074406887a3229a43f488f914b0c9e195449c8b9d074a172a1bcc539026a360c0648378892307446ce448586ea012c6c5853901ba005c6c883451b1204d46c180c9005a15440418d951b3e0de66ce865303a238421bacfaf194a03fc827404b802e36440258d8f06ee3eea025c539068a362403681351b060234064801f0f46461c8a687a7223e44048a588210096367c1bc85550a9e36546cc86531fb614e406e848510960dd21bcc1351b0602340648539068a362403687a3223e1e9c410804b023e00cc6cb82bf05560e8449c8d9c86eb329424c8086857f365c29c808d019201b43d38821229a45bc34588d9039e17b46ce41cf8a7200d400f84e909ce104c20785071b2a364c2328499097240da025c539023e00cc2ac85571b2a36746cb85ed1272104c15f4017868a362403681351b06023409b80c9023e00cc1e081cf06f2151c248911f002e14e42ac85570f4e36546ce8d97104217b449c8413074615fc27440178922447c1bc8547026a360c0e783c1068a36240468139026e03240198c67009619343008d950ef6362c1ba868b0d4a36746cb85490bda005a3bdc1cf0192047c01a8209074638448a981870a861f6c2f58d9722ae1414345829280970de42a381351b06023406481cf068a36240368035026e04e43bd87a71042124488f83c1023e00cc6ce804b1b2e17b449c83a31b160dd434587eb89d2104c335404b9b06) (ReplayFast.packedGroup 6 0x125c6c59205017e3604039907515c207346c1407b80ee361c7d78ca5008200440798fc080ef09dc6c74073817e360400880f31f5e3294047808d018e362c6c1822b2211012e00b80bf1b0200440798faf194a045c6c281c72212363c1b483fb0096023c0468fe4809702fc6c08011022e36140e3811b1b3203cc06e8faf194a01a442091210f0a010c8de92411b26128c83d4017817e364400880f31f5e32947df81c31b11004603980111b32098c0258d95209e3efc6c482db1f5e329483f80171b26010c2548c1700f602440e7401784c6012c6ca904f1f7e362416d8faf194a41fc0348419002e45340488d9700ee193403d80e589321f1203bc04b1b2a02446cb85550f3d005e0258d95002e430400b80111b32098c0258d95209e3efc6c4907f0ab215546cf8d970de60244249864d01ca3f446c840179f5e3294827849904a900460088375009636541bc83451b2e367c0258d950aa2001403b8375030e074c8948d8b0d1a3efc6c4820904c6413c16d800722a61f6c3f191571036200c14986cf07421bc42c6850709ce17ac0c08016830f0d146cb8091009636542a8826300ee413c7df8d8905b641fc002837f1c2203940c3437f809636541ba83798c9a3a6a072c263209e3efc6c482db20fe001c00280e52259074e0e98d9086eb012c25e8d94868b012c196cd9504cf12f43e242639b3a413c7df8d8905b641fc7d78ca5017e070c6c8804b1b2a01dc002853f0a9a15146cc8d9f1b2e0bfc89a41e38976034632f91948097012c039c007000a05c4133404b800e00140b8804b1b3201cc0088d9e80e7413c7df8d891b020b6c83f854b1dc2078a025c46d209e3efc6c482db1f5e329483f80051faa0344251853d1b3e1ddc326804b1b16025c17c80f100e6360413183450122215c63b8d9680973efc6c48faf194a413c7ea8d9f08da03441968d9105fe0dd41318d8118e2025402543759f7e3624047853d1f5e3294251904f05b641fc1a2c06910821e148de432d9f7e3624104808f0a7a3ebc652904f05b641fc0348007000a074c8a69173049e03961b680e483a7001c00281d301c90c9e02184a919950bd626482bf8a36163213dc4a32011059e29e849b130103466ca8d8901a2361c13d8d9f1faa41ca068c2db00de226c29c8007000a3f746cf85571b2e3674048841301a225448c38841229a44043c2914b0906403c1b481671f9909ee16d83010aae365c6ce80d10122226c29c80ef000a1aac652804106fe305c0e58d8484ab41fc75141c39b02074c7e341958c4e192a0c6c65f0f3e188c3778689084a1acc32540e582e23602008cd8f20e209546c68d8f050209dc6528d8700820b6c0728d85000e367400881cb017e360464d91230b9e3644047808d033e362c09ed1ab1b0503963068d9b023241fc3818553027a06546c5878522ea06346c482fd01c906567d78ca50aa646f425584a51b26365432f879e831b001c002911922a642c43268369245e36041b68d9105fe0ff4377868b159504f67d78ca502321c0c2a98005012e0be47628e0f00ee013c6c08d950c1a366c2e491bd23ee2e746cb885f0d4a19346f1848681cb001403a8661175209943778d8b1b0e1a2c84b40c988323e5a05fc0070ffd009e35b82d4802f43c46c140118a92365425e87de801f046c0e14007801e36548068d9d1f86001c6c281951b1a003c6ca80271b3e194c00b8d810192363c00880fd04f500460ea85cd0021001e0ca8d8d001e36540138d9f0ca6039400b8d81000a001c09e80bf06d20db47f98d9081cb003c6ca80171b02047c17682f11b1636441b6832716d5001e0138d9f032a36340038d83001e365400b8d81023e0e840c680e505e236441b683cd0ffa2daa072c1951b1a045c0078d95004e367c32980171b02001409e80bf06da36446c783fb0401009e0ca8d8d05e6009c0038d83006a00cc04780911b1603946cb4027832a36341798547004d09ee13d8ca484df1a9475041e38ca600420cad07f027b005c6c081d5001e36542e680071b06032401a80330022194c6cf8027011e02446c58d9705f203962ab86a5055606542824027802e360406481d5001e36542e6811f221900466fb80110915001e07280071b3e005c6c0808d001e36540648027005a00141798547027a03c408d8d990a7a237c6ce413d800e367c00b8d81039a02340078d9500d6032429c85570aa61e9c6cb8d9d1b32205c0f140e5800e367c00b8d81039a02340078d9500d603246c6907f01ca1e9c40b813d0aae154c6cb8d9d1b32078e20985cd01a2120a09ecd8d20fe005c6c081cd0192023403580e50f4e20f46ce800f1b2a005c6c085cd000e367c0e6803518ce182c2f585ed1b2e3bc428240e5801e40346ca40079f7e362400b8d81039a003c6ca80c90ca6152c00380e51b1a41fc0f1836d05ea3642072c007001e36547df8d89002e360417682f11b163644104836d09023672003c00f1b2a3efc6c48653002e360408f8027005a001409e800701e6226c83f80bf01e236646c6836d0a9e36446c78d9d1b2e0fec9068908800f003c6ca854b1f7e362400b8d81039a023403580c9230e44041378d8d06ea03946528007224109be00b8d811f7e36246c7800f1b2a152c0e680c9011a01ac8c391010ca609bc9258d8683c7003c6ca854b002e36040e680c9011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c7d848b38c3e22ca762c5e31e55232617488c88487090c16a4ec38d6a480a75fc89506c9243e0aa890e9d5b1adc3544c9d8676327274bc1550b81256e29e8482922f09dc7c3490f9dd2225639985c091031b042cc4875846e3ba2027c04f10ea245c48788811129245e43a86870cf222044ad48958cee19e448b4875a1de225434388749d2b02cc1304e938d823c9a745c0c100f9220650a88809c93072c0f54e3d89a61852708c72d061537de0aa8de58b821ccc1b04d439a763e346a14dcb8d7a480a55ec62d0dc62af26d8c733114a0a8c1de4da98b361f926cfc735076a39fa6cec6e31d19366e5f091d714f9366635386ad05f239fa6cbc2f70e4d36561e0876e99471b2465186f49b270f8c19648498a162122645c095191536466c88ded020e37826c8c0f901f63fd26c7c09f000936361578dca9b17106425c80dd218112262a5848882db17340b64d898a76142c2b491990149361e047808b012237726c2c5e30b852e5684085c08b2b16545ca44438b56013422148a58b46168401c46ab914a1aac6d4850f1da5360e2a090149b03045c1ff832e9af31dbc30987ff0c1d35ae2eb90ea95d705fc2ab8aea9abf036406d855f0ee1357635b863505361aa26adc07d127200fc0024d59853a489269ac5d713c52bf62ab8afc9a4f252c6ac87b699eb02347b04ccb8b8e2112663c1e107623d72652c0ff00d20b7c2a5912097ff2ecc5f9843b17fd232607a88c8994714243474c9d87aa0eda64dc0e910b901c603880531de5325602b846898ef13642f44c67934a26ac2eb89a698ab166c2d1815a9837349c0024c0d807e03f47e04bf5811e0b648a64bd1880629a42044ba98e6616742cf8b391dd12e062ab923c96d70fa45574b1382fa2b2a586c6e319412c2e00e8e969607155c27e4af783ba0c2a3fac09305991b963728ca08473018c32391b8845f08bc11c8038861b040c18687f503dd2b866e282010c252b5e4f2897b02862682565c3c32471285e0f0830a85cf09a410982cc85c70b9c1718f8e942328ec2fb47278e5a1c9c399821a93cf04dc82e4851838a21423f5c62d0fd51ffe08c87fe9303071460645478086151a17ac54f05e925ce0478ed092bb03fc8de49318d7e24c2012c6390049006e31c801a92a3150c66343cd8e460f324a5c53d20d125163619202802f046c00b4393872638f249cc03d1d5924662e28bd091bf06845c048c78d622c4a21ac1b7086922c626a897288b706c422d489b811636c20cec1df0339219e0878f1e90b71ac4458447d8a7211f2320c33b0c810d1e00f8c54844f0d1c11348578f8a3cdc2994855821635da238c10b08e1214607b8ebe909f05640ae80611ffd21160e68e9290770ac474a482f80ba106c2918464857f153c15f482183c244a2104c2091af21294250849d1abd082610488210956129c6b44821a0ae12b46ad42098412416240fd27320550f3639487310799202e3618af49013106488e48038e72498a3ffc55300f50826104906c8ffb37142c6860e89173f5c6f982b11ff5093607a803d1f821e143d9880d011601a40ea854903e21734890801502d6093424547f3a0223a623f5c6e319421abc35b87e68fc71d4c47545878b0e17a21a3c7e30bb20d1a3f1c9c30bae27123efc0611ea51f26151821c8f770a0c3dcc2fb04bd10461c884108ec70d7c39687628f3f186c461425587b209520cac6b3032915ae29e856a8ef72a743438a78887f012421f880b01451dde0b2872f19d1139e29d850b09cd1bae7458bc508722fd236dc1c703d51b3e3a886eb0ed51b366af850b1ab91aae4528ec28cd7026c15888e48cab00f402380491a1d193e0b790c08c970084019815a8c17036c7c84601821602ea067c05d08fd03162ee882d105e20343e78483019e03140f545ff8a9217142418f3d0bb9173e3a8876e86170c2c3b745cb8a9e13f22bfc5450c09151e2558b6f22e20032277c5452291125e0de80590375124602f805b037d121e1458ca2890b0e6c8094481825e0662236c0591929116e09781d9033110d6085842580b202da1fdc39121cd0f360b78492874b1ab41698557247d0e8e3909088871b00dc15282a905f212c21bfcd391fea12a47f743798d6e0a74169437592161d8c0a085d30b650d1635e823909dd0d060a88f86865b1b5c3b642ef8db610d2149c45b0b81098e11b8ec884c31b0c16a42558672314c1c682610805093e3a189e6848300d4011815880eb026403a82fd161508ae1a0895c841335e42548d6a840b18b4313868883d31af4361858c83a71b1c59841cf8d6e1a9a0e1c7ad028d061e09391b08303175c61c417f8d6e0a74356408982ae02247c3416589e63dda09ec24102ae0d9208ec10f0169031e0ec88c7121604bc50840bf8d86219a03dc2ff234101de0978c1a80e7014c0b2404b83c2252a00bc2f30e0e0cba008c10502fd001e35a8ca0800b3f0c6c7800505b609f46c640058022001480b80051f5e001c008811d002e365c806832c802f15146ce4007800a004408d82ee800b3f0c00b80bf1b02004407980db1f5e3294003800500ee361c102807b0f0a1e2c8ba91190fa2093c1b48d8f0096363424b8d8b00e60fbc1fe8d85038e07a4891819f011a04f2039cfaf194a001403b8d87040a004407980db002e01ec3c29119049e0da48ba804b1b1a) (ReplayFast.packedGroup 6 0xe44901835f0d6a087c7718bd88747238c1d18b8b15061dcc5958c891d862faa3b9d05f0ba60e442c985af0282439a1d1c3a3066e164c90186b50ee629c437b8b888ee70cdc2c983c322c62a0430e871f0e9629e21d1c59307461cdc58b8a310ee5238e5f18763970a28c453e43fb869a0ab44a1859307f51c8e471923885a71cdc5ab8b5516ba2d243918abb211229b433b822505a51c8e2c983fb146229b21fdc2370ec50e8e82f8da707f5093e12783a30e4523b618e8e948e472f1c71b8d0a8747093c07382bb0e4628945ee88ed15b60e8c5428225152e297c5244a978ea240d45f44a4994921db252fc2251236297c53ac04f024b0f6c1ee812494bf3c441aa4a49844a33f481a8bed0dc62fa21d1c393165a4224390891b17ba0e8c515876f07824822476cbef0b261cf471b8b2d066e422454286f71d862fb237bc61d1d3a475c38f86c711d90e8e1d180b30ded2896113875e928729ec4a28ad28def013c37b480b8ea609523b9d08914bd1c8e5af87230e862d4a37bc1fd167a03640768e9885a740d45ac424f849e0b4a2f7d0790c7a0a1430c86a885a72f1c3ad87431775093e12789d0857b1b0c05982d2849f093c15e431b95ea1bda15ec31b0ebd093e12789430eb5093e073824f05760af43a985ef0ee61b0c5888a2114a62a04771821f1d911dce2f7875f0bae29d22f7c42f1e690af66d08b29144a2c9c15e86c71d1910be5248cda857b288437b880b14bd0aee5f282bd0ebd093e2178bdd049e0aec3ac442f81ce17bc46686b5085e1d4c5688ad517d218b437186a9050a1dcc1e08a97074d2b561c086e31b822f32568c6b5119a164c8778a9720721d1c5e94a97866a480c56d4a75a4062b42217c6b5085e29d454b8b8d0e8a0c6c3ac4a97a0fa0a146d08ef717d129d66ce8b26885f164c30d8a25066e10ba512cb2d0e821d642eb8b20919b2d7c770875e8e4734943ac45ef8bde36745ef45ef97ca1d0415e875881cf17bc34180e68bdf29d42f78bd517662ef22f7c0e70bde2f1c87786dd178117be07386730bde10f46558dd9176117be0738bbf17ca35ac36e8bde857b2f942eb8bca81cf17bc0738baf169e2eac33b8a9681cf0af451288cd177a039c39148cd944a17bc56a88cc960319dc5e04ad589be33fa466ca25057a17bc5e188cd1bb219dc5f34a25857a2c045df8be117aa137c2c98be3210e05f46db8a2515aa2f7a580cb5b16ae31f45a845ef8bde29d65dc8bab1f6a1d0c5d645ef857a17bc5de8bc3177e137c53a8bc10ea22c02588c6c70ed529d66db8bc48e47392c5ec45ef857a1c8c53a8b11087a392c2f78bec96232f845ea8593210e05f45128ad5809e24343a88e8d0d9e1dbc17f8a9b1e1e38542c6810f16792b369098a9a94eb2d6c63e8b568e471c8c21e8dd91c962f9a391cbd517c22f8c6978bde857b1c8c53a82bd17563b6c5d78a978b262b3215ec723057a3b6c53a8a9715aa2dfc5df8bc10e9a05e41ce9035043e2c446ca83a895ab2a5c3918bc51ae628c453b4a978e463b6c54b843d15aa2a5c21e872316fa2edc7e34b7d952e10f453a82bd0e463b6c0bc8b7d1bb22e1a5bec43d1bb232ac2e98acb1cc62c9a54bc2bd0e4605e45ea8be316fa2e147e385d3195637ec54b8a3294eb1c8c76d8a75169d2ece5ee818117912c46198833506be2b3a2f7ce2d11850af65d98edb0bde2ecc2c782bd17562b345a742bd976617bc7798725057a35cc58890e3168237d60198df494eb2d5c53a8b50976736745d94d258bae2d4a5d9cd25176639fa779c72b2022109a5d9c5ef0b1e3ec421e8dd90b5a2ec65f485d717992b365d88bb30c3640d410f8763159a0cd438f874717591d8e1cd83671b4e1d8a5dbc5d319552df65f18a311ae629f256acdd917ad17be2f787230e6e1d9c34c8a3294eb1e7c5ac47239b3a1a222f7c7231f763efc6b982bd175e2edc5d58a751766164c2f78b7d1f8e174c5d88bab0b5e050481a821f044a0e741b38acc8bdf2ec451090350d8e087c11286af1f962b3215ecfbb1ae63bcc7dd868b13922b545a88bc514ee0af45bf8bc10e9a40d410f8225073a2b3c1af8e3706620cf43b78b1f07821ee43a483a9003217bc81c42bd9f762f041838d751bb2143c15e8a21043e08943638acf0d5e3f2e1cd873106bd2b5621e8ad49f8f1d348724ad59f8e376453f927915a93f1e65585d3079d3f163738a3297a3013c74c832917a13f0e6ec8b589f7f1c8c3448fbb8c5a1b8c3574d25977243bc5d947238e46349439b8b1121c53ed63ac85d71759349639186890ea234927d8cbbf17ca2f7c6b5cd6b17953bce5ea8bbd17ae039c6ec4e7f978e43bc5e04a978a122a5a391c2f70e461d9435b909b1cfd1c8e79387670e463bcc3534c3188be30c42e04e7b89e6059473d85fa88532f1c2148be49f5f013c4528c5f00713e5e39787290bee1a843b54f918d361dc27c6c995044a27227b0c6490e690d261a4833b02b13d763a685e51ea5192602786489ea7013c91d8d790ed53c467888bc69e6f17347424b078dc62c1a45ec04f11793c7e35986889e3b1ba43b641d3850a074a15ccb3f0e421cac1ea85cf0ee222242fb876705721aec7fc4ef38dc61a22770cb530bae2d4276bc8d70615259e4b381c09da70ecc0cd4d278b9a349a457c04f02a222ba45dc8bb02e11b363668cb69da3)) (q (ReplayFast.packedGroup 6 0xffc3b743d987b2294e529850b0a12379a529d0210a1e37aa366c6cd1e9614242878cba87b337b4819850d2045037e1ec80df120d2926482876e92cf259c0df4a2ba1e206f2514cf5f09fd260e0aa890a83031d345198ab903020c2a4b6c74d140e28ca466c7bf248607020b6c1d5024205b2169c9c10c7e47e4078418181da1bba073c0e703023be4169437586ea25b2432c64b06c90b4e11385e901ce060443282d307aa30ec1958cf7080e07fc0fb88cd0eda1c8439f8a011a8a1184300898304ee227c3ac8428944f036c2c6486581ce06041ea85cf0d110b4e2f48f2a818f0ae41ea8865193a0cec1cb8eed16e6404c18c80c68303060434182d2809f013c6d84a25809e2e5250cc04f1915229602788a4940f013c6bc49cd809e2ea2117c04f045d1ffe02787fe9043013c41047f3809e1fca4e0c04f153518be027862e85df013c17749b7809e44d24d9c04f1365250e0278c42801f013c007407b809e01ea49ac04f1f2924a60278c628c53013c314491b809e3a62488c04f19ad0c560278314920f013c53148ef809e29a2471c04f14d5234e0278c3287a3013c1e848cd809e2992453c04f12691bfe02786fe911f013c45347fd809e223a3bdc04f1ca91dde02789068ee7013c59c4763809e2ed2391c04f11a51c660278e2a8e2f013c8f54715809e44a2386c04f12511b760278dc88c7f013c78745ef809e2442078c04f01e1175602790848073013c01c45ad809e42022b1c2730e210fee6a28feb00350b4e0c086dd13a243bc4e541818302270a0f3c3fb1da906060c089b683270f9c44e4181939e060416987371392064c0f39089132a260c11290350cee272a0f3c9c903ce270421e85630e3216446ea863e8ac716b42d885d506eb050c4ca41e781ce079c4e0843d1c9627320f3c9c10f3e158a0c9c2d303021cdc07383750a0e422419d896d130627141838d7506e216442ae81e503ce185c0c98b6c86eb270416980e713921d3421e83748ac72c1c4e54181939e0b4c07389c90bde1cdc0c08563009e1d345198d790ba6270461c89c48bdf039c39b89c903023c9c2f786c501ce37c47a8870c86eb0e6c1ba470d809e28cc36386e715991bde21e89c08bdf039c19d848487f71d8475a42d385a628945e942d39b8227420c9c141082e064c1b24181a11246cc012402f8bf200bc2fd40e781ce1a0c0c082d301cd0fde3e2866c8057013c91d88ad00561d9c386858b0af2298c8c1438387561daa015c04f24761c9439088d700550dae39e8fea824b1b5c3b58f9724461cac3a988c720ea17e2073c12501ce0dac1c183f5a4760fea1c1c383139d0ea627985fa870704943a6876f078228cc36389b707ea07941c1436b824a039c1b589c2874f1e242fd436b8e46174c4e489c11872230c30e861b179e3b6c5e642bb809e22b40079154824b049407382bb03020dac1d38bef1c6e2cb419b8bc7075242245428bd30b221d2c81c8be90dee36745f643a98e4a1c844a785f70ed617bc5f643a797de2e345e383a714561d8c39f87171ea61dbc1e083a907ee174c38a43f782862b6c4a281a107ee2a121d3c3a7171a2cb41e18773150a1ddc7c58bec8eef13cc7cb894f0bf6059439590750edd1dce844908b0e423b5a3b1c04f171a246c3b18b2d0ea61dac3b783c105fe0fac72a87130c291d8e19b8acb20fa05e414285f90eee163c7288bec8bdf1b1c2f7436b81ce0dac073875f0ba6175c7a987531b422c821c1c3830de917be26e90fe8303039c0c085ee8e473d4c3fe872b19bd17be5e3836b9b420dac58f418181ce0aec0c080e7177210a46ec8be90ea23d4c2e98c3917a506060c0836b8ea60dac7a941819b422c740c08b208b27013c3a886cf1d310e9e3a985e91ea50aee15d8bbe824b049434188cc824b23345a88b5711de039c1d38125169e0fee027874d1572227461483dd1d32395465e85fb115a1e221d3cb5d119a0e9c5a48737113a0f048448a6d060e0fcc5a443a796ae23345a88b4f087a19dc7e14125887a1d347a985d3219e2d4a073c0e70d060492196c72d0e620cf41968b41118d0e46844872106423a546d7820d07220aac75082f70ed90e46844872106ab1b5c3b540e7824a039c169c5e90d25095639e8a00849f18b452d412581ce093c169812516a21d3471b876f163e0f0419b83a314ee475c6498bc2824b273c073824f05a617bc391812504aa0e444c1899512da3e340a18354872321bc53a895684ab093c1ce82d2824b039c12782d30bde1c8c3b1812514f609547618bd884ab187414586910d9219dc5eb412587321d3412a876f078242842e98593024a0e4450c83370b5e0fec0a086b5074e0d841b382850e62087c35490350dc6289a1fdc33707f6281c37b8a28824b1d3412a8401009e1d34092876e8ec71d343b78255164a0cdc1e08c931b351c8e5ab8c9316b629b470b867716b117be07383a3049d0e461fd89a285a7093c39b80e705a62f145df8391159e422453b8225206a2c021c8c0e7128a29dc5188b7e85a7093c07382d307220e8c3918bd517b62e0c5698a7b044a288467e86c717b21ad42f747238e462f8c5418e2715b11c8e3b1872314e2389c56047239462164c3ab8a53066a19dc53f90390e8e1dea1fdc17d0e450e8e39b908887230fec1d18bd517b62e0c53d839116460f0c8b143918672) (q (ReplayFast.packedGroup 6 0x193a5f1cd231a3a126c68f468d9a8e1a346944be197c212a42518fac97c33b447db4bdf807e00f40024bdd892a08225edcd3b093634f25eccd171a412f5e1b380530f392f5607e81ee977312a424f8ecc8f771eec2014bab8aa628ca5b3cd7d1ae21a346994a91a2f2021c0ab8366903f207c5488ee71aa12d462dd844b17712a6681f90330d1a3f4a4f7c4570b7a16fc225814f16a222f24efc9df1aa212846a649df894a31924ebc5cd2061271654183609167465451945918b22174c1138399214116462c889d1072e22ca2b2d1e70edd12be4f889ff13b211e42b28437095d22ce2c888b316b6202c43d48b38bd21a2411f88f90f3a008c0308053092617664e290248b231f1c4eb83991df2164433b867d0bb222cc72d8c2d1532121c5b348b38cfa19dc4eb8e5b1165275e2c88ef9135a0e6433b85d913be121c4c345918b221f1e33e80e68b23278c4f785911cb627ec0b987c713ad17c651b8b65182a1d742f84b53a086354c7fb8fa31bde0ba407f8f3f1d552d0e29886c4952349a424d8d4a9397499481e49bd933e272c4de4a2585e61bba4f6c7510d9e2d0c3b788ef0c2d272e3438a02938b354c24f902c937b26f429b8a0291072d4c344487795220d9a2ecc31d138a272c11b8bab0f3914de1cc90a10bca278433e80e713da32bc4fc44598ea63d4a119c8830bb221da094c1291c86116435f89010a6e016c5128233016a0374087850521a52f462ec89e8979f19e46804bc995021d4c639876b074e155c27f802f13ef00d40cb48b393f622cc4fb48e7a2c6239c5104583a24e02d42c18616978f0bf43b64b2996521d6a5e1c72d1d422ecc3b64bbf8ea2165659287348a2b14542ca4bbd88b23e225ddc3bd1eca12025dccb5106c1269e6d08a15134d2a3e3ec88f3043e3a1a190c44f111d0b3e19086bd059d2a2e5458479151d2ede30586dc938f271c74b4247847e091a167c2cf05aa034c6764b518e662d425b6d23b16d9037e1ea80de87eb0ae41fa483b820e360a3fec0f5107507b608281ec848f1ff41234b258e5a2c92123cf59048d2cf67ac8b3c976b078476942f185e236025d9c3af1b2d279e1be89e69763167471a481180de20425d7c20d1d810e961d286a8845300f4114418d8ab206321e8cf5107a12eb60e88c968cd70c04335457f839615fa0e4c103039100460e580108c131524304462b8d6e18aa2ebc5d713fd07b60e581ec925330ec494491198762442459c747116500a615e802910852ea61399154952301843ce47dda3ca2a443ee4727872e1e840ab89cb063a2ea439347fd9eb21ff25d5c05900a60b9c1414727863a27141cb823710e6055c39382e7016e042c2044ba9846e47741098727a02608dc1419243010e218c06d8726972b217427f80ed02c61f52592c733164a17e25c6c41d08d301842344b8b887610e44e94acd81da2b32560c75115812df63388b7c97131cd420e85b915252e1e2248dac958318bc5604b7d8ea22df419c838f170b09741c283eb06ed2e0e11e806106cd02263a88aa10bd20cec7a88089157631ec3174b7d8cf2039c3af85d91b42269a5b9ca830ee60d9a5a8c33d15060a4c4474b2787ce173a2cac59517252bde30a890f95ee1dba22bc3970e66167c2ce88bc8893115c2248a830b5a36ea380c1fd0e02283212cc25916a1091e0aa890f0b82091c5934b6d8d9e3a3437689c096bf1b149014b5d825e057a56dcadb058e412a5adc39716a52d663ee91e50b3e16fa5abc5e31ffe400c2cd8cdf10ba112427f4b55806a13fa5a9c7510d9e2f425a8c29904392d3e69a89ee95431d447a944079542101a5a1c5890b2524262a9876a8e8b1d143a08b42824f049c4844b498eb22ca63a08b28967b05546fb836108ae11244474b3b967a08f41188b3a967b0d7c1b38151111d2cee457888f06c12ce60fb8614965b0cec3ec8e79076d2cae02f803890cb0cf44324b298e861d1459d4a118e522842593c2350b590cde19b8efa964b331c3b74b23889e0cf45414b219492062c1854b1f8d7e480a58ec15d00092c5e3b588a51c1217da508c72f14221daa588c7430e822be2584cfc903792c06831876a95eb2cc412886e709f92b863d7815a95b7016c02f81c095b322942fb4ad5847e3b22121c6c104852b4e532861495031d4c1f5876e93d72a044f445d793be175c4f54ad1803e02e2567c03705492b367c48dc30fa90dde1bb8386958316b439a4abb8e76166c39a4a9b80a617021f0c3e901e10f7e1ef83e101e12a5e2d085a309fe30ac2fd437786720ddc0b8812d06c12a0e0ab8a828a5f106431145138a2603c2067c52f019e14ca542c6cf16d618fc3094a83829e00e2540c5d713b929fe2fb8f4d115a13d427c8c2e94ef07fc87649cd825e056a4e5c33b072e404a4e3cf59139927161cb87a087ef0fdc65049a3824a326a486c399079f179485041ad885a050458440e781ce29dc53d890d1eba0f3c4e390a10cee0e544d18995138a06b44e543cf94ee0f3c53d490d94f629dc486896c94f729ec4e84a7d94862b82503ca070ed529ee3ad8743138928fe2cd8fbd147e17e253cc17d242d29de07385e50ba61d7c4e84a7586260c7c0784a719c2a1852536c6151c2a0c2a535c73b0e6a381c2da852e8abf1dc40ee855e94d31bbc532c0dd01da0802531c37b0505297e7c883b694b7) (ReplayFast.packedGroup 6 0x14c1b34311859a0b5435b821a857710e421d8a86849716ec56240e181c232a424f8db9000a092c0d18e3084eb49b473e849f1d05096e2a4853f1ad1093625484a32001092e71c849f1c75081601a8466803300641028399049607f44ab825b12160d8412681ba84b70064102824b073205445d4839912ae45540fe87d906be3c9c12681bd06de1852126c1e107ea444a125c019040a0e64125915503fa0d9c56d8a0c849700640a882050732255c8aa886f03fa3c9c82881bd03c20aec5194205840a006439e839703fa21bc8aa85e902aa37dc0e08b830ece2d44828423597ce2ab2102cf2b00330e5c00c418d920e101a093c7330b3a2a0c1b2401984ea006454883290222102200cc73d00323fac00c8275031a2e0c11a81271bae314c1af87d906ce21ec19e8b230dfe1a24102824b0fd60a0a125c68912663eea102c6b7063a32843308282824f09d400c818d046a092c11f837710f6115c2df818d170608dc13a8019046a092c11f837710f627bc05e8231070a106420d84570d121f741398265040a1cf41ad8fa90d5e100c835840903ba2d0453b87150a72039c1d08126849716ec76188f91616220a11ac3cf04e9049e11a855d0496355468d8cf31a9a355c67181271a9d092e12584a50efe3e748178f0b1d660b6c07f85c7158d092e1268fa2846b277c49f418d803209d40c68205046a0654344835f067a0d9c0ab8c5310f60e1439687330fb2480c35b824b050624cc5a9842b0d3219b2125ca7704d2096c0fb8408846b063413a823f06ee1a2443d84570b7a09d4118823d10f60e1401a823f0e7a1b946f2835b0e4d06364868274803309d41e6801918a60d7c1b38401067a055c9018385031a112c59186010d89063600c835f0e5a0f34629840114ee063411a8557123508d600c835f0e5a1daa0c6c23500320a0c18c827506be480c38583cd06ce055c39985bd0bca314c200833d070a1cc4396842b031a1daa11ac01906be0cf43968c5304d21eec330876a80331cf411a8fe70c1e08d411e83cd14ee09d439e880b08023f9c2cc86fd04620e1400c8419083616ec1b0855b0e5a246a083c4751a35006611f80e7046a202c13a83cd0802115c46585bd0c1a27cc11a832b101608c477e8275079a100422b823d14ee02d46f288cb0b7a183413285990dfa0e1420583d10de20fbc42e845b01be14e46c8837f020e006412582db06221fc43f7881b107e139427486d1161e294c2f68f2284973e6c7d083271a35041e1bf8d911b0e041c442824b153201a416d84a914a61e040e88f0885c322fc5dc8664820f2d9c3668bd905c21a3408383110ff215b2346c68d1a7d08d61e682750f3a018c4498401046a0f34449840104ea1e74031887713de2d7a449c79d0c8e09d43ce83cd00c621dc82f837690ef16ec62d83610802223c5a89203089e1b123cec275079a1e742de880b08ae10067a8840087a30a9c15480db01d603bc1e8479d84ea08fc2f286e51bca0d6c0a781570e7a1a24118872797ca27821bbc68904ca0dda372c60d21e9199662b8ce6846b08d42278384879b1c9c13a4385911e271213ac275072e0e141b391651e490e1613c827584ea1cf47f58385072e09d433283cd18a6219443b8bd7032a1a221e6c39704ea08fc11e8231046e1b941e680e68dcb1184233841b0d6a12c401a86330d5a0be45f143cd84ea0e5c1c28665047a08dc1e686e50f3a08221e6c7c5092612548ca83cd006a03bc357815b175e100a3cec5e911660e5c40f46e5870a0e5c204860d0cca3a6c2ecc8930bb119961c2839704ea18b433b86710bd21b9443b835f0fb20d9c141872d01ce1e743328661004601641048be10fce093c35786b5164a172a5f0c6b719591b9613a8671072e08f411882370dca2f8407346e58c5a1184233841b0d6a3ddc01a86e517c70a940ad890a97c32f8411b8231047a19dc2f48275070a0e5c10487c50c5a1cf432f86630d5e2b84608840297c309d43388677044e17a41cb8ec314ee11842c685510bb2039a1c2c39704ea0cac194831d04e6314c432887706be1f641b381950e5a1cc4499879d00462f841c2868917c622725f6d065182e03d46f64be3a022037a1c2c87b065619dc2f480e7041209a41c28ec31c292f863e286230d5d096e12d80f109ee1faa5ebc6770f752d4e3e2865f0d5d27e60ca86ff04a127ce3e2881e93c3207c07341278ca6049a49fd02d2076354a23acf9d09463e821ebcd6308ea35b213ac3d704ea24fc465839722ca0d9a49fc27510ca314c1eb83970c030cac33987ba85d30184570427587ae0ba413a8f41127d0ba61cb89f307ae08dc341822713c2099490186bb0dfa1804174424d9d7240b41268dee93e70f5c34185e893c3232c1eb42e986561bc41f78b5285c30b841748d368b233d5c6e882b31f1d093612690408a6f3fc47f7849f1a710db680e8ebb06da3e921ebc3d7072e09e45eb43d7872e0f5c62990c50e5a0cf429b85e90b2219c43dd8a5b0c25164643d8397110514de2c8853693ab2f845f149bd8876433a1ebc3ef069a164411f83d691a327844fc89f311a227521ebc3d713792fae01a802302b516462c88757044e0f5c5be8c6116912fa63b3877b0d890f5e3ab8b7d0d110e160078f2d0cd90dde19c8755070a0f5c19c875506ed2f9e54a8e5b15512f96331816f216a)))) (q (q (ReplayFast.packedGroup 6 0x1fac038873d0f3a1d9c0ab86b314be0f441e088cb22c60a8210ec17b06b2049c1358277071e0e6c038873d077a3ba40a8814d0df23fac344821d12ae3d4a10ec72b14ae1ca43b385f71f5e1a7c10e43bd8e7a3fac09383bd071e0e6c468842b0d1118c66eb81570e4d10ae03889b8877b1cf47f5890702f61cac093839b0d1217e442d87c11c7905ee0938277071e01c47c383650e661cb419f817b03132c842fc417b84ee0d94592812784d609dc39e89c91ea20cec7c3812706823ba40a686490f9222bc0c4817b14c20ef436b918e877b0e6c19d82771dd21fac03883d11196239c150ca8915560a8454a41898e7a3fac1cd827713923e1c19d81271ea209ac1a0814d0c921f2445789070e7a062434442a18f3e2aa20c4c72b03121d9c15083bd076e06c41f285d50c290a86150869f0baa183c26684c10855049e13b89c91f0e0cec1cd87eb00e21cf45dd82a30d4e049c5f589eb1fd618c41e841279f0e0cec7a8873d024d1a9e13b89c91f0e09f41cd87eb00e21ca44f18beb13d618c41e886d70d621c442e586a68c63232c74783c10ee21b1c4ff863114423764544843d152927ae246867f1525278e4e4833b04ee3e1c5dd82a31ea21cf4541844f1fd60e6c4f0c6650d11113e227848c91170a945a08f1c8657222c19549df940a232c4e2c93f1d1d234639e848d0cfe189c46883591711234631382770d6612341c788d0919727145d146f9891a19fc37c8a931a06106c46549c986d601c43f5838f0736253a4e2cba517221e7c5cd49b990b6255e2698af682f71cf4246867f02f5253e4a789be8337066c0f0876e929f264c5029163127f26d41e189aa87ef1b8c31687510d6e19e413583f6926718ac02c83788fd71fac33887eb15aa2ca248fc58d103d0106020827a921b113c54149078e7a1acc3b348f998363902468c0710e7a23441b2412b883a04aa468c7330e5a366420d8b2509fa03b418548cb854a1ba446c48c78ea61f8c86e88c0917f18dc6644437886e10ec517489380e2049218cc6b10dae0c641aa87110e5224cc463431986aa172c18c47eb96fa1fac4d383390ea622fc44988cb11a2099477748d18ea643744684893934e1fac45f87530672232c118823d112600b4468c26511d5224e19c873d112600d41c248bf96fa22fa465cec9134d13de7a884f7167522fe3af875721de175a44ac7430e8230b2449c7530c921cd477782570b591c9e70e8726910b48ec58b488398d22a041c083e91c120e9a43dc5bb08be10aa43bd23b031e2cec01b80231f5d216e03886131ea637143058a650e5628642fc480b964a184c7a983630e561f042fc47f994fa28fa3f8ca3f1f2e166c5df85e30d111fbe0b187c114e11fae1c789a6849f1ad43a886e3049e001a3eecf97129e39ec50f424f9e86093a3cecc7b1f5d013e5828191009e1cd22d9d1ef0b6610f45fe477394161c2c24047278c922aea093cdd702ae049c7b0470b81d60a9c7b246f98c4e08744fc4631955228845d142598c62096237bcc25152a2d9459b8c8917351b963b3857b0d891b4646b80f08a3b1d9c28e85f68d5f0cac02e89668d1b16c42fb468193861bdc4e4466d80ae021a332c1570801117e74d8ad309290c8622f83208cc322541b146019802312c55488a1174517f65ba828b155116c650d8acd11a915de1ec8c00864f33ec1938f388ab71834584432b867e259c1958d090172036487844fb844e279465589f489ef06442d084fb0bf913c64f189870df226e2274cdd91c963132167c673046e0b3a246c23f03290b3e34282ce88930bcc1974447888e112460e4475916a16c20becacb182a05f451b43198e520c6222bc6811849112e81a891f1899112621b843b1801111e21c843b17ed100e70e8c5f16e5031e07580d9018d10062d68b86872f185474d8400871b1b142cc4337940a3a3c4df4327893e3cea188c73d064e490c08980db06210cae19d888f071a112a18cc6b110b61a9a0e7c0eb01b20cba063c32f1e3101c64058019072e21ec038895707b60f742ea88ac80e30e5c00c887b14ee1a145ad86870e7a031c0e78071046208dc11f823d0ee611244478361026604bc2fc832b0e7e0c6420185770c1e174c3ac8a0312f627d44da8993066e26aa1fcca0313ea26d44fe89d92442264a18cc73d072e21ec53b8b5b018e01c411f823d039e1dcc1188449111e0d84195873f0e5204cc09785f9046e0064343831907b60f743b48b410baa1abc26e860f0ba61d644bd89f513ca33e44da4351916a16ba18cc3190dce1dc2195c91b15c2404486e4071839e0e5c43d8a7716b61cf41b390c50e5a1cc419e891b00e21eec4848a5b0c29073e1cb801910f629dc3428b5b0d0e00dc01a80230892056c33f87a106c21ccc3968731164a1dbc48d81cf07b60f74246876b0d8e0fe42158447065611441bb8351169e3a744f5432b91a22d241954403920e100c4838a250ee110066b3842a839f18cc01b891b08021b9c27b81ce88032cfc3b7891b16821b9c27b840088971cc4203888e863329dc2018c75063207dc07843cd8bae0f32224c0190892115c6d6440789e23dda200c6330d5d0dfe1bf8c0487eb40d44fe43d1980e312c627879f184d0f3662091ef18450e666138c3918950dfe6128c4d0f3e31221bbca03065727f4194c9d918fa2792193d179010e) (q (ReplayFast.packedGroup 6 0x37dc59e8f59048e08dc1b08db507321aba013c345009e009c19d90130fb208f44858325139a4322192c325009e009c3ec823d04623d443ce4345809e009c3ec823d047e08c419d901312160d6c1a2868307190d6e02780270676404c3ec823f121608f41188f51070a0c9445280710e7a1e7453e87671422100443d8a4308be16ec3628a7b09ea0d6c1f285130eee42fc40f435b965a1b843b84325804e013c48587d9046208f419d90130ee60c941a28bbb0e7a1d34570869d0ecd0d1619d8f510e7a053c2d68649065b1d3439a43258e7a009c02787d904620cec809890b0ee63fac192823d047e1fac03889cd11960ee4502832987823a3a192c325009e009c3ec8231047a3d442004325809e009c3ec823f0676404c118890b0ee61cf47f586888643111c21442438bfa3122093c5570ed5031e49d895f125a1e7c4aa4027804e031c5e48127018e009c0278b2524763b2c1218beb1179090e03882430c2a2d5c3ea87ef02c60b560f087030ee1049e03881270d0616ca093c04f0f42031c01387eb00e22c941b1823f024e0b544a742e98cfa3732063c027009e1cf406382e906421d341948339118e095c132832506c50ca6190874d00e21a0c1e6432597d622fa190c7eb05d2031c21a42e9818e009c02787eb079e0ba46e583f88633099446342e9809e0f3c06387eb05d2404c399833d112e2e1c34442e9804e2d7c063c67b004e031c0278f6d02821fac33e809f065219fc11340c795aa19f4013804f0fd601c4063814f02ae225c314867f1e361ccc3968b23111e243c1cb40c7847e19f402787eb06c6198444b8320804f0c6419c804f07120d6c19f832502b6014c02c80c7004e0c7c1a28beb13d61cf4398872d05d21fac038830b01da489c21a8687123e039a063c3190712013c038833906b60cf419f832502b6014c19680c71c210e2618c804f0f420cb419c872d00e20e2422b83cd8d0e16c21c4c04f06cd0c9618c833f067a1ccc0278403009e0f3c192437f8712438a192c73d0d2a0c943f58319112e0cf4215832d13c10c963f58319067a1cb4399804f00e21e84196888b06fe0d9c10f8dbb01ce1704192860086ff113c57a4319895e0dfc18c8587047a31544e685f886ff0c6439e837f079a053c0ab87270e9a224c3f843cd8632166c62f804f06c61fa47c4437f8632013c11f848d06c616ec4054319809e404c39e84af02820dfc3258beb214e0c644f584690be61d4c39a8619079a1a1c4598a811f560e1c13680e709d21d4c54f881e879b013c3f589fd079a399481a45f3895e0dfc5f589eb0c96013c80983190fd601c421a85b38d0e1d342d8c90f14d913a64fd86eb0c7510d621a89fc86ff013c1e784e9095e161c11887eb112e19941bf80e68b0f013c1af44e9809e3c6a257c04f06c111b681a89fe88af08fc10f87eb07a110d64ec89ff0f3e27921fac64b0ee50f461fa89fe85431b141508c4b0b66309a150c2a122c60f0452f432986a230546128bf71a5e308a14cc329053227f21ccc18f0e661cb40c4437f93b227fc4b089fc84bf097c3dc8bc6835f22d40d742d5824a090c30985870c29090e5328a97005e17dc5aa8c2a846b288c5c88b9f169a2e8453c8ba6824f3e245ab84ae813f31446038c3714a2311453c8b7a809f08d4093804f0736027c1ac887502821fac121429986fe187427488530b66328c5fb4235813e1cf4931404f813e049c140827d04ee0e6c11a804f0cf61a1435e80e70bd20b5423685b0848727644f889e518ba27f2027c127009e10d42368614809f1fac1cd82350486013c04f827d10c60a141e889fd06fe13a470c86c910a5090e3f5839b046a027c093828104fa19fc12185e908da16c44e84235813e372c11a8127013e09f42f183990532218a1ccc43508da185a14cc071071e08d42f187f90cfe1fac027839b024e055c04f8285012e100414c8a05073236b43958a06873310b41cc8ba3174e39145d2439989d20e6211ac09f073608a639e92630d11027e22b867b0d0a039c093804f050209ac13e827707361fac04f8461088e17a41138fb31ac23de48038235033e05441148dfd01723f2406e8bdc846b111c76e889f0469027e22b867b0d0a049c3f5804f07360554073899313b2280c4fe897b013e10e428b84dd09be21744fa45b197d62b14249820888af013c39e8dc700e21fac1cd867f140a264c4df89d911422742093c1270cf6013c1cd87eb08ae0dda257c5b110b9115e09384310e5a166437e876a877b291430a4399987e291c5ba8b131689049e038838f04ee3e1c1b2872d067e08740934329980e0e6461b412784ee049c1b2833d0e5a0cc43998f87009e09f41c7839b0fd601c45928bc31e8a1b043448dbb121e28144fe83bd0652115a1decc670bae2a343a4855d20721bd43ae88b50d92304a1a0c33f043b2c840dd81f5061505ee4da8993135626fc6448a02824f09dc7c3804f071e0e6c3f5807102f6277c33f812682f71cf43b386c50c863afa027c04f0d6e480a093c227140a274425789e4809f09dc39e812702f60d6410e8f51077a0d040a68649009d0ef60bd8359043a3d44093827707361fac03883bd0c62219421581250d123d4c26983d1137e0a842f98614877b049c0388125077910ae246867f121a2b121dec27704d608740bd83590e521f247a881270736) (ReplayFast.packedGroup 6 0x3d1a0bfc17f15d613f211fc59b16ae08fc3468254859310e407342a19a1a127c7b5421185be0842119c6ff15b108c633f82310ea61d7c2e98233140d0a7e3b58b1b0c290a6607d8d88852b238428886c715fd09ae1f1876e84c71d6c3a1874115f228e460c8c0a82a7007c0a98966849f2b44127425983fa38a212ac23f1f11093e0fe87011455093670a8196848f1324266860e847f09045ca423d853a0e9211bc2dd07e20c3211ac62b00ba0de2118c671165108a63598cdc843b308460784791789085615a8e04835f2cc446c82a501de48f20c9cdf5042905f644582a882f73d24063415787d60f820aac77b07d21dba0a7c9f509be27620a6c5530ee104f66008c3f09be3122094ca0b0e161f9206bc4911a11031e37486e701e1027e1ed8aae81132ef4094407788f23802027c3dd032d009e013804f00ee0e3c06b4077804e19dc0278027067601dc7a8808902aa1d443678b690c7e06043094089813e009c02786790111027e027833b00ee2eec04f864b004e1cf43a88beb214e1cd43168773052a404c11b862523ca3d4432687eb0d9e25145938b8d14ea120407880f30cf214142f482270c9e0c8482c8f791d8e3c5483090070a86073404691cb04d63eca04fc73d004e013c7a8833b00ee055c0a78ac1006e08c412c8bbb05460a7c50785b70b7219c433986cf0ece141459386c50ef6160c2984077818e013e0138677009d01c626985e8809f01c401387550672013c5c2407180ee009c4a287eb00e219cc4a7407780e2009c02787eb00ee08dc80987a10ce20cc40a08d9d027a027c43989fd140618744f288b506a211d438f8c67087a1d2c5fd413d804e013c03b901300e21e840a087eb164a04f40a6817d16c9053633884750cf20c8209ec7eb009e01dc80980270ce21e8419e873d0ece27f444b86b70cca039c4ec84391c96280a04fc6cf0ea2027a027c04f071e04f412a80270ce21d44038873d0ece46cc361814d035e064c0bd8340835f1d445508af70dca17a20c9c43102f701c43f5813d009e0e3c12a873d0ece46cc0a686c30dee05041a885d3044e11442c28a0506e215ec0f28616829b1cf43b380270ea201c40aa89c70a5a243c0e0413d809e009c1c7875100e204f419f8359043904f603887eb004e0e3c0278077100608dc0c9887506ca05043678751029a2c8401789fd13b206bc4f24077804e19cc39e87671b3a19c4362404f871e1fac038873d009e46cc4a2817a809f01c4013838f0ce61fac027807707ee0ddc1c7813d00e2009c33983590e661d446dd85b083270fdc013413d804e19cc13b87eb027a009c1c78945049e01c40bd413d871e009c367875100e2367404f87eb004e0e3c027873d1b3a1d441b2813d17d62e342b286cf032619e44fe84ff0642039c11390c11d8e41648308a0311b6396c2e685f08327009c09e81818cf217a209ec027071e01c43f580770ea2375c09e88970c5e2bc450340778d9e1d446ce8077013f00bc50b85ce80ef08d44e2809e809f19c4013c04f0736060448587d9047a08c419d84851ea2009c39e8df10d061d340c98229219204bc45e89b314c21dec44280770a6106061148181009e0e6c19c867d0e7a231c1328410830301c402782290d0606020d5c8dd049a2f6a0c4c77b0a65013e013873d1402013a063c9171215013e013873d21120624063804f0fd608a40138071004a2e8c6238c4b1552312430f83070d920fcc6b78690818f009c39e9089004e031c03887eb0452062419d81ab0c960fd45058a7d139a17a403080590af614c430a84eb03ca182c37787711ca626fa0d5c04f00e21fac11481891f0e087c0d58f87140a0ca44798c6f1cf108a676180268313009c12a80270e7a42240c4417d966e05f45cd41ab83562e8a0c4c7eb0312087c11f83d083133b243f58071129d031e01380c702a3178c2be40c78d12013e58f802782a2009c02780c7121605043ec823f0676404c7a88b3b130601c439e86830d0e09e43a6816f0ece1b1431987350b1e42843a685d30b5e1184073881f0aba1dac36384f082a31fac02780c70676404c3ec823f004e260c39e81510c821d9c4fe86c507f6174c7aa822682a3009c063833b0e7a013c80987d912161fac11f8141130601c427b836b11960544150876682a3114450283071cd22a3a063c027009e01c40a88263046e404c399872d067a031c343831104be0a0c90182c906261dbc1f6917b1375031e013804f02a21e84809833f046e21cc1678263048e1fac03882290cfe0504396873303120a6406385d3140d08a60278151059e08a20a8c2470e7a0ba40a8431995721bba121c0d5010d0546123804f0e7a054419c8ad506323b220a8c73d004e1d9c123804f0fd601c40a8823f047a1b1419281551226087c3428461044e0c842f48fdf0896090a192c3611a121cb419f839914910546027802700e21cf41b3835f02a20534396833d04be2c844878767068a06f2167c263059d091e013873d009e21dc3b386b7064a053412383390fc609947644247804e013c43b873d0ece1adc192814d02a21acc7f5824700e20cac1af872d067a292412f8345121e06f21a2ca4d20a20a0a195c04f004e1fac10f832b0d0e0f42195c46101ce1a24850874d116609e4524855b103d0c961b08367047a0caa123c027009e01c4659887302aa))) (q (ReplayFast.packedGroup 6 0x3cc0e5856d0de20cea20ec1e31f420374283850b1f3e0f4e20d8afd09fe11947c7868b0c8e425c7ab406780ae0dc4283850b1f3e106c03384630b76393a1b8c94104f23d5a19dc1e31f4214f4037837106763e7a033c44900ce191c7ab433b80ae04246e8808b02223ca40898f9301e609e47ab8047056a0cec3c880a5124a483c2838e4f033e092a19dc41b03c603cc64081c910823e6416c8f8f15fa1a9442f85211766197432c8671067611fa1b8c0570212374404581111e52044c7c981e31f4214f403780f301ba036c640850b082609e47ab804712820ad43c891511032072416c84e51f323e3c34586ef17661da43388fa9083a0f4a0f1c10f022a374468d8eab09be3e9c08a8d1b02323ca40878dd102363e4c07980dd01b61e143c3916f10321e4c0f18499095e11dc7d184eb1c9e3e941b884b31f361c0c32f86231fd21bbc2058f9f0d1614342a284e486e3126468d8069007a022c44c83b90b7601840e484291f323e3c1b88f571282483c283819f034643348d58ef486e30dc4323850708960ab40524477895612947cd80c91f39078e0f18fa30f0a203427484f11f3a11dc2648f9b09e724647d2447789be3e9c2ae870308ed13c626f8fa7084212f431144e99f3e13c47ce84bd1f3e13c42748f9c89e3078c7d18785101a2e74276c5c51f4913a67cf84df1f4e045468d810f1ba203247cd844f1d61078e26f8fa702323ca40878dd101e612bc2758e4f03c613a2275c78b0fa2069c0f544e99f3a03643c28fa508063eac74f44df9f4a046c7c982df022a346c0878dd1007a022c08c8f2901e615340e5913a896324e468d44af838a071c248cef5091b23f474f444988ca1f7c28382c51c9d0dfe224837e890b00d46da8f8909f90dd61ba89c2827f29943058a191c1e04fa23bc6f5139d05ee0bd86ee8787269c5d38b4707862de2117c59f045d0e5e38e8397190511d61e08910805318740144469947a1c4c8244467995a0eb4117445fa08a275c75e445d934e2b5a1b8c64708c10b462f3896c815b1f7436187250e4217e43b5876f03c20bfc1b8877b015a31e430a811705a1115e207850d09de3a9405144538b76258a228cfc916ba07021e9c5b508cd0e261c488f8847b023c753423588ba065467841658d82189c1e9829d032a08f40b28234878f0f1c5e6845121de2f4a228c44f0cfa2f2a227c63901cd0f1e33880e68717128c6ad43738d9e2a045b580f084870074121434786e60e7a177ccb11bb6128c6ef413d8242165a06bc735216604ec4a140b180de02442a1914c80b7024c04c853280ab1a1400dc01b0d761604058844e803719ec225805f00b60704225805f00aa025c0fd81f500360be41778e7880ab083483580d68037112c02a80630046006c358867304ee158c1e3860d0bb2039a00dc44b00b6017c02a80630d0608342b3891316e2233c7be849102f20d1c2e9860d003604f42e0872b0716114209ec5d30ebe04f461f8dfb183911464d382770aed0d1e0fa85c304ee0d1c1138cd2889f19ec225c20d004e0922014ce4b1dc610b410f802886371b2418d44358d7e114a145c993051626d2218c2cb1d9d10be287909f02cd10ae06d80d907d910a607c8bf4876314ec284915a86970ec41a54411893615aa203c3b12225100e3d9880d0b9a15247b781f0880337d485943fb83ba22720b7c16f16010fe661585f887ef29846174205803e08121fac4950926037443443eb9bd232d424f8de687d337a465a84a31bd90f8e2a6854b205d0f867368ccd093e39aa1ebd1950ed50f464e58d5485430a847b443cf9e1a264a0c4c72b03110f36019801f04910ee67ce85491f490d1e1a38170875739c4735849b1cd90e96043822d15350c6618c8a32873722a41eb84a30952416a1ccc1530c2902ee05d8992872f10b410f8194817727640ae8ad70176363c4bd438f8dfe14ca1c6c4dd0d590e260028c1b056a395a1c2c74f0e6e06263978733118102ae06d86b50fba02ac279818886f3016c08e435f8f8a215c29a435b86be307a0aac63917fe10f41ad415395021d4c0aa40af815e054a1bbc01d0062119c52c437194ae3d340784343812e1fd212bc0330686095c475431da39246f2058c0b1192107ce05986b5195a07cc4b241f98e5629fa0f9c1f903e61b0c059831d195a36bc14b80f109da210c05f857111c612c442c42a38ebe0d142e98f2a84b30a8c453424f84b2093c878436b8662087c1b142a3854624421a2c027068a06b41a2836b1b4230644d2436b9b4225aa131c23104c628544f4436595021d4c063876a84c7009c1318365035a285456f4365804e098c1b243678ea6364a1b2cf3506ca0d9c66d81430eb61d0c5f8436795ba370456f4365942610bc51643639d22341423b4263804e098a1b0c73b0b3628442ca426386c23cd421c81ad0eae098c53d41ad9e6a336c0d6875e84c719e413143619e6a1d5c21c8a7b0eb619e4588435f8d6e0a521adc43917810d665c5868086a322543ad4345956a1d6a1a0c1150b190b2631c82c8867f1cec8d9433d8c66101a19dcabb14d50ce604a85128657133c4664329820a1f82192c2b913450b9e13282e6864327dc6174313838204bc48243118dde1dbc2ab83aa861b2b943b542e9853a2222167c86f14fe1b4212ac29d0c5608d4499801f00463e240bf87311496) (q (ReplayFast.packedGroup 6 0xc0e881d503ae3bd474f8f9906fa423219dc50f1d522472194cfa5039603cc0f58fa50396078c7d0853f0f960b0e41a860681ab078c7d08fa50a7e000c0798109021a042c68d8f931e5201a406a89e71f320fc416e81ed0f9633d422440d582163ca408480f31d3e1b6c3e7916f01a908360298348833b260477a411380061cc4396873301b6320415682b11b3e3e3a06acd1b00ce46fa042c4b72181010629d8f9e8017120477a4009889e1102001cfa500163e740018dd100823ca40888009010a3e7a004c1111a3600f400481e31f4214fc0338c59022e3e4c0888d1b011601bc0f18fa10a7e019c07980dd01b2141c28781c91f363e3c20d82d909fe1a2c06a9157235e469477f81d11d3e205477a40d585620b64037828f212e080c7ab894309be10a40e881d51dea04d474f40418012022c03781e31f4214fc03380f301ba072c0208011229a469441180cd22ae15a468d85070a16143c0898f9f1f363e4c02b84d107a5010600481e31f4214fc03380411a36044c7c982dd05b23e647c780d5104e20948a5881b0f2608347cf84130a162e7427784e30b9a3bd42f58e9f07660672106c1e31f4203cc06d86a5039225047ab820d1cf209bc15683b309d2029a0e4c5070a1e2bf420d8f9a81ab019c0f18fa101e632042b4856f0a0e142c37880d51f3d01060e581e31f4214fc03380f301ba033441388390ad2141c285850f1f3e3e6c73b923c8013078c7d0853f00ce03cc7d380091f26044c68d80411f3e142c2b480cd104d01067d380091f26044c68d81171e5201bc03381e31f4201040e484eb124107260048f93022e3ca40e581131a36078c7d0853f00ce03cc06e86cb085e3e6c0668827107215a430385070bd648f2066c06709bd0106794808b03c63e8403380110f0a12c2004c08b00de078c7d0853f00ce03cc16f883b1046210467a81d50921000e0058f9d00de3e9403381e31f4204340858f931e52000c7cf809100123e9c16f86f3065100267cf81091a36078c7d08fa500ce01040048f9a808314fc021892a80133e7c209809102163ca40e5810d1f26042468d806f03c63e8429f806701e6037406d80091f1e0b645fa87830652452c32686f109061bbc2e282511f461334073400980ba3e7c0858f29021a3e4c0848d1b03c63e8400480410586191c22540419a3601047ab40098826024403781e31f4214fc03380f301ba036406d8c810f0a1e3c40681c91056474c2418f990ade19342e686f10dde3a7c3b486a31175000e0858f29039604347c9806f03c63e8429f806701e6000c3c2878f22de20344158bf5019a15a441d8f8f0816141c57e8fa68007042c79481cb021a3e4c03781e31f4214fc03380f31902000c2b4856f1076141c3788fa701aa3e3c5fa80092296033206acafd10be1974530400982163ca40848d1b00ce002400640cd80ce078c7d0810d1f2620ec7d3853f01e615a42838a3b0ade1bc40858f290396042468d80dd01b23204241884b0b9a193474f885f1f1e25cc41886070bd6109c27e8735006a1d4c0bb400382163ca40848d1b03c63e8403380f3000604347c980dd19020b7416f82d91f323e9c7c786a5019a13fc3b48a60819b042468d81e301aa3e82005c1e31f423e94005833b1f3e10840668dd10212043468d8f9305be0b6420e8fa71f1e209c57e916f01ab148c23b40cd9f4a002c19d8f9f00ce03343ca879b22de20ac20e8f93022612c2066cfa500160cec7cf842101aa033468d811302223e4c79482df05b23e9c7c78afd0d4a141c8638941058a3d5c7278ecb041a2caa275c82709bf45bc49c40cd86763e7c06681e31f4214fc03380f309be1e143c78835105615a42838e77213113a60d18ef489bf019c49c433b83c63e8429f80670676209c412916f10361e4c26f8f93021a044c2588dd089bf019c0f18fa105ba0b647cc8f8f09be37442748f9b1272362c68d44e98e1224742f585ed033e2ed477a44df80ce04244ae8d1a88ef3c5c7cd433b80ce078c7d080f30ad2142c2848dd11f3604347c982df0675002e0f18fa11f4a019c0058dd1021204340858d1b1f2611dc41d841d1f4e3e7c06483b11f3511de68d8f2903c63e8403380f30005112647e8ef4800701a4413882322de0044001807c883b019c0f18fa110763ee47d3400b83c63e847d2853f00ce03cc06e808b00163a7c03581d510821e9c411883d0ad2141c287850b1f363e7c84c85eb0c0a171c6de8fa28017078c7d08fa50a7e019c07980dd01b603540058f290222415468d8f93007a01f462c878f0a1e20ac7cd883b067703247d340859a3600f40f18fa10a7e019c789400b8116078c7d08fa50a7e019c06d833b1032004403480010016346c0898f93010a3e7c285829909ca0ab415a82b10d163d5c73c8f8e810b01a468d80850f890cee03381e31f4203cc3c288230ad2143c2858f9b1f3e1f1425c8e1f1a35019e0f18fa101ba12640338fa3094e12847cd8c9f1f39019e033849901a2019c06e8fa7067636f47cd4371834e3d9c564433b83c63e842a080f30952346c08981091f263744379850f11460dc2033c49903c63e8407981071f3a044c084811100de14f424d8f931ba23ca47cd808b00ce1e4c19d8fa705be12bc8d2433b9f4a044c7c981091ba2015c0f18fa102223ca4033879122ea10743cd882b0a7a) (ReplayFast.packedGroup 6 0x5c211cc5e3036f000c00541898006109c78b91c922b5029655985e30015000e000819f000637440db81b51e523bd40e281891f3608e47d0810503d61f3c8b78f171a360f4c0528fa287a7000c6e88239036e2a3211cc1891f36000c6e881b71e5206d477a81c5033e000464082391a36010c07e81eb0f9e45bc03e849911320f167f38551100108e60018dd100b200047838f9d03123e6c4588fa3000637440db8f29036a3bd40e28059033e32041b78f93020607ac3e7914b09e506260018dd1036e3ca40da8ef5038a01640cf81890472425468d4239990203f40f587cf22de08e47ab8edf1f260dbe1b78766847314a464084308313000c6e881b71e5206d477a81c5033e3e8408281eb0f9e45bc0c481c91a36041c8df41898006374402c8001031207d60398d1a8313000c6e881b71e5206d477a81c5033e3e8408281eb0f9e45bc0c491be8083141c29180410ad106260018dd1036e3ca40da8ef5038a067c7d0810503d61f442568fa30b7608e2001c189000618520c3c78b1f4a1f44724400383123ca40c38d1b00063e6c64081f51f4616ec26387670a4e190c23041f5833e12cc7ce84a503c724e43c587d116de3e920c4c18700063e6c0cf81b103ea07f477a842f039a06243068fa51f46332c3da91171d0217ac2f690931f3d062668d80f500d2022c7d081e3031214f429d8f9d1f3e0ca625b87c483c73e8468d80f50f221e148ac89391f3e12643e28106831307343d992111082428c89b82d7078a0da41d083ed1f31061e00181e280e712e404340499f4e0b7c7c9401ba12a3e82001c00301f603d47d08d1b00a61742001c19f0002061c7d180031d3e006c458807315663e847ce84990a7a0cea00dc049085a067c0008d1b08f63e843068f29038e1b6c2b087cf0f9a45bc3c989390146126444c85070aa2462c497801b1f25000e0c38fa3009210b40cf800119023e940018d1b08f63e843068f29039607ac3e787cd22de1e4c49c80a31132141c2a88fe72315000e55985e30005061e2168c810ba6061c74f832907a6346c0018b59031216f21e9cef5095624e43c587d110a22b8c7944329891a061e1e98049033e1124409879709e624740518f9d1f42141c2868f9f213217ac1948ef5039a061a194cb770aa2067c0008c8103623e947948feb0a8e0ca42c64449833e42ec3e888450db63bd40d88f28886724e407a84328887020468d443f896e3e6a0b4c80d0f66120c00a81688797141c2918f9f0a760f2a217cae31d3d000e0968053000510a67518d1a884f0004283850f084a3742098d15f00190426099813108323204084441d804e3dea11cc2390f1603f48dd8f5687a7171c7d243c99e2e1e3c41583b106f90ed627689390f16201c2ee437d8f8a3e7a1a4cf170a12103c92e8786865312fc68d430389a63e8a152cf3d0bbd08b6252822c846f12942e4822d9e6224e210cc4bd1f39083e3068f2880370ab415882b51f1e006c7ab420d8792021a0f6c15d02b204cc2de41759c6e05d20a5c06f000208b413c8f9b1eae103402685ab1296203c3e987ab0ef2110c111814a83c73e6c0e4c001045904ee07d8f710145042632d8492819b23fc74f40a78a7e3e92052c05300cd023e287843e808f0004023801f00cf1364043404789b2393c0008ef5034245e49218f571ba209fc7c9846f0cce3e62005c02702b9000e013815e800300046e881091a3601a40868f931f4a029479481cb03c63e84047853f0006019c07980d9008e3e3c00582ad237e08dc3c2878b0f1e3e643e8882b080e07bc4908ef5060a33d2023c069039614fc5fa916f237d002e0008dd10212346c034810d1f263e940528f290396078c7d0853f00061cc4396873301e6036c6408219054a367c1d78ef51f3202341f88e3e80033e940528f2903c63e8429f806701e6022c0668569104a208c41487930fa2002c0f680a30002011c01e80111eae346c1388f930606029a005c13b1c9e0294794808f01b2067c0d1800a819b078c7d0850f019a3e6a09dc1e31f423e940528f290a7e019c0798045034e0cec7cd80cd02273aa405140cd811e078c7d080dd0a0e142c91e8f9e814b3e9400180dd01b2036c36e81171ba23e4c09d8e4f019a1f0c05282ad0562044c7c78ef503a2086415281a50246477a052c0cd0f2a036406d80dd0dba37440888d1b007a023c0f18fa101e61edc42480a51f363e7c283923c819b036406d80dd0dba374408880cd1a3504ee0478fa508b63bd40e880030276083c06c80db01ba1b746e8808b0222346c01e81171f26078c7d08fa50a7e019c49c8bed0f0e0b7416f82d90f263e647d38f8f17660ebc15286a5055a21247cf413b81b2036c06e86dd1ba2022c0888d1b007a045c7c981e31f423e9429f806701e63d5c49c8bed056a1e1c16f82d90f263e9c7c78849014a07247cf408f80061ccc2f585f901aa067c0f18fa11f4a14fc00180d90276331c0cb8f99076a075c7c7808f1ba20424086810b1a363e4c794897307e21f445ea408f800603540cf813b01b2065c1da8f8f011e331c7cc82e31f4a075c1948d1b02223ca40d3820d1c9d0ca60f18fa11f4a14fc033803d20c90356001806701aa37441948f290222346c1a4837d1d3e107474083d31de9107626f87c287a7045c7c981111a36019c089890286fb04dc47f43499f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x5648e87950f5a03ec022808f002a051a09dcfa101f6000c7278045050e3e8c09d8f9b094e16ac48e808f0f2a00540e1413b8de23e8407d80031c9e011417b82c508320a1c7d186f11f42000c727804501ca3e9429f813b1ee6141c68d909900ae12e4337431d89721f12162c2870006393c0228fa11f3a14f47d184a10de23e942e283c71ee6134468d4287850e1bc47d080fb0006393c02282c51f3a130c3e282f79f3e142c29d88a301450b163788fa10006393c022853d058a3e6c287849b02750b160e482878de23e8407d80031c9e011468d847b1f360a1c49c84330f1e142c4158f9f05323e7429e856e853312d43e242879f42346c23d8f9b0de203ec08380e508323e7c23e91590a16228a0e2c60d038a3ca2125cd1b1eae10147c942398a3602e410741af970206ba116c60d1f4508660e88fa48313071c0018e4f01ee0dc2060c51f043237443cb87d101ee000c72781a7038902e67ce854f000232040c4822d1a3613542c68fa5018237440288d45017108b60c48f9d0a9e000c727800100f203f40db87850f161f440e2819f034e374405b886710c2008c44c84ff1f4a100c74f81df131e42344db829d10f1071625781ea836f000c6068e4e83133e740f280031c9e3bd409181a1038a062468d803f01fa08b43e787cd22de445c03e8185036e2262116c1e51f3a062468d80fd0006393c77a81c5034207aa0c4cef5000600047d281891ba201440dd80b68433000c72785070a3e0b146e841f585e60bfc7c9919d1f31073e20d805709961c120dbc5eb2125068e7828f9c8183153c04c80031c9e000402281a31e5218340ec8a1905ae06dc06081d703aa3e6474f82f700f61c3409a8f8f1f260ac40e780a1033e065c1ef922e839f3e3c7d180030f2a1e448a5917512323e6c20d90931bc6146c7de868b1662425c7c18f56836f3e8c045854f0132000c00081b701ea03e468d8f93001e1c5c3048f9b0836424c6f1851b1f7a2cc464a41b78b8a1524037914d1d0a452c2f5891921263e6a0d1c08b0a9201bc0018e4f0002072c07b81a7221e07ac16b87cf136e44c40ef8e9f0b9a23da0c4c0031c9e0114045854900de048c0e881a502d63e8c3068f2901ee21442b0910f0f9a0ab416b9117030a0efc2f583a1050e172c5678f8e82d7000c72781230a9217145d685eb21263e6c0b0c9191aca3a220adc5cd091904ce00080971f4a000c72787ff0aa63ca4410810303963bd40d085ed03d636fc46f40618ce2245200dc01b083212dc029c9150d9e430200dc01b1f363e840298d1b098617a433b83f480a7010c01e8f9e80873c5c8e483b0807b13043e2401b9f363e8400d8f9b1f423e8c25380031c9e16ac26289c28037346c78b83c90f1e20ac1d88bcf1f3d000e01e80431d3e000c5718616800701847ce855100a643040308f9d003600f400184230b7a2faa029c0610431010e021803d003604cc2de81b6808701847ce801b1f3600f47d180030086129c2558fa11a36014c01381610b7a16747c2404380863e92098c053004e0562021c0431dea00f47d180030b8e332c3de88330bba169c0054043803600f4001804308b61f047ff815a80873e940ea803d1f46171c0308f9d00363e6c79486110312346c021810902621e143d98da102d5062625f83c682b705740ad805f0fb10426021800c814f100c7d24061836e006c01e85a71f3610347d1849d0bfe3e9200dc03d1f46000c0308f9d014e3e844338dd102123e7c00d8d1b09da08b200dc0a7003504260538fa100c23e7401e8fa30002042468d84a5000200f40538fa10212346c20d851b0006219c6e880611f3a24e43c588070312169c2648a92831300f47d1812d89da1772084c41b0a36424c2658a9312b219ec15f40a780c206dc2d38f9d007a3e8c25080a71a3604041e9803d1f46128408483b51ba1029e7ce803d1f461284276808589a20f1a039c0fb0ad10186030800103ea01cc2598fa080e701cc6e88419014e142c7cf85550109029e01e8fa3095a24e43c7882b01ea029c2b44073807a3e8c00188671f4201cc68d8101095a0c74084407380c2000403941098006219c7d08001084a00f47d18101095a0102052c4990972346c08083ca807b04b41258239007a3e6c03085bb0832468c54986bf06bd00f608480010006029468d824b1ba200f407a81891f4218347948fa503960a647cf8545081e14340d18ef5083a2f540e7837d1039073e1f78f9f0006320427185eb090207847cc83f11f263c0c0e7441d8f9e0df68b78eaa8347068c22b4299825a08e43e24189847204b40008003014a346c0c4853b06f904261258dd1025a000400180a51a360ab420e8fa10212126425a8f7f0a1e3e6a084c1091f3e1f140964109883a3e8415680010006029468d824b1ba200f4096853b0532062424c8f9b0b76042220ec001025a32042a884bb03d21d9a125c00100063204491908908490426084841c825b000400180a51a363e7411c812d1f42041c29e810103123e6c2dd824b0a0e15a41e9c429104d092e0c48f9b0202000c0008d771526374420d89391f3e1e3c2859076825b08e40968f9b0006219c6e885bb00c23e943068f29049627340ad851b1dea3b2c7cf81a30bda25d2096c60d1e523e940008003014a346c07e8f9d093e010c03e878508063a7c09691e51502) (ReplayFast.packedGroup 6 0x2640cc411f807a3ca40338fa1020a015c7cd80011f4a14fc0e5801303d6067c3eb80b71a36008c78b84fd01331e142f582c28027015c7cd801b0f9e45bc78b8d1b0132004c7ce40998f96026402b8f9b0f9e45bc78b8d1b22963e9401e8f290036000c4a5815b0806011e0238e9e8133015c7cd849909361f147ce408d9a8a2932033c03d1e52006c83780b8807b006c306801b1f42019c01e8f9c80cf015c7cd80671a363c5c3c7882b0f0a20348b7810100d2029c6e88167023e3a7c47f80c503b6007c77a808d043214f402b8f9b013200048a682d701e2155c7d3823d0d960b7c7c784111f26141c8da411f819a015c7cd80671a363c5c3c287b301cb07c47d240cd8006393c08f81210199019e0538dd1003600040288066814f000c00d8e4f014e3bd40d2860d0029029e04580031c9e031474f81211f4a075405388d305ae03947ce83b90b9a443407a80f90227346c07dc27f1f250396837801a814f006c0628e9f1f4a07540018e4f024201ac04580571f3601340008fa101f6029c29f8f9d0aaa1f1450c849909860b5c87b8442814f126c29e808583e217343de88170db1015e00d80031c9e015c6e882991f3a02147d0801501f6069c0d28f291dea1efc68d81071ab61e1406280a71d3d031609a88fe810b006c14c823880af006c266805d0002148c8ec841b08c62204417401b800604ec6e8805700a2021400d8f9b0a4612e4089401b8036067c04280c51dea3e940e880031c9e048c7d18e890f5248440c285eb218e3674680401b810a04ec6e8805700a2000c00080b70a3e148c2e1801a810b04ec6e8805700a23e947d180031c9e00047ce85c5010a02dc283851f0a463e847cd894b1e422d82042cfa51f463e742e280570006393c0628ef50246067c0b08f9b039e3e84072808480af3e940628ef5027637447d184dd1a36015c7d0851f04ce3e742528183033e05aa0c1c5c50006393c43382631f3616ac1528918828f14946408766818b031430740579a36040402b40c5827637440008c810a9e147c062819f016e218401181458d2a13fa062c1450bea04ec6e88fa50a3e3e8c06288d703b21f5c4338f291a36151c7cd40c5828a000c7de80010276374428f854f1f46393c4db80c5016e218443380231f36098c27f85ab1ae628da062c145027637447d2851f0a9e3e8c04c84dd0366063c79481cb018a13fc0a38d1b01fa015a0a3c68b05ae01445268039055a0a5c1018d5d1f1e0a3c35c81f4818b000c727840b083610847cd8f9d0b5612742e280c4828b04ec6e88fa50a3e153c7d180031c9e48fc84c84fd1f363e7420585ab093a17fa09dc13b1e5205147d2413b89ba051c09d8fa4828f051c21087ed0c1d051e00181471f36073c30741479f3a3e8c0c1819d1d3e000c72781471f49067600081db0419060e26b860e828f2fe485e8918828b137409d80031c9e3e8c07b81cb034e00540f581cf0f9e3e6c8a58919034504ee68d80f500af3e8c7cf80990006393c68d803f0002015c7d084ad0a7e01f43c2878b0f1e20343d9883f100e20ac5fc85691d3e141c0a2813b1f3624647ce8b772132340434585eb0c9a197c0968fa701e20b5c3694145901a3e7c2aa85571f3a3e9c2e284890ca21d6c2f0413b9f46015c7d08d1b095a14fc0018e4f007e01f43c7882b0ad2141c3c58807247a17ac7de813b08c21f147ce82310b8a178209dcd1b1f463e8425680031c9e00fc03e8785106a14fc25b8f9d0b8a180a096c0031c9e076c0ef819d1e51015e7d180031c9e346c01f8fc10f0a203402b8f9b1232099c7ce405780ae000417a408f9e6201f202bcd1b00ae3d5c00086f10e1e16043818f931f4e03fc16f8edf0f1a1fdc8a7830f1ba20ab48ec405799023f9c32380630006393c01f84c900020bd47cf809100ae163470a846116163b944048db50aa616b47ce8fa70b7e05c43068e9f1e5209cc0e38ca51f25015e640888c802b000c727808f002a04ec7d080031c9e011404d808b0002060c7d181af01ca015c68d8069086624e448185070f0a1e1c15687ab028e05142d385a9069a04b47ce81c31eae092c2c8834f044a08841768775065e10540f184610cf21a1c71b89fd0e8a1c7a0f1c2310cfa072633f89d08387191c672412d802a0ca40d74057802a06bc18e80568227106c337909880af3e840c18fa3035e03940018e4f008a3e7402b81470f6220cc09640578226141c00a8057035e106c2d384d108c5044e7d08f9d0a7a060c7d181af01ca03ec0018e4f008a044a072c4a101ca3e720d7c1831f4600547d080fb0006393c0228f9f0a16028c3cd882b035e346c0e184a11f3a429413f80c91f261bcc7d341c38006393c0228fa11f3e142c07d80a30f3620ac29d8568835f12b421941839f4203ec0018e4f008a070c68d81831f3e3d6c8ac41838386346c00a8fa101f6000c727804501360a647ce8107071610cc48187850f0e141c15687b324221eac0a385a703c63ca47d281f11d3e23fc47e8033129a04e477a81d1030617e41d081af1435070e0e480159f42000c72780451f3624743ca87ad002a126c7ce81c3028e169c00d40159f423e6c48e87950f5a000c7278045002a169c0e18145050e006c7ce4287923a1e548d6914b0f22143c045806f081a059c2208775044640d20e1c0031c9e023e09081230921)) (q (ReplayFast.packedGroup 6 0x490a008c05d06dd003628380131f3e001c794850b0a1237447cd805d10aa11c40cf8ef5039a000c727812100263e7c00687b5222e06142f68fa4801b000c727812101ca3e72003c0011f4a072c0038fa1003604146e8803d1f3600442838d77033e07ac3e78047000e006c6e8803d1f360044283805d001a106403084648023001c00d8dd1001a0044034807e80233e940038fa1020a004c7cf8545039602440018e4f008200448a691a5221e1e043e5913122ae067c0d081ef1dea011c003801b1ba200f47cd805d1f42004c7d280031c9e10640338e9f17f2015c7d18fa71b7a1bcc0768f9307e61e24239847480cf0004003801b1ba200f47cd805d016a0ab4049813519c2263c01c892907420ecc101828d1f1d010601e8f9b001a010474f8079008e14bc7d382df00ce3e4a023c00d000e006c6e88f9d008e490c083404780263e7c209916f2296001c7d081050006393c4ad8047118a346a03cc0070036374401e8f9b00ba024c7d28fa1020a072c0098f9f0006393c00087cf104e07ac0f790a5033e068418280b51dea3e4c16082c7026a338411992510bed0106003801b1ba200f47cd8fa51f4204140e580411f26019c7d3805722621f3c0f581ef033e11cc17183f280af000c7278121007a3e6c00680571f49019e003801b1ba200f47cd805d19020b947c784e1236901060018e4f024200f47cd800d1f4a001c7d0810500263e7c2a281cb012208447d380410ada209c898805783e214bc7ce40418006393c090803d1f363e940038fa1020a072c18281ef01921f3c7ce913103e100f60068007003637447d080131f3e010c03f400d9f4a001c7d0810500263e7c2a280031c9e12640208f9d001a3e6c026840f0a12010c2b48d1b104e130c8d68b351f4500360208f9d0932001c00d8dd11f4a3e840e580031c9e000425c8d1b001a029401e40418932001c00d8dd11f4a3e8408281cb00263e7c000841300ce3e6c02b8fa30b8a256c409914b0fa20102033c0131f3e104c7d280071f4204142a28509008615a468d8827008e452c4ad40578932001c00d8dd11f4a3e8408281cb0002133c21487cf0083209c02081ea807b067c6bb40079f4a072c0098f9f0006393c0338f9b009a001c01e80570932135425d8d1b1f3a03f403e916f0161015e0338f9b1f4a072c0098f9f0006393c02b80791ba1015e01e8067011e3e7402b87fb1131015e00380031c9e019c7cd804d1f4a072c0098f9f00ae02c48a5916f00fa2e740238d1a811f000464083c4811b15443b380838a5607a47e4407fa486346a03cc50d082d015e07e8103022500f67d180671f36004c7cf80031c9e16ac7d2807f1dea020c04885450396001c01e8d1b00ae023c03c85eb19c2170c1e3849d1f3a15440cf800119023cac7f3827f0b1a3e4c4218103221e24dc47d83071155020e0098f9f0122019c7cd8fa50a8a072c003803d1a36000c72785ab081e126425f85ff1f3901e60098f9f0122019c7cd8fa50a8a072c0038fa3007a346c0018e4f0b5602344168083093201e42ee40839f46023441680031c9e004c7cf8fa500ce3e6c03f8ef5012215140e58007007a346c2d5840f0002320402b808f0afe177441b849d10363e7427185510a0e1434041408f83be004c64085c5211a3e742a88f2d092a108c85585f7045502360098f9f0122019c7cd8fa50a8a072c003803d1a36103c0008c81101a206441a891909c615fc7ce85070a1a01e42a880838b1a02346e8407f824606842f68e890612237a003c0071a363e9403f80790002011c7ce88691e59011e7d280030b8a056c2e680471f4501e625f84d51f3a17147d1400780fe3e9400384bd1f3a1714181400780f2019c00980011902020c44c8551092a012432f918b0cc63e9c003864f05d60b947cc8bb31f1d020e0338079016e030c0018e4f1f3601347d2807d0f161f440418f9d1e5a108c0e285c1033e009c1ba40838006393c02680c300fa1e1416b80131f3e15140008c8f0806193474f80831f26023c04b85530e0e05ec07340979f4e1b2c02489ce811f004c7cf81df186a04b203fc0c30006393c0338f9b009a004c7cf807f1d3e025c68d809901723e7444c808e81730b5c00085511e5a12540188c711f32197c1758fa6816f346c7cd80031c9e3e8c2d584ab0b86270a04cc0031c9e019c7cd804d00263e7c7d28545093201f43c2878b101a201c36c8f9d097644947d1409780fe3a7c07d808380020b7416c82df1f323e3c7d38097010501fe06582d700263e7c0338f9b081e000c727804d1f4a15140e5809102422b243be87b5103601fc68d81891ba202dc04c8f92816f014410180131f3e09c47ab82071f1e0b048da82a70a0e1a2c272409980263e7c16e82d905be3e647c781331f4d01fe85d878b036d012638787030091019e84a8d1b01fa000c7278067030e3032006c03f001a45c44a940678006393c0cf81a710ce374202bc0031c9e3e8c2d580131f3e3a7c090924300ae3742020c19f008235da02bc50d00fd00f603484ab01fa43dc084401b8006393c0d380148027000c727801b007a3ca40098dd1034e005483780131ba200f479480031c9e069c00a801b018202e2009c147007a3ca402b8f9b0006393c00080671f42041408f80ed0a723e9400981cb03d6067c0d087d7016e3bd468d801f1e2e) (q (ReplayFast.packedGroup 6 0x18439086691e3e2fa411889ff00d646044da406b962a01ac4cf406f94ba45dc537400380de00fc30a804f01be162400c8c29142238dc15c8769000601842cc8abb0d32021a001c615009e00fc06f810f037a01bc2fa8589003230a4508818f1c6e1cdc7ae80030e6a00841a5406f8c2a013c01f80df0b12184c08d915510ba0e742f4403f809e0ae407780dd01da01bc30a854f0ae6154c01f83a680df1b3c076804f1c6e0ae40fe83a70a9e155c093860f0ee2009c395872107f21d9c1fe83ff0066007c03c90bf00dd01e626c803300df1eec00f80330c8a0922027ce37057248ec401807900de013c03f85f700fa03b42a786cf09f2155c2aa8cdf197a065c0b186150ee2009c019801f07fa11c41ff88f50f7208fc2f482cd093209e404282a31dd6020c002408595ae010c041c0a7199a39d44648e6c80fb0ae403c806f009e17dc91d807f00fa1a54390876f0ed61fcc47786a506461854087922480df01e4401923b005622b40c5806f07b6175484d80850bee48ec4568079031601bc1ed82b91c6e020c16988470baa00643bd8a11031e02343b2873b08cd023634a8a28810f3d3c27f40859e5648ec4568079031601bc1ed8083062a45542ea859b2461020e0fc890880ff0ae4056908880fb0ae403c804f0bee13fc01a81971856036459c85930319013e39585a3009e1dba03cc5f90bf60c3439285a12116155c0a2406fa306053418a406b8d92187c42e84dd0d1d01a62ab885c80bf009c00983cf06ad01662e98f2b0e7605cc02c84550cfa19ec931842d046201244ec89d10a32281202cc5d302e6170c7ff85bd048207b439787330042091402f8059046206542818129055219f4501804900a60a2c6ee4013802600544ce4013802619f44d0401580262684343886b002626844cd8995002a2664033c5e512d9006e573859b1f12006c67440138eae004a030c5e90c2501762bc802f05aa015e190878880a7053c50140518ede279c39a404993b2374c4bd404783fe07dc04f86cf01e1010e56b8b1c808306f424b810f010500fe3b5824f007b1cac167402d8476059200dc059025e06d40ac4015813a26f2009c99b142a2682008c03700460922006cafb1aad002631f80078ed60bfc3b7400382be0702000c001001a10fc0018e4f000e3e8c2d580111a36004c7cf800d000200fc24c8349097a3e82003c00109820032000c001005a3e8400a8f9b0022346c0038f29095608b2000c0031c9e004468d803f0102004c7cf8001002a3e6c20780031c9e004468d803f0f0e1f4c0044001805a3e84006801b2182008c00a8f9b00263e7c0008c810a1a02346e8402d80263e7c00a8f9b081e004468d8101095214242279270803700547cd80111a3600340098f9f0aa2010c7d04015801a10640294011801a004425c80010cd9004600684c50006393c7cd80111f4200547d185ab094e270c00a80030b850056008800d000e3ca400980031c9e000426187bf248637441ec8531004e00544cb819f034a050c77a89d303b236a41d24011800e3ca4306800d0966003425f8551000e3ca40088e9f03b61e62008cfa31f36003425f8551000e3ca464082791eae00447f68dd08023000c727812100d6004c7cf840f009a024400d87790f6a004200dc0131f3e103c28680031c9e16ac026802d088a0484111814900361ea2016c0031c9e201400dc7b300232fe47d2400d800e3ca40018e4f0022003400d90951f3618347d185c30b56276a00dc00d000e3ca47ce8d1b0082000c727803f0022004c7cf8f331f3900360088f9d00263e7c0018e4f1f4200345ce88170f1e006c68d803f2011006e0098f9f00223e74006802d000e3ca40018e4f033e00546e881b31dea048c7d080910036052c7d1401b805a067c00a801b1ba100360038f29001a12640ce810680230044016c0071e5200340ed8003000223fc0168139026e05d409f4011800e3ca400680131f3e000c727819f007a346c01f8011019a031477a860d1f4a3e8408381d10bda0404604401180223e7201ec0071e5200340ed8f9d000205c400f808709b200462768fa2801b3e7474f80110019006e26c9242801b006c00680031c9e3a7c09080131f3e3e74209854300de001c7948091007a2e7402387b510361e4c4a884e50bd61a2c7d285ed1dea01240cf81b31ba2011405180f901521de47c982ad04060a245b88f8e8093001c79481d90932402c0cc40479f3a3a7c0018e4f0242039201ec0031c9e048440990bb01c9006e74f8f9d00263e7c0018e4f1a3600fc00d8047007a2e72023cd1b1f3a001c794810700831294116401b9d3e3e74008c5cd1f4900360018e4f1d3e04840098f9f1f3a150c283800d1f4200447cd850d1ba2006c44c80851f4900f6409881721761e3c74588f68037000c727812100263e7c2a180071e5201443eb8471215a067c77a8fa3039a12742e48e8902d21ea2008ce9f001a3e842838f9d0022374400d8d1b1f4a075401e80f901f500f60038f290036346c3df8fa30b92132c0018e4f0242004c7cf854300de024400088f7221a44c413f80491f26163460185531f4d006e0098f9f003608dc7d1401b800e083a008ce9f001a3e840098f9f1f3a150c0038f290006393c640886703663bd40e680111f26006c68d803f01fe08b425285c900fa05a43c2401b8996) (ReplayFast.packedGroup 6 0x114040878b217604f401f8e0c808b1aac62c8daa807f384c4958dfe807b32ec65c8ca702da330200cc0050056006436680a90f3620ac0398d7119d635a40b68d7a800b00ac0028019007900ae5ef802b000a00f66678cd9198633546938cd0805701140268cb6803303d48978d5a801b00043a9838118e62a0491d800d0dce00241d386991e4d003600084590ea6001c3068c69070231cc34188830dde063c2ab85fb0bee06cc399800d05e20e5417388ea801b3c9c1c08753000e1bbc2ab85f70e662a0422c8c731106063c0b885390bce22cc3b088eb1b22084c13282cd190e17dc399819f0bce3d7439b85d30bd6141c0b9853101ce0cac23f83d107d200ec0518791103220d430381d503ce25447594001801a000439b90df14650006001800d024a269c00c802713fe00ac0ee803d0ed600fc39587210bee17e40748d01085645ec1f680ef05f60804027839f033e00041f18a011fce194c59788d51b2240ac6f4901f088e0cea01ec02b007a003201fc1dd004e000c09289a70ed61cac39085f70bf203a4680908d20ea45ec1f680ef073e013c6a2845f09162a7201ec1dd004e000c4d3923b05fe17bc1f6839f064a2b5c63590de8057009c001800d024a48ec3b787710e561c8436f86e10bee17e431f80e9185600d450084fe801b0064001923b0056003444e876f0ee21cac2fb85f903b200fc0638075007a01744d3868909ae0a0c10f8a031dc627f202ec89d00af009c1cf403d8ede1cac2fb8d0100561dc43b7872b0bee155c01e82d7000617e40ec923b018e269c03a908d09ba1b1c44e80270bd60804027839f0322015c80e836d00ba0f0a02bc00100da364402b8eb71b463abc29f808b03ae463202bc00100da364402b8db31352017687f8b4480af07542a485cd128e3a1201fc00d0ede1cac2fc908d0ee217dc42f8d01113a009c00c802b000603cc0fd81190222042c1cf8689093222dc01f80051ce239647308ccd1c4239cc736808b0a7e0b640ea85cd102100fe56b83451dd5003600c802b03ca000c0ee800d01b6037407981fb1b8a0464088810b08562c9463d8177007e1cdc3a68f5d0bce28cc459831901ce3b6434587dd1f2e3564230873503560b841cd87611216015c1d986a50bf5015e0ea85eb00ae17d444d805d00d6096c29f82751c0621f4158897c80d7226c30388371062445c3d182d91e020bbc90c8e5c80bb07542a485cd0c0e3a1441c82d9229621f44a584a31a59015e6c386210c0e20e441b883122de206c3d182db05b22754177887d0416139c32a8fe104f634c201fc5d3000600fc3b5872b0bf241d43b5872b0bee340476c8003004e0e7c2f586891b76015c0218ad7011639c472c8e611c4239cc7368e750a82017201fc003004e0e7c2e985eb0ed21bbc3ee83610bd213342608ed9007e217c02b804315ae022c7388e591cc238847398e6d0a7e017616c81d51e6d015e1a288950eb100fe1cf85fb07b205e401f834506a100fe56b81a9146900360ee80032476003403d82ff0aae015c1f6400d83ba0064015800314661dac013872b0e5217dc2fc8d0120ea00fc07782fb07ca0e7c100804f0002067c02e860f1b2201bc1568ead1b5e269c46a89ff0bd201ac006849917be356c3c38793014237a43298df280df183c2e980031466009c1cf8d910ed6000439585f71a021cfc03582830d12087c24c8079001a356c3c7882b0eb201bc2458653205620ec7f840798eb627fa035c60f14661dac395832b0b8231da02ec76b0e561c84519802700060e7c2fb873f0056085c90d84d70506004c10f91770eb626d201fc76b0e5617e4001923b007e03c2015c0032476045c015917b03ba1c3402e876b160a080202ec1dd0006155c02bc8b9040100ae08b876f0ee21cac17985f70aae00f200cc67b000600642fd85f703b21cac3b7830b000e1dac83a819104a229a200cc00300321dc43b5872b0bf228cc83a8b31134e27fc33d802b11a60f944018993136a280c2438a04809f06cc5db402b80321dc4001876b0e5617e483a8b31007e00ac023cb331f1100fe0778a650322157a015c019146600aa00cc67b0aae0064377869919b900f691d8a1900f6290200cc55715721ba40b988d5003200ae307867f0bd1006633d867f2435000e91d82b91c6e013c01f800303fa07dc477804703fe0e9c078889d0ede1dc426e86e10dd20bcc17c80270e5617e43e08c2b0066007c01a80b509fe0064307802b02a224c4124845d0cd20e244c982a3154a2a9c6db8aa2805707f42f480890d11006601f800303fa0ae40fb83a7247623bc3b881ff01e21ba43b7872b0bf230ac01a84ff0e42085a001c03f009e0ae4309861500060064519876b061a1dc439583dd01be17dc0cb816318521624019805720d62cc424285e88033000c30a803f0572006406c8c290056367402b802e8057000c15c801901b20e9c06d803f0c2a162c37786990b12184c2cc8f270bd1006600186150c2600fc02782b92476037c48d889d0e5617dc2fc801901d61ba40b180571bc6170433a4019807e48ec2c98003003248ec01f80f1009e037c00186150c260ae4015922300b900ae2698e1480331f7461e86ee8007185400191830ede1dc4179811b0079000e0158615007e013c15c923b07820f7406f83db0b12043c00c81bd02f2000c5198e8d0ed6)))) (q (q (ReplayFast.packedGroup 6 0x27940348a0500d627fc03789fd000640d44c9821f008e0d8a037c069140a019c4f280058c4e200c5748993043e0012035c06b00db19c44fe406b80d22814013897b0026000c583899280d3019c4f2873b004e004c6a2867b13fa0f3c712406792f6009c009806713fa33bc4c9922b06d6320a033c0270026050c1cb40618cf6281202ec927135501461e79176809f19c44ff404d8cf627f2023c73306620d4c0a08bb105261d8a01cc72f0b3e166c2ce804702fe02bc01c4047806e1adc31a829b0d522c0c3564045a2ee004a01fc013218600aa01dc27d103d005600a803b001a08c45e8403b846200ec0a880150ba6098c3ad87430df6225449e8a84802b0054013803d133d005601d85d3004e392c21685c30282336c00a403d835a00ee3ab82270eb61d0433c85d68067009c577402f990a350a015c02b001a00cc4d68019135e32bc0174033803221c4033402f8cfa26c2004c6b7001100ae3438018803733f40094019936a28544d7400f87462624006800f130e10ec6ec86771319003e2f286771cc626344bf83330e8e186c0008b63131500363e38a7a8017078420340099c5e10e430c8294800f1d341354005a0f2074c5104003844a299a000c0011d1a000c5928007000a00040c08aa08007000c000875124761b3c0048b6d0016003428f81c0801b00040018e8d0dda36742e786cf247600bc0f082d28017000491d8b6d000a3a3437685cf154221742fd81e10baa17a2001c0010ce2009c0008e8d00062c940ae80078e76166c7d440038006001c00280011b3a2a843a88b6d00161c94399859b0cea0fda001c0071d96009c0008751000621742fd815d03222c82005c02700023a343768d9d0b9e1d44001923b0bf20784185877b1292006a003c0011d1a1bb491d8a8118e6002c2ea8007000a00042f48aa0800f00046ce8e8d0dda2a0491d8c7300161dec5e4819f0baa039c5088373021e0454550860d000e03cc1b48005004e173c3a8864d000617ac39d859b10ba16ec55d805104361f141a3837b064e035429b83eb109a0b6c04581cb04a644b43ed85490f2635343fe8fce8017009c000861516da1f043ea815c800f045c08d8614800b19dc000d23b0002185400580070e9a227455c80050b1624d40f0800c800b001c00086130ec2001c7ae80010c26179c55c8615247622740058319001e1dec00280f1022a19f423080e70e6e22cc01382d30d2a0f840098eeb12fa0d6493c400f83c20ea470a4007804e00640008615001600143098003247600ac540875318d20e6400780071422175407881150bd21cec2cd87d510ba3e2455d80d7068e298a015c02b00320bf410580d3004e000c1cf80010c2a002c2ae86130e06134c13486890dde094411881951e5e27fc16689bf13e228144e8899308f20c1c3bf402b804e000c1cf8019000a000430a861324761c0c26986890bd200ac480859b10ba3e24007851b212a1fa4141402b81b217a43ea885d1f1207846f19223057d006600c876b0e5617dc51980010c2a002c00286130006134c34485e9024a30f446a401994660e0400187710ed61cac2fc90750bee000430a800b000a184c598804700e1002e2a785530705001600086130c2a3b2c0028003003204943ee802b0016178c12687d480570014015859b001500ae00c8f97000a2c940158737065900ae01580190bee1a6490180050002185491d8a430dd2175400181251f2e3b2c030815918621a22015c0030032049400280010c2a48ec51983810ed61dc439585f920ea0784598816307ca175434440198002185400c8c3d0ae600ac39587210a3900ae00386ef0ed5006600280010c2a00ac3b58553003200ba015c6150e5617dc013801b848230ba00cc0010ede001c3b581e106721bba002c0010c2a00643958721160a17dc013854f0a3a19a400284ff003600ac00086150e5617dc2a788d724761da42f78a27062100ae0018d5f18d9006e55883ac800b18542a786130006049434c8d5f0009006600086152476001c3b58553003217dc2fc88d70672175414f86990ece3c9c39c86888033000430a876b0aa6001c3b7819f0c2622c4765800324761c9439787330b3605bc00c81e1036a06443b383390baa1dec00780f106160a7c5c480f30d161acc34d922501ce17a40138451228e00ec1ca853707d60a8433580a10f2245d484b88e880331c9400086150ed6154c00385fb001a3bc414f400d8006049461e802e800b134c2c64001a476000400281b10bf217ec3958127001100160008ecb00060014006890f0e560fe2006c001004e3b2c42780190e5617dc6808001000a00340138ecb0262000c306839f02ba114c2f18325103e1a2411889d0803300040138ecb00063d4c003876b14ca0574229832506c2006c377400d9eba002a002c001150231cc0b187d50015000691d800108b21d4c639800d000a002459280190bd2166c1b08abb07f21f7404490dc803300046398a8124761d4c0028009074e31a41c0807b000e1b74386800d004e116430688b7003230ac019826f0d0a220c055922504c6012402140198bf21c946398a81074e0e043428ef111050016000800d070211643068369000614e42ab80690dce156436f8a650bf617dc47e819f0bd206cc392824709b21d9c2988499000a0ab433f86c4800b00ac0028019007a) (q (ReplayFast.packedGroup 6 0x52001c67713ba1a0c2f38003043a303c61087470c3600ea001c5e700060e8c07389dd00660b240aa8bf10c3611e43a3803b9a92195a019cdd917e618ec725861906b5000e34185e701ce2774001867707ae00f401f8033044a00ec23082bb203d00ee4ee85e7001d00ce33b802707de2bcc52a8033060e186c7f8863b04fe0dfc08d842d007500fe2f380030cee0f5c07387370002009c7b5827900220f3442c914708020f846a6881f11e218341f58327001240ba01ec21d14622a2a01cc3770af6016a001c74d0ea6269c001402d8326097a00ac0150005006647280191b1a3782015c3130379001e01680070cee2e62003c02d0056001c016c0151735001e0168007004e2b0c5a5833500022e4c28a9258805b00fc5cb802d173600f401c8b99004e0e8c5618a1d14e500f601c8b99007e2e5c01e8b7f12c22e3a01fc02d0cfa2e6a01cc677007100f63438039973600b66d08b18805719f45cb40158ebe00546ce802b0eb608c444a402b80561d6c3a1875f002a009c3a08d9d15f100ae01e875e8053078444e40258ec2207a010c7031465006e10d8df505550066472866b05663d8a004c0f7034e072c89c40058d0e015a001c005004e006c01280090002014c00c89930092000c56b815d0176010c06d80dd017a043428080211cce391c15382af1cbd000e015867b140a0024012801900920014000805313b2000c71988870019000e00189bf0056009c0008025000a01644f880090052006402480531dba090470585e3001a19c44ff849300ed00ae0138005004a002400080290032012402989d9003627f41e785171b9e3b740154019800a0094000805313ea276400189bf1406225c00c880313fa18742cc86bd140a00b42f189ed13fe1b24711402da1220032014c503006e00d4011859d0e450066004897b000626fc013801313ca32341c989aa8013000400c867b140a009400280091405006600189bf004a27644fe8029003210e476289d0803300040028003137e07f401289d900a600640de809b0a2d00660bc8005004a27d44ec8019140500a64fe802513b2279421e802902823f644f84029800a280c4fe8003137e07f401289d9037605e401489e50002341c4fa4029800626fc506809b004a27640158001000a27640298516804b006c00189bf000a009c009802d11da264c0b989fd004a00a2016c003137e009c009802d00720e4c02e403982e6017c016c005140605040138ad7011227f430e873b21120f3c31e402b885a10e46c289d080532244015401b804e004c10f8003137e123c71b89aa8033485c4f84005800a08a44fe4005800626fc01380130c72006c4d5800500320f5417483cf091d001600d89ab000a25ec01486e30ea21db41e08001241227d2014c01b135627fc0138013000a25ec50e89930d6e009c0098599191a279200dc003137e009c009886d13fe28741c98992800b009c31c80691b3a000c4df86b70b32279431c8027112e27fc3cf81f313b1000e00d802d0006281435e8005000219a401489d90b0202cc05f87a5052100a60028a03005227f430e8003140a006c18b88c313c900b601489fd0036000c5028027002625ec01689d919320c5c4f2402d8006281400089f500361a4c2e9802d23de28244f2402d804e0c5c56b40298006018200dc003140a01340028a031326009c00d4003800a280c0138013005a27f401c802913260f3c18380030bb625ec0128018807300b44fe80051406000402990ff0d8e1b2474689fe805300e401386c30052166456b4029805a27f40028029140500e601689fd004e004c0028a030d8600fc49389ab063627fc3aa825d149d00b6401802c8013014c004402d9326001450186711a3227fa004cdb7009d001600489ff000a27640138047008a006444b802d13fa1a2481a8dd90f3e087c1e7842d13ca178c12a80390b7900b600289d9008e28140228019005a19fc4c988a1001900260368005008e281401380130c72276433c8e25001a00241e740478ce627fc0228019000a2764023802d13fa258402840478cf6264c0138013143a27f2022c045008d014634289d0808b009c0098045000200148bb83cf0d6e087c55b89ab04ba2af484c8b0c808f009c009800513b201144fe90c3028227fc6ec89610f3e10b44e88d8513c9011600289d90c4e1acc022821f032a10b433d8a05052a0722002c0050056011c4bd8027002615d419f89e4808f0014023889700aa24fc0288067043e3a5418f836480cf00140158045804e0112028c0050056009c0098051000a00ac00080270026189c0339177043e065421a842d09f5019e31380270026487457440558056009c00983ef08d20cda023c67b000a00ac01380130dae011c1c88050808f011c013801300560cd400089f5240225ea023c3c1241624fa002c02707de011c0028a050cf6019c14e8055079e0d9c7f5805718fd019e0138047000a281423589fd079e1b542364005808e1ad400089f5004e00144f2806700d6264c0598daf057a0c04576896480d7458c1e083bb076e05e4398838d1bf5019e0008047004e225c142829d13260c1c15b9163043e0f3c1e08195046a113412c400580ce00144fe4067804e18e40338069879e40d46ce89fe80cf011c14e82bd067a087c0138013112e08bc38d4047804e004c44b897b00ce) (ReplayFast.packedGroup 5 0x1c30681c10d06015a004c0050e9a001c3b78ab90c1a004c0dc804b012a1dea003c0051466154c3a6860d0bce0ef433b8319000e013c1a04007800a1d343068a33004e000c2f385e50ec2034400486770cfa1dbc00b800d0002003c01b80350046004408e8283000e00b40708c7312d205f400c40178aa6046c06f8016801f00143a6860d077a28cc2a980270006179c2f2876101a2002433b83190cfa2ae43b7800d000214dc1f0887f12fa003c00f85a500360a0c032802d02a6015a00dc37907d60ac4474917d075e0132007c11d07d60ac415a88e908960a82004c74d000a18341de8a330aa617942f3867d0cee11840278318800b0014850800300121a1c006868304fa00740078990802714ac021400f8026003c00d809312d900266a492130026002400ec68700b1006e017801b003a343c15a8cb6803b007415a8cbf093a32e200ecd11093a345200dc01b0956127c10a8f808037227c2528f75056a37e2009c2812141001e000802906b9000e0038003001f09dc85040098412136c0064003800e09e4003823b0bca009c003801b0c1a01144b2815d0002179c3a680591466154c006801d0ec21c0c007858d0236102400180091ab2004c02e814307c100260cd80e1086e0fac19383e11a96002401d400f8036009c00385e50c1a01144b285e7003a0164007401d807a118200dc5e700b2001c022800700021d342f280550bce0034749802508c2018c10286c3071d001e003831f000e006c13e90a08037001c00e80e3003500762f3800d0bca006c00e8031048643040198463004a16343838a3280671b0c4018038801f009c2f2815d0bce00341568761001e0f8200dca330e9a1dbc02186c31006179c00d807b03d2185200dca330aa6156413f85e70bca1184012800c800f00043a6834300660b3402f82d1140e1dbc5198ab9001a17940038fc50aa6156400d861504c22cfc1d98a651d2606fc2308ab30049001e1a180330e9a0b3402f8a070bca2ae4519876f05a2000402d871902ae18541f381e900362afc1aa8edb0b1a00b429a8d7f1c99000e2f28003000d017e341867701ba35cc18c405d92f225dc4b88c7d12dd016e07887151c3500ce34180330bce00f42f2867d00ae00349218461004a016633b88b2801f004c2f285e7001e3baa02bc5e7021e2eac2c64033868625b2002d0a1072a3f1c85080050cfa1d347938a070c1e149c585402d806600b200dc03300350156019840080a700cc09540518066033a027c033236501360198d2a809300cc737404780661eba022c0330595010e0198766807f00cc39a403d8066422201dd0271aaa127c81740338e6e))) (q (ReplayFast.packedGroup 3 0x1dbc00385e500060004013800b072a1a0c33e8257040a3314029861506f61efc17882828017009c3a680050bce17940038a3300160e54004c0050bce001c006874d0ede28cc06880250486490c0018c73004e2ae42f283ab04f209fc007801912fa270465e85310011003e3f383850091002e00683ad008e188c4b18d410049001e00780210002001c00285e5004e0eb4853815d1466154c55c874d0ede18342f3800307ce3c9c90f80410ef6002c01f869706321894362400f800e00142f285e714661d34013815d0aa61834007812f0082010a007c02702ba1dbc0008da5005500264c489871a262612003c009000a) (q (ReplayFast.packedGroup 2 0x3443b78007001a000c01382f100160094921811104860fec03d80c7197a2d0c793400b8f7e0a0c02a8cc480130e54519800b0cb21cc400285e70e9a0344003800d0bca19f412b800904da009420f84610c6e1a5c35080508013002c3988a81000a17942f3874d070e1f8c7d582050011002e00285e70e9a) (ReplayFast.packedGroup 0 0xa867d000e185400080050ec217943a680090cee00b43418a330bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37436 : (runProg 6 (evenMask 217) (s37436,get4 s37436 0) p37436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h110 h111 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,Z7705,(R u1 Z3 1)⟩,⟨(R Z805 u76 76),(R (R Z4898 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1649,Z5741,Z1649,Z1649⟩,⟨Z2412,Z7016,Z2412,Z2412⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5254,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1782,(R Z6410 u28 28),Z1782,Z1782⟩,⟨(R u116 Z2709 116),Z7152,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4438,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨Z1921,Z6787,Z1921,Z1921⟩,⟨Z2908,Z7336,Z2908,Z2908⟩⟩,⟨⟨Z615,(R (R Z4771 u12 12) u76 76),Z615,Z615⟩,⟨Z1386,(R Z5589 u107 107),Z1386,Z1386⟩,⟨(R u112 Z2070 112),Z6884,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3326,Z7548,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨Z869,Z4975,Z869,Z869⟩,⟨(R u65 Z1698 65),Z5780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),(R Z7043 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z268,Z4191,Z268,Z268⟩,⟨Z1064,Z5290,Z1064,Z1064⟩,⟨Z1823,(R Z6662 u111 111),Z1823,Z1823⟩,⟨Z2757,Z7220,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R Z5445 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1956,Z6812,Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z7387,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,(R (R Z4797 u12 12) u76 76),Z653,Z653⟩,⟨Z1447,Z5630,Z1447,Z1447⟩,⟨(R u121 Z2126 121),Z6901,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7592 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R (R Z7763 u28 28) u111 111),(R u1 Z38 1)⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨Z1735,Z5830,Z1735,Z1735⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7083,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5340,Z1105,Z1105⟩,⟨(R u116 Z1852 116),(R Z6728 u111 111),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2816 126),Z7265,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,(R Z4610 u107 107),Z440,Z440⟩,⟨(R u121 Z1274 121),Z5485,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1987 7),Z6834,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7449 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4838 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1553,Z5667,Z1553,Z1553⟩,⟨(R Z2187 u110 110),Z6934,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3443,(R Z7620 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3974 u12 12) u76 76),Z7804,(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5211,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1759,Z6006,Z1759,Z1759⟩,⟨(R u116 Z2646 116),(R Z7118 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4328,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5367,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1883,Z6753,Z1883,Z1883⟩,⟨(R u127 Z2860 127),Z7296,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z491,Z4711,Z491,Z491⟩,⟨(R Z1337 u94 94),Z5547,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2033,Z6859,Z2033,Z2033⟩,⟨(R u116 Z3117 116),Z7506,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4864 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z5694,Z1591,Z1591⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6982 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7712,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5753 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7022,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨Z194,(R (R Z4027 u12 12) u76 76),Z194,Z194⟩,⟨Z1030,Z5266,Z1030,Z1030⟩,⟨Z1790,Z6506,Z1790,Z1790⟩,⟨(R u116 Z2713 116),(R Z7160 u111 111),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4479 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,Z5403,Z1198,Z1198⟩,⟨Z1925,Z6794,Z1925,Z1925⟩,⟨(R u116 Z2916 116),(R Z7354 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z628,(R (R (R Z4775 u12 12) u76 76) u107 107),Z628,Z628⟩,⟨Z1392,Z5594,Z1392,Z1392⟩,⟨(R u112 Z2074 112),Z6888,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3353,(R Z7554 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7748 u28 28),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4998,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5793 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z272,Z4211,Z272,Z272⟩,⟨Z1074,Z5301,Z1074,Z1074⟩,⟨Z1831,Z6715,Z1831,Z1831⟩,⟨(R Z2767 u125 125),Z7241,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4543,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1225 84),Z5450,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1963,Z6818,Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4809 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5650,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2140,Z6911,Z2140,Z2140⟩,⟨Z3412,Z7598,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7770,(R u1 Z42 1)⟩,⟨Z915,Z5047,Z915,Z915⟩,⟨Z1740,Z5858,Z1740,Z1740⟩,⟨Z2605,Z7090,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z309 7),Z4271,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z5348,Z1118,Z1118⟩,⟨(R u116 Z1856 116),Z6735,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2826,(R Z7269 u111 111),Z2826,Z2826⟩⟩,⟨⟨(R Z464 u12 12),Z4631,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z5509,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1995 7),(R Z6839 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4843 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u63 63),(R Z5672 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2198,Z6940,Z2198,Z2198⟩,⟨Z3449,Z7637,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3986 u12 12) u76 76),Z7818,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5218,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1763,Z6074,Z1763,Z1763⟩,⟨Z2656,Z7123,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z4356,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5373 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1897,Z6758,Z1897,Z1897⟩,⟨(R u127 Z2866 127),Z7301,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4734 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5555 u107 107),Z1341,Z1341⟩,⟨(R Z2052 u48 48),Z6864,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3255 127),(R Z7523 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1597 127),Z5700,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6994 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3521,Z7674,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7718,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1669 1),(R Z5759 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z7027,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4036 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5273,Z1047,Z1047⟩,⟨Z1814,(R Z6550 u28 28),Z1814,Z1814⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7182,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z365 71),Z4495,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5410,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6799,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u128 128),Z7370,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z635,(R (R Z4781 u12 12) u76 76),Z635,Z635⟩,⟨Z1424,Z5606,Z1424,Z1424⟩,⟨(R u57 Z2086 57),Z6892,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7572,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R Z7753 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5007,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1714,(R Z5808 u107 107),Z1714,Z1714⟩,⟨(R u121 Z2548 121),Z7060,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,(R Z4218 u107 107),Z291,Z291⟩,⟨Z1079,Z5315,Z1079,Z1079⟩,⟨(R (R Z1844 u52 52) u164 164),Z6719,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u126 Z2800 126),(R Z7249 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5462,Z1235,Z1235⟩,⟨(R Z1972 u110 110),Z6823,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2962 121),Z7428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,(R (R Z4820 u12 12) u76 76),Z679,Z679⟩,⟨Z1485,Z5657,Z1485,Z1485⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6920,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3420,Z7607,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7782,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5054,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1749,Z5869,Z1749,Z1749⟩,⟨Z2630,Z7100,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z316 7),Z4283,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R Z5354 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1860 116),Z6741,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2849 u63 63),(R Z7275 u111 111),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z483,Z4679,Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5522,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2010 71),(R Z6843 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7469,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4847 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1581,(R Z5677 u107 107),Z1581,Z1581⟩,⟨Z2209,(R Z6961 u28 28),Z2209,Z2209⟩,⟨Z3472,(R Z7646 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3996 u12 12) u76 76),Z7826,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5235,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1767,Z6146,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7132 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4379,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z5378,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1903,Z6764,Z1903,Z1903⟩,⟨Z2878,Z7314,Z2878,Z2878⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4741 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5572,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2057,Z6869,Z2057,Z2057⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7532,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1614,(R Z5708 u107 107),Z1614,Z1614⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6998 u28 28) u111 111),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z7690 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7735 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4954,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5775,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7039,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4064,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5279 u107 107),Z1054,Z1054⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,⟨Z2748,Z7208,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z369 71),Z4507,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),Z5433,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6807,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R (R Z4789 u12 12) u76 76),Z647,Z647⟩,⟨Z1433,Z5612,Z1433,Z1433⟩,⟨(R u57 Z2100 57),Z6896,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,(R Z7588 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R Z7758 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R Z5024 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,Z5823,Z1724,Z1724⟩,⟨Z2560,Z7074,Z2560,Z2560⟩⟩,⟨⟨Z296,Z4239,Z296,Z296⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5325,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,⟨(R u126 Z2809 126),(R Z7253 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4578,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5475 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1977,(R Z6829 u28 28),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7445 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4828 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5661,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2171,Z6924,Z2171,Z2171⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3931,Z7799,(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z5203,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z5986,Z1755,Z1755⟩,⟨(R u116 Z2640 116),(R Z7108 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4303,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5360,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1864 116),(R Z6745 u111 111),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2854,Z7283,Z2854,Z2854⟩⟩,⟨⟨(R Z487 u76 76),Z4699,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1317,Z5527,Z1317,Z1317⟩,⟨(R u71 Z2022 71),Z6850,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7494,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4857 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1586 127),Z5683,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2250,(R Z6972 u28 28),Z2250,Z2250⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u12 12) u76 76),Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5249 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1773,Z6266,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7139,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5385 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1911,Z6782,Z1911,Z1911⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7326,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z599,(R (R Z4747 u12 12) u76 76),Z599,Z599⟩,⟨Z1375,Z5582,Z1375,Z1375⟩,⟨(R u112 Z2064 112),Z6874,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3319,Z7542,Z3319,Z3319⟩⟩,⟨⟨Z798,(R (R Z4890 u12 12) u76 76),Z798,Z798⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5722 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7009,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3551,(R (R Z7694 u28 28) u111 111),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7706,(R u1 Z4 1)⟩,⟨Z811,(R (R Z4899 u12 12) u76 76),Z811,Z811⟩,⟨(R (R Z1654 u94 94) u128 128),Z5745,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2422 u48 48) u63 63),Z7017,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1017 84),Z5255,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,Z6422,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7153,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,Z5393,Z1184,Z1184⟩,⟨Z1922,Z6788,Z1922,Z1922⟩,⟨(R u116 Z2910 116),Z7337,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z620,(R (R Z4772 u12 12) u76 76),Z620,Z620⟩,⟨Z1388,Z5590,Z1388,Z1388⟩,⟨(R u112 Z2071 112),Z6885,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3328,(R Z7549 u111 111),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨Z873,Z4989,Z873,Z873⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z7044,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z269,Z4194,Z269,Z269⟩,⟨Z1067,Z5298,Z1067,Z1067⟩,⟨Z1825,Z6674,Z1825,Z1825⟩,⟨Z2758,Z7221,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),Z4535,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5446,Z1222,Z1222⟩,⟨Z1957,Z6813,Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7391,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z654,(R (R Z4801 u12 12) u76 76),Z654,Z654⟩,⟨Z1461,Z5641,Z1461,Z1461⟩,⟨(R u121 Z2128 121),(R Z6907 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7593 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R Z7765 u28 28),(R u1 Z39 1)⟩,⟨Z908,Z5043,Z908,Z908⟩,⟨Z1736,Z5833,Z1736,Z1736⟩,⟨(R u116 Z2598 116),Z7084,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4256,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,Z5342,Z1108,Z1108⟩,⟨Z1853,Z6731,Z1853,Z1853⟩,⟨(R u126 Z2818 126),Z7266,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,(R Z4612 u107 107),Z459,Z459⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1990 7),Z6835,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z7450 u28 28) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,(R (R Z4839 u12 12) u76 76),Z705,Z705⟩,⟨Z1554,Z5668,Z1554,Z1554⟩,⟨(R Z2188 u110 110),(R Z6936 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3445,Z7623,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3976 u12 12) u76 76),Z7808,(R u65 Z71 65)⟩,⟨(R u84 Z998 84),Z5212,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1760,Z6014,Z1760,Z1760⟩,⟨(R u116 Z2647 116),Z7119,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5368,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1893,(R Z6754 u28 28),Z1893,Z1893⟩,⟨(R u127 Z2862 127),(R Z7297 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z492 u76 76),Z4714,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1338,Z5548,Z1338,Z1338⟩,⟨Z2036,(R Z6860 u111 111),Z2036,Z2036⟩,⟨(R Z3120 u128 128),(R Z7512 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4865 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1592 127),Z5695,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u112 Z2279 112),Z6985,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7713,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4931,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5756 u107 107),Z1659,Z1659⟩,⟨(R Z2427 u63 63),Z7023,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4028 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5268 u107 107),Z1032,Z1032⟩,⟨Z1791,Z6510,Z1791,Z1791⟩,⟨Z2719,(R Z7164 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),Z4490,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,Z5404,Z1202,Z1202⟩,⟨Z1928,Z6795,Z1928,Z1928⟩,⟨(R u116 Z2917 116),(R Z7355 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z629,(R (R Z4776 u12 12) u76 76),Z629,Z629⟩,⟨Z1393,Z5595,Z1393,Z1393⟩,⟨(R u112 Z2076 112),Z6889,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3355,Z7557,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5000,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,(R Z5794 u107 107),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z7056,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z4213,Z288,Z288⟩,⟨Z1075,Z5305,Z1075,Z1075⟩,⟨Z1833,Z6716,Z1833,Z1833⟩,⟨(R Z2769 u125 125),Z7242,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4546,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1226 84),Z5451,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1966,(R Z6819 u28 28),Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4811 u12 12) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5653,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2151,Z6912,Z2151,Z2151⟩,⟨Z3413,Z7599,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7776,(R u1 Z43 1)⟩,⟨Z928,Z5048,Z928,Z928⟩,⟨Z1743,Z5860,Z1743,Z1743⟩,⟨Z2611,Z7095,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z312 7),Z4274,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1121,Z5350,Z1121,Z1121⟩,⟨Z1857,Z6737,Z1857,Z1857⟩,⟨Z2832,Z7272,Z2832,Z2832⟩⟩,⟨⟨Z465,Z4638,Z465,Z465⟩,⟨Z1282,Z5511,Z1282,Z1282⟩,⟨(R u7 Z1996 7),(R Z6840 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7463,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4844 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u63 63),(R Z5674 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2200,(R Z6949 u28 28),Z2200,Z2200⟩,⟨Z3469,(R Z7640 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3988 u12 12) u76 76),(R Z7820 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5220,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1764,(R Z6130 u28 28),Z1764,Z1764⟩,⟨Z2658,(R Z7129 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1899,Z6759,Z1899,Z1899⟩,⟨(R u127 Z2868 127),Z7308,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4736 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1355,(R Z5556 u107 107),Z1355,Z1355⟩,⟨Z2053,Z6865,Z2053,Z2053⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7524 u28 28),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z4871 u12 12) u76 76) u107 107),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u127 Z1598 127),Z5702,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2295,(R Z6995 u28 28),Z2295,Z2295⟩,⟨Z3522,(R Z7675 u111 111),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7720 u111 111),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4941,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5764,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R Z7028 u111 111),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4038 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5274,Z1049,Z1049⟩,⟨(R Z1815 u107 107),Z6602,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7194,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z366 71),Z4498,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5413,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6800,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u57 Z2939 57),Z7371,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z641,(R (R Z4782 u12 12) u76 76),Z641,Z641⟩,⟨(R u84 Z1425 84),(R Z5608 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R Z7754 u28 28),(R u65 Z31 65)⟩,⟨Z897,Z5008,Z897,Z897⟩,⟨Z1717,(R Z5811 u107 107),Z1717,Z1717⟩,⟨(R u121 Z2550 121),Z7061,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z293,Z4222,Z293,Z293⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨Z1845,Z6720,Z1845,Z1845⟩,⟨(R u126 Z2803 126),(R Z7250 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4574,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5467,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1974 u110 110),Z6824,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,(R (R Z4822 u12 12) u76 76),Z680,Z680⟩,⟨Z1487,Z5658,Z1487,Z1487⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6921,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3422,Z7608,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3895 u12 12) u76 76),(R Z7784 u111 111),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z5196,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1750,Z5958,Z1750,Z1750⟩,⟨Z2632,Z7101,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z4291,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),Z5355,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u116 Z1861 116),Z6742,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2851 u63 63),Z7278,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z484,Z4683,Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5523 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2013 71),(R Z6844 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7474,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4849 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,(R Z5678 u107 107),Z1582,Z1582⟩,⟨Z2242,Z6964,Z2242,Z2242⟩,⟨Z3489,(R Z7647 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3998 u12 12) u76 76),(R Z7827 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5237,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1768,Z6202,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7134 u28 28) u111 111),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z334,Z4399,Z334,Z334⟩,⟨(R u71 Z1165 71),Z5379,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1905,(R Z6769 u28 28),Z1905,Z1905⟩,⟨Z2888,Z7320,Z2888,Z2888⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4742 u12 12) u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1368,Z5574,Z1368,Z1368⟩,⟨(R u112 Z2058 112),Z6870,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7533,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z787,(R (R Z4879 u12 12) u76 76),Z787,Z787⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5712,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7000 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R Z7691 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7737 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4955,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5776,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7040,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z4103,Z247,Z247⟩,⟨Z1056,(R Z5282 u107 107),Z1056,Z1056⟩,⟨Z1819,Z6638,Z1819,Z1819⟩,⟨Z2749,Z7209,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z370 71),Z4508,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,Z5435,Z1217,Z1217⟩,⟨Z1951,(R Z6808 u28 28),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7383,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,(R (R (R Z4790 u12 12) u76 76) u107 107),Z649,Z649⟩,⟨(R u84 Z1435 84),Z5615,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2115 121),Z6897,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,(R Z7589 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R Z7759 u28 28),Z35⟩,⟨(R u84 Z903 84),(R Z5026 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,Z5824,Z1726,Z1726⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7075,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z297,Z4240,Z297,Z297⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5328,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1849,Z6725,Z1849,Z1849⟩,⟨(R u126 Z2812 126),(R (R Z7254 u28 28) u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5476 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1981 7),Z6831,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4829 u12 12) u76 76) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5663 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2177,Z6925,Z2177,Z2177⟩,⟨Z3428,(R Z7615 u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3939 u107 107),(R Z7800 u111 111),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5204,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,(R Z5990 u28 28),Z1756,Z1756⟩,⟨(R u116 Z2642 116),Z7109,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4306,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5361,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1866,Z6749,Z1866,Z1866⟩,⟨Z2855,(R Z7284 u111 111),Z2855,Z2855⟩⟩,⟨⟨(R Z488 u76 76),Z4702,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1322,Z5528,Z1322,Z1322⟩,⟨(R Z2024 u111 111),Z6856,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7495,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1588 127),Z5684,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2256,Z6975,Z2256,Z2256⟩,⟨Z3500,Z7660,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4008 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),Z5250,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1776,Z6270,Z1776,Z1776⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7145,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4429,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5386 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1914,(R Z6783 u28 28),Z1914,Z1914⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7332,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z602,(R (R Z4749 u12 12) u76 76),Z602,Z602⟩,⟨Z1378,Z5584,Z1378,Z1378⟩,⟨(R u112 Z2067 112),(R Z6875 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3321,(R Z7543 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u112 Z799 112),(R (R Z4891 u12 12) u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1637,(R Z5723 u107 107),Z1637,Z1637⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7010,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3608,(R Z7696 u28 28),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7707,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4901 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5748,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2423 u48 48),Z7018,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4020 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,Z5256,Z1023,Z1023⟩,⟨Z1788,Z6426,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7155 u111 111),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4462,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,Z5394,Z1191,Z1191⟩,⟨Z1923,(R Z6790 u111 111),Z1923,Z1923⟩,⟨(R u116 Z2911 116),Z7346,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z621,(R (R Z4773 u12 12) u76 76),Z621,Z621⟩,⟨Z1389,Z5592,Z1389,Z1389⟩,⟨Z2072,Z6886,Z2072,Z2072⟩,⟨Z3351,Z7552,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7744 u28 28),(R u65 Z24 65)⟩,⟨Z882,Z4996,Z882,Z882⟩,⟨(R u65 Z1701 65),Z5784,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z7046,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z4196,Z270,Z270⟩,⟨Z1070,Z5299,Z1070,Z1070⟩,⟨Z1827,Z6713,Z1827,Z1827⟩,⟨Z2761,Z7222,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z395 1),Z4539,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1223,Z5448,Z1223,Z1223⟩,⟨Z1960,(R Z6815 u111 111),Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z7404,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z657,(R (R Z4803 u12 12) u76 76),Z657,Z657⟩,⟨Z1464,Z5645,Z1464,Z1464⟩,⟨(R Z2131 u107 107),Z6909,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,(R (R Z7594 u28 28) u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R (R Z7767 u28 28) u111 111),(R u1 Z40 1)⟩,⟨Z909,Z5044,Z909,Z909⟩,⟨Z1737,Z5835,Z1737,Z1737⟩,⟨(R u116 Z2599 116),Z7088,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4266,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,Z5344,Z1112,Z1112⟩,⟨(R u116 Z1854 116),Z6732,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2821,Z7267,Z2821,Z2821⟩⟩,⟨⟨(R Z461 u12 12),(R Z4614 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z5497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1992 7),(R Z6836 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7454,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,Z5669,Z1564,Z1564⟩,⟨Z2194,Z6938,Z2194,Z2194⟩,⟨Z3446,(R Z7633 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3982 u12 12) u76 76),(R Z7809 u111 111),Z87⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5214,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1761,(R Z6018 u111 111),Z1761,Z1761⟩,⟨(R u116 Z2649 116),Z7121,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4336 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5369,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1894,Z6756,Z1894,Z1894⟩,⟨Z2864,Z7299,Z2864,Z2864⟩⟩,⟨⟨Z493,Z4716,Z493,Z493⟩,⟨(R Z1339 u94 94),Z5549,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2042,Z6862,Z2042,Z2042⟩,⟨(R u126 Z3204 126),Z7515,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z758,(R (R Z4866 u12 12) u76 76),Z758,Z758⟩,⟨(R u127 Z1594 127),Z5696,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u112 Z2280 112),Z6986,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3517,Z7669,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7714,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5757 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2498 112),(R Z7024 u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4030 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5269,Z1044,Z1044⟩,⟨Z1792,(R Z6542 u28 28),Z1792,Z1792⟩,⟨Z2735,Z7176,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4492,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5406,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,(R Z6796 u28 28),Z1931,Z1931⟩,⟨Z2920,(R Z7356 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z631,(R (R Z4779 u12 12) u76 76),Z631,Z631⟩,⟨Z1421,Z5596,Z1421,Z1421⟩,⟨Z2079,Z6890,Z2079,Z2079⟩,⟨Z3357,(R Z7558 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R Z7750 u28 28),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),Z5002,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,(R Z5802 u107 107),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z7057,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z4214,Z289,Z289⟩,⟨Z1076,Z5308,Z1076,Z1076⟩,⟨Z1836,Z6717,Z1836,Z1836⟩,⟨(R Z2770 u125 125),Z7243,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,Z5452,Z1228,Z1228⟩,⟨Z1969,Z6821,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7417,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4816 u12 12) u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5654 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6918,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z7605,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7777,(R u1 Z44 1)⟩,⟨Z935,Z5049,Z935,Z935⟩,⟨Z1744,Z5864,Z1744,Z1744⟩,⟨Z2613,Z7096,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z4275,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),Z5352,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1858 116),(R Z6738 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2847 u63 63),Z7273,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z472,Z4644,Z472,Z472⟩,⟨Z1288,Z5519,Z1288,Z1288⟩,⟨(R u7 Z1997 7),(R Z6841 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7465 u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4845 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),(R Z5675 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2207,Z6952,Z2207,Z2207⟩,⟨Z3470,(R Z7644 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3990 u12 12) u76 76),Z7823,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5223,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨Z2665,(R Z7130 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z4364,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5376,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1900,Z6760,Z1900,Z1900⟩,⟨(R u127 Z2869 127),Z7309,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z519,(R (R Z4739 u12 12) u76 76),Z519,Z519⟩,⟨Z1358,Z5562,Z1358,Z1358⟩,⟨(R Z2054 u48 48),(R Z6866 u111 111),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7525 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1600,Z5703,Z1600,Z1600⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,⟨Z3524,Z7677,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z7723,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4946,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1675 1),Z5766,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z7037,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4042 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z5275,Z1051,Z1051⟩,⟨(R Z1816 u107 107),Z6614,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7195,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z367 71),Z4502,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,Z5415,Z1210,Z1210⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6802,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z7373,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,(R (R Z4787 u12 12) u76 76),Z644,Z644⟩,⟨(R u84 Z1429 84),Z5609,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R Z7755 u28 28),(R u65 Z32 65)⟩,⟨Z899,Z5010,Z899,Z899⟩,⟨Z1720,(R Z5812 u107 107),Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z7062,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z294,Z4230,Z294,Z294⟩,⟨Z1088,(R Z5318 u107 107),Z1088,Z1088⟩,⟨Z1846,(R Z6721 u28 28),Z1846,Z1846⟩,⟨(R u126 Z2806 126),(R Z7251 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4575,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5469,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1975 u110 110),(R Z6826 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7437,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z683,(R (R Z4824 u12 12) u76 76),Z683,Z683⟩,⟨Z1490,Z5659,Z1490,Z1490⟩,⟨Z2164,(R Z6922 u28 28),Z2164,Z2164⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,Z7797,(R u65 Z64 65)⟩,⟨Z943,Z5198,Z943,Z943⟩,⟨Z1752,Z5962,Z1752,Z1752⟩,⟨Z2633,Z7102,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z318 71),Z4299,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),Z5358,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1862,Z6743,Z1862,Z1862⟩,⟨Z2852,Z7279,Z2852,Z2852⟩⟩,⟨⟨Z485,Z4688,Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5524,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2016 71),(R (R Z6845 u28 28) u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z7476 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4855 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1583 127),Z5681,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2244,Z6965,Z2244,Z2244⟩,⟨Z3491,(R (R Z7649 u28 28) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4002 u12 12) u76 76),(R Z7834 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5247,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1770,Z6206,Z1770,Z1770⟩,⟨(R u116 Z2700 116),(R Z7136 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5380,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1908,Z6773,Z1908,Z1908⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7322 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4743 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1372,Z5575,Z1372,Z1372⟩,⟨Z2059,(R Z6871 u111 111),Z2059,Z2059⟩,⟨Z3317,Z7539,Z3317,Z3317⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4881 u12 12) u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5714,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2339,Z7002,Z2339,Z2339⟩,⟨Z3548,(R Z7692 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R (R Z7738 u28 28) u111 111),(R u65 Z20 65)⟩,⟨Z859,Z4960,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7041,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z265,Z4116,Z265,Z265⟩,⟨Z1058,(R Z5283 u107 107),Z1058,Z1058⟩,⟨Z1820,(R Z6642 u111 111),Z1820,Z1820⟩,⟨Z2752,Z7210,Z2752,Z2752⟩⟩,⟨⟨Z386,Z4514,Z386,Z386⟩,⟨(R u84 Z1219 84),Z5443,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1953,Z6810,Z1953,Z1953⟩,⟨(R u57 Z2947 57),Z7384,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,(R (R Z4793 u12 12) u76 76),Z651,Z651⟩,⟨(R u84 Z1438 84),(R Z5617 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2117 121),(R Z6898 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R Z7760 u28 28) u111 111),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z5032,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z5825,Z1729,Z1729⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7076,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z298,Z4243,Z298,Z298⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5334,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1850 116),Z6726,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2813 126),(R Z7256 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4600 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5478 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1984 7),Z6832,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7447 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4834 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5664,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2183 u110 110),Z6926,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3430,Z7618,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,Z7802,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z5206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨(R u116 Z2644 116),Z7111,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4308,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5363,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z6750,Z1871,Z1871⟩,⟨(R u127 Z2856 127),Z7293,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z489 u76 76),Z4703,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1328,Z5529,Z1328,Z1328⟩,⟨Z2030,Z6857,Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7502 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4862 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1589 127),Z5685,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6976,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4010 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5252,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1777,Z6326,Z1777,Z1777⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7147,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4430,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5387 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1919,Z6785,Z1919,Z1919⟩,⟨(R u116 Z2905 116),(R Z7333 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z609,(R (R Z4768 u12 12) u76 76),Z609,Z609⟩,⟨Z1379,Z5587,Z1379,Z1379⟩,⟨Z2068,Z6877,Z2068,Z2068⟩,⟨Z3323,Z7546,Z3323,Z3323⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4892 u12 12) u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1638,Z5730,Z1638,Z1638⟩,⟨(R (R Z2346 u110 110) u125 125),Z7012,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3609,Z7698,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7708,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5750,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7019 u111 111),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4026 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1025,Z5258,Z1025,Z1025⟩,⟨Z1789,Z6470,Z1789,Z1789⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7158,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4470,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5395,Z1197,Z1197⟩,⟨Z1924,Z6793,Z1924,Z1924⟩,⟨Z2914,Z7347,Z2914,Z2914⟩⟩,⟨⟨Z625,(R (R Z4774 u12 12) u76 76),Z625,Z625⟩,⟨Z1391,Z5593,Z1391,Z1391⟩,⟨(R u112 Z2073 112),Z6887,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3352,Z7553,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7745 u28 28) u111 111),(R u65 Z25 65)⟩,⟨Z883,Z4997,Z883,Z883⟩,⟨(R u65 Z1703 65),Z5786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z7048,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z271,Z4206,Z271,Z271⟩,⟨Z1072,Z5300,Z1072,Z1072⟩,⟨Z1829,Z6714,Z1829,Z1829⟩,⟨(R Z2766 u125 125),Z7232,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4540,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5449,Z1224,Z1224⟩,⟨Z1962,Z6817,Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z7405,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,(R (R (R Z4804 u12 12) u76 76) u107 107),Z663,Z663⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5648,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2136,Z6910,Z2136,Z2136⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7769,(R u1 Z41 1)⟩,⟨Z910,Z5045,Z910,Z910⟩,⟨Z1739,Z5855,Z1739,Z1739⟩,⟨(R u116 Z2602 116),Z7089,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4267,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,Z5347,Z1114,Z1114⟩,⟨Z1855,Z6733,Z1855,Z1855⟩,⟨Z2825,Z7268,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R Z4615 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5504,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1993 7),Z6838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7455,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4841 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z5670,Z1574,Z1574⟩,⟨Z2196,Z6939,Z2196,Z2196⟩,⟨Z3447,Z7636,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3984 u12 12) u76 76),(R Z7812 u111 111),Z88⟩,⟨(R u84 Z1001 84),Z5216,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1762,Z6030,Z1762,Z1762⟩,⟨Z2651,Z7122,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z4340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5371,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1895,Z6757,Z1895,Z1895⟩,⟨(R u127 Z2865 127),Z7300,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4722,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1340 u94 94),(R Z5553 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2049,Z6863,Z2049,Z2049⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7516,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z761,(R (R (R Z4868 u12 12) u76 76) u107 107),Z761,Z761⟩,⟨(R u127 Z1595 127),Z5698,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u112 Z2285 112),(R Z6993 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3519,Z7673,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z7715 u111 111),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4933,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5758 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),Z7026,(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4035 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5272,Z1046,Z1046⟩,⟨(R Z1813 u107 107),(R Z6546 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7181,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z364 71),Z4494,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),Z5408,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1937,Z6798,Z1937,Z1937⟩,⟨(R u116 Z2923 116),Z7364,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z632,(R (R Z4780 u12 12) u76 76),Z632,Z632⟩,⟨(R u84 Z1422 84),Z5598,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,⟨Z3359,(R Z7568 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R (R Z7751 u28 28) u111 111),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5006,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1713,(R Z5803 u107 107),Z1713,Z1713⟩,⟨(R u121 Z2547 121),(R Z7058 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1077,Z5310,Z1077,Z1077⟩,⟨(R (R Z1839 u52 52) u164 164),Z6718,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R Z2771 u125 125),(R Z7248 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,Z5458,Z1232,Z1232⟩,⟨(R Z1971 u110 110),Z6822,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2961 121),Z7427,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z4817 u12 12) u76 76) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5655,Z1484,Z1484⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6919,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3418,Z7606,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7778,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z5052,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨Z2629,(R Z7097 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),(R Z4279 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),Z5353,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1859,Z6740,Z1859,Z1859⟩,⟨Z2848,Z7274,Z2848,Z2848⟩⟩,⟨⟨Z476,Z4675,Z476,Z476⟩,⟨Z1296,Z5521,Z1296,Z1296⟩,⟨(R u71 Z2007 71),(R Z6842 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),Z7468,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4846 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1580,(R Z5676 u107 107),Z1580,Z1580⟩,⟨Z2208,Z6953,Z2208,Z2208⟩,⟨Z3471,(R Z7645 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3992 u12 12) u76 76),(R Z7824 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5233,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1766,Z6142,Z1766,Z1766⟩,⟨(R u116 Z2693 116),(R Z7131 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4376,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5377,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1902,(R Z6761 u111 111),Z1902,Z1902⟩,⟨Z2874,Z7313,Z2874,Z2874⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4740 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1361,Z5564,Z1361,Z1361⟩,⟨(R Z2055 u48 48),Z6868,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7526 u28 28),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z4873 u12 12) u76 76) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1606,Z5705,Z1606,Z1606⟩,⟨Z2313,(R Z6997 u28 28),Z2313,Z2313⟩,⟨Z3545,(R Z7689 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R Z7734 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4948,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1680 u161 161),Z5774,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7038,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4044 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5277 u107 107),Z1053,Z1053⟩,⟨(R Z1817 u107 107),(R Z6618 u111 111),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2746,Z7196,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z368 71),Z4506,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6806,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7377,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z646,(R (R Z4788 u12 12) u76 76),Z646,Z646⟩,⟨(R u84 Z1431 84),Z5611,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2097 57),Z6895,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,Z7582,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R (R Z7756 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z5019,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,(R Z5814 u107 107),Z1723,Z1723⟩,⟨Z2556,Z7070,Z2556,Z2556⟩⟩,⟨⟨Z295,Z4231,Z295,Z295⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5322,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1847 116),Z6723,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2807 126),(R Z7252 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4577,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1976 u110 110),Z6828,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7438,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z689,(R (R Z4826 u12 12) u76 76),Z689,Z689⟩,⟨(R (R Z1495 u94 94) u125 125),Z5660,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2166,Z6923,Z2166,Z2166⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,Z7798,(R u65 Z65 65)⟩,⟨(R u84 Z945 84),Z5200,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1753,Z5978,Z1753,Z1753⟩,⟨(R (R Z2634 u52 52) u179 179),Z7107,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z319 71),Z4300,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5359,Z1129,Z1129⟩,⟨(R u116 Z1863 116),Z6744,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 Z2853 127),(R Z7280 u111 111),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z486,Z4695,Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5526,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2019 71),(R Z6847 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4856 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,Z5682,Z1585,Z1585⟩,⟨Z2245,Z6971,Z2245,Z2245⟩,⟨Z3495,(R Z7651 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4004 u12 12) u76 76),(R Z7843 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5248,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1771,Z6218,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7138,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5382 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1909,Z6780,Z1909,Z1909⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7325,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4745 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,Z5579,Z1373,Z1373⟩,⟨(R u112 Z2061 112),Z6873,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3318,Z7540,Z3318,Z3318⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z4889 u12 12) u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5715,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7003,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3550,(R Z7693 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨Z864,Z4962,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5779,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7042,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,Z4190,Z267,Z267⟩,⟨Z1060,Z5288,Z1060,Z1060⟩,⟨Z1822,Z6654,Z1822,Z1822⟩,⟨Z2755,(R Z7217 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z387,Z4530,Z387,Z387⟩,⟨(R u84 Z1220 84),Z5444,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1954,Z6811,Z1954,Z1954⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7385 u111 111),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z652,(R (R Z4795 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1443 u76 76),(R Z5623 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2119 121),Z6900,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R Z7762 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z5034,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,Z5826,Z1734,Z1734⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7082,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),Z4246,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,Z5336,Z1103,Z1103⟩,⟨Z1851,Z6727,Z1851,Z1851⟩,⟨(R u126 Z2815 126),Z7259,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z436,(R Z4603 u107 107),Z436,Z436⟩,⟨(R u121 Z1271 121),Z5484,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1986 7),Z6833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7448 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4836 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z5666,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2185 u110 110),(R Z6929 u111 111),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3441,Z7619,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,Z7803,(R u65 Z69 65)⟩,⟨Z969,Z5210,Z969,Z969⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z7112,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5364 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1879,Z6751,Z1879,Z1879⟩,⟨(R u127 Z2859 127),Z7295,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4704,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1336 u94 94),Z5530,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2031,Z6858,Z2031,Z2031⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7505,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4863 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,Z5693,Z1590,Z1590⟩,⟨(R Z2266 u12 12),Z6977,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3503,Z7663,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4012 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5253,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1779,(R Z6362 u28 28),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7149 u111 111),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4434 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5388 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1920,Z6786,Z1920,Z1920⟩,⟨Z2907,Z7334,Z2907,Z2907⟩⟩,⟨⟨Z611,(R (R Z4769 u12 12) u76 76),Z611,Z611⟩,⟨Z1384,Z5588,Z1384,Z1384⟩,⟨Z2069,(R Z6878 u111 111),Z2069,Z2069⟩,⟨Z3325,Z7547,Z3325,Z3325⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4896 u12 12) u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1640,Z5738,Z1640,Z1640⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7013 u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3610,Z7699,Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37436 ok37436)
