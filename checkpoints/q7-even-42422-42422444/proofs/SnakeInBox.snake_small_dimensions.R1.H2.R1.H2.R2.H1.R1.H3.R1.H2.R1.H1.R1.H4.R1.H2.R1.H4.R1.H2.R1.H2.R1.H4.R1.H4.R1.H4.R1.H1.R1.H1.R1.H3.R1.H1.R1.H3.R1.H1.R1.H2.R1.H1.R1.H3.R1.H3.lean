import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s13191 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 34088820293674) (lf 69826907979838) (lf 1008908577824047162)) (node (lf 14161191059) (lf 13893181639) (lf 85772108431388) (lf 123153356161100)) (node (lf 87971467526284) (lf 46734747664404) (lf 139648178307192) (lf 828755799856988180)) (node (lf 26391299309604) (lf 55531914428452) (lf 8053981228) (lf 26391299309604))) (node (node (lf 13221601413) (lf 140200686117051) (lf 3244351) (lf 1008911877701107776)) (node (lf 117108525703317) (lf 14698504387) (lf 98966247866420) (lf 1035944469373681748)) (node (lf 88521223381137) (lf 66526426865737) (lf 900805695434719260) (lf 999906881764573252)) (node (lf 62126769446959) (lf 66528037642341) (lf 900818888232075316) (lf 62126769446959))) (node (node (lf 13490135177) (lf 106115624272032) (lf 109955994976267) (lf 954873078876897352)) (node (lf 1237139) (lf 14966972619) (lf 109961364144200) (lf 119854821408858)) (node (lf 12013854883) (lf 140202833862875) (lf 1035926877187244076) (lf 999906876395864132)) (node (lf 1466515) (lf 16040911055) (lf 9371900851529957670964) (lf 1466515))) (node (node (lf 1695879) (lf 55530505150531) (lf 1144034161180262490) (lf 109959216660552)) (node (lf 837756402579759250) (lf 123159329751184) (lf 119856968958042) (lf 139646433427556)) (node (lf 15503515811) (lf 53332220182560) (lf 1035944469373550636) (lf 15503515811)) (node (lf 104465954128038) (lf 679987) (lf 1035926878395613236) (lf 104465954128038)))) (node (node (node (lf 1335443) (lf 105015911211163) (lf 17114579134) (lf 102262635266106)) (node (lf 14161240211) (lf 8486430125394151096454) (lf 10201169964) (lf 8053882956)) (node (lf 14966595743) (lf 117112082825364) (lf 810733699934355484) (lf 882790196339834906)) (node (lf 4228243499) (lf 131407143526599) (lf 837768494790950964) (lf 4228243499))) (node (node (lf 73735) (lf 17114325179) (lf 3342663) (lf 1035933475465379904)) (node (lf 117108525670533) (lf 42336231399437) (lf 1144013271600185396) (lf 1035944470044786772)) (node (lf 123705863938193) (lf 51683154083914) (lf 954848890963263516) (lf 999910180299456586)) (node (lf 12953460881) (lf 1958091) (lf 954862082686812212) (lf 12953460881))) (node (node (lf 352267) (lf 5033746499) (lf 8053424139) (lf 9371900862525073948744)) (node (lf 828746454143238280) (lf 8781650092566125297862) (lf 1144024266716463176) (lf 123152819322976)) (node (lf 8338730055520019054755) (lf 140202833862863) (lf 954868679756480556) (lf 8338730055520019054755)) (node (lf 3557179428) (lf 140203773452495) (lf 981883682867068980) (lf 3557179428))) (node (node (lf 3288473613) (lf 55531042054213) (lf 8053882887) (lf 9371981927318366765128)) (node (lf 1286173) (lf 1745107) (lf 123155503775840) (lf 139646433427568)) (node (lf 11879637129) (lf 123709957996704) (lf 1035947767908483116) (lf 11879637129)) (node (lf 12953526453) (lf 15168323762) (lf 1144013269855305780) (lf 12953526453)))) (node (node (node (lf 1409392645) (lf 104466155389082) (lf 3178761) (lf 900825485301841984)) (node (lf 86321931657363) (lf 110514274869385) (lf 10201530412) (lf 1144040757645852748)) (node (lf 14966841503) (lf 14161600663) (lf 810733702350274588) (lf 882798992432857130)) (node (lf 11879702695) (lf 127008761233574) (lf 864790091213045812) (lf 11879702695))) (node (node (lf 1237127) (lf 1581121) (lf 3219847) (lf 981894675969966152)) (node (lf 7822122132367603810436) (lf 42336164282380) (lf 102264782913594) (lf 1008926170010091610)) (node (lf 123708011454617) (lf 122610245066955) (lf 85769960849436) (lf 122058139484248)) (node (lf 3557187619) (lf 16040878251) (lf 98963563315252) (lf 3557187619))) (node (node (lf 80999653353768227677749252) (lf 15235326147) (lf 98964099989515) (lf 981894677983346760)) (node (lf 50031738724379) (lf 62127843418185) (lf 10201530444) (lf 1035951067651424352)) (node (lf 12148056227) (lf 14967070879) (lf 954873077803057196) (lf 12148056227)) (node (lf 101167217918116) (lf 62129789796400) (lf 1008905280094470196) (lf 101167217918116))) (node (node (lf 11879456905) (lf 117111478853765) (lf 126451354222603) (lf 1008922871206674508)) (node (lf 15944663597068) (lf 1794259) (lf 10201464932) (lf 882806691430170636)) (node (lf 101166882275464) (lf 1892579) (lf 123152013983788) (lf 101166882275464)) (node (lf 12953526425) (lf 66528373178456) (lf 8265042167208377647162) (lf 12953526425)))) (node (node (node (lf 10000343173) (lf 35738356244511) (lf 3293467) (lf 954868682172563520)) (node (lf 117108525670547) (lf 110514207752328) (lf 900818891721736244) (lf 9371927890719907987540)) (node (lf 123705863954589) (lf 14899789974) (lf 864776897073512476) (lf 104465953390654)) (node (lf 12819226795) (lf 57731273498697) (lf 900818886621462580) (lf 12819226795))) (node (node (lf 10268778629) (lf 4362469408) (lf 126454038577163) (lf 109958679593032)) (node (lf 10268893331) (lf 14027448519) (lf 105563317796928) (lf 119854821310554)) (node (lf 2886000675) (lf 120410617757850) (lf 85769960947740) (lf 882809987549134910)) (node (lf 12148170915) (lf 69826572574823) (lf 954862083760619572) (lf 12148170915))) (node (node (lf 81605370723245044590002182) (lf 14161633475) (lf 126450682920971) (lf 1008916275210747976)) (node (lf 102814874558611) (lf 123709085573321) (lf 1035944472729141332) (lf 126451891093604)) (node (lf 1368227) (lf 53332690018337) (lf 119852807847980) (lf 1368227)) (node (lf 101167217803412) (lf 974931) (lf 98963563511860) (lf 101167217803412))) (node (node (lf 14027202705) (lf 116561655931012) (lf 837755302798901276) (lf 116556286296140)) (node (lf 720662262378037388) (lf 14698569875) (lf 126454038724710) (lf 101164465848332)) (node (lf 12550758563) (lf 1859747) (lf 126450683117612) (lf 12550758563)) (node (lf 12416622745) (lf 2089087) (lf 900822188109135930) (lf 12416622745))))) (node (node (node (node (lf 1204357) (lf 34088820293658) (lf 140203773386943) (lf 1008908579166224442)) (node (lf 10403111059) (lf 15503794375) (lf 85772108496924) (lf 1144037459110920268)) (node (lf 4228112411) (lf 14295908548) (lf 85768618213404) (lf 855785094202769428)) (node (lf 26391299309580) (lf 57181383196708) (lf 139646433427500) (lf 26391299309580))) (node (node (lf 11074183301) (lf 12953575599) (lf 3309887) (lf 1035933474257403968)) (node (lf 99516071190661) (lf 119860593516738) (lf 1035926880543096884) (lf 116555749556308)) (node (lf 106113677893785) (lf 66526963769417) (lf 954848888547278876) (lf 1071964475802632260)) (node (lf 62126769446957) (lf 62129454227529) (lf 900818889037381684) (lf 62126769446957))) (node (node (lf 7379382255801213173892) (lf 106115624206496) (lf 116553870049291) (lf 8486457146985404858440)) (node (lf 1302679) (lf 14966972615) (lf 1035937875659374664) (lf 1144034160576168026)) (node (lf 15235080355) (lf 15101321423) (lf 98963563118636) (lf 15235080355)) (node (lf 12550824099) (lf 16040911023) (lf 981883681524891700) (lf 12550824099))) (node (node (lf 1433759) (lf 55531042021443) (lf 123152013983755) (lf 1144024264971419720)) (node (lf 981871590655615122) (lf 123159329702032) (lf 1144034162321113178) (lf 126451891175526)) (node (lf 15503581351) (lf 123710025113761) (lf 116556286296108) (lf 15503581351)) (node (lf 104465954128022) (lf 1859795) (lf 9371981916323250487348) (lf 104465954128022)))) (node (node (node (lf 1597587) (lf 102816351084699) (lf 140203706269886) (lf 1035930176393625658)) (node (lf 7748434236364146507923) (lf 1646665) (lf 116558433779756) (lf 139646433263692)) (node (lf 10671579287) (lf 14295793812) (lf 7822230220953321111580) (lf 101166076461092)) (node (lf 4228243495) (lf 127008828350631) (lf 7379562419573154644020) (lf 4228243495))) (node (node (lf 319495) (lf 17114325167) (lf 3318163) (lf 105561170247744)) (node (lf 117110136348821) (lf 44535388872717) (lf 900822190256619578) (lf 1035944470581657684)) (node (lf 123708011454621) (lf 51683154083866) (lf 1008892085149630492) (lf 111063023288394)) (node (lf 105564995960976) (lf 1958059) (lf 1008905279020564532) (lf 105564995960976))) (node (node (lf 614411) (lf 13356277955) (lf 139646432804875) (lf 981894676641169480)) (node (lf 828750302635278472) (lf 1712209) (lf 116558433779788) (lf 123153356193888)) (node (lf 1351717) (lf 140202833862815) (lf 1035933474257109036) (lf 1351717)) (node (lf 3557179412) (lf 1144045712428351662) (lf 9371927873127721943092) (lf 3557179412))) (node (node (lf 9731940489) (lf 55531042086981) (lf 8053882891) (lf 109959216758856)) (node (lf 18143888236557) (lf 14698586323) (lf 123155503841376) (lf 101164197412872)) (node (lf 828759099600830600) (lf 15101198496) (lf 119854284357676) (lf 828759099600830600)) (node (lf 1515701) (lf 8523817079) (lf 864793391090106426) (lf 1515701)))) (node (node (node (lf 2483134469) (lf 102816283967642) (lf 3195149) (lf 900825486107148352)) (node (lf 99516071190675) (lf 114912455598217) (lf 139648178307116) (lf 8053981260)) (node (lf 1318945) (lf 14899888326) (lf 810733702887145500) (lf 101166881767472)) (node (lf 12819243183) (lf 1071983720075411622) (lf 8486367063997741006900) (lf 12819243183))) (node (node (lf 1368199) (lf 35738356162593) (lf 10200907787) (lf 1008916274136842312)) (node (lf 7822230220957885309074) (lf 43985633050636) (lf 1144016570135068730) (lf 8486511200076538052698)) (node (lf 123708011454609) (lf 122610245066907) (lf 1144000075715608604) (lf 12348883032)) (node (lf 3557187603) (lf 15235375275) (lf 98964100186164) (lf 3557187603))) (node (node (lf 9664831620) (lf 13624729795) (lf 1144013269854748683) (lf 9371927884122838220872)) (node (lf 50031738740763) (lf 62128917192781) (lf 139648178307148) (lf 9371981940512506298464)) (node (lf 12148056197) (lf 17114587343) (lf 1008916274136809516) (lf 12148056197)) (node (lf 101167217918100) (lf 62129789599792) (lf 1008905280631341108) (lf 101167217918100))) (node (node (lf 14026940553) (lf 116561655931074) (lf 126451891093515) (lf 116554944118860)) (node (lf 17594132365324) (lf 1728707) (lf 10201530468) (lf 909828289194442764)) (node (lf 101166882259080) (lf 15504007363) (lf 1035951066443415596) (lf 101166882259080)) (node (lf 1515673) (lf 8121139304) (lf 900822186766958650) (lf 1515673)))) (node (node (node (lf 11074084997) (lf 69823350956091) (lf 3178785) (lf 981890278594658368)) (node (lf 117110136283283) (lf 114362699792520) (lf 98966247669812) (lf 1008922871475208276)) (node (lf 106113677910169) (lf 122059885166742) (lf 864776898415689756) (lf 104465953521726)) (node (lf 12819226791) (lf 66528037642343) (lf 7822320306140008218676) (lf 12819226791))) (node (node (lf 10268844169) (lf 106115691323553) (lf 10201653360) (lf 109959216463944)) (node (lf 10268893331) (lf 14966989007) (lf 954873082366558280) (lf 1144034160576069722)) (node (lf 12013838499) (lf 1826911) (lf 1144000075715772444) (lf 909834883848290372)) (node (lf 12148170899) (lf 62129856897103) (lf 8486457135990288580660) (lf 12148170899))) (node (node (lf 1302673) (lf 15235375299) (lf 116554944118795) (lf 1008916275747618888)) (node (lf 120407060603027) (lf 123709085524113) (lf 116558434009172) (lf 1144040757645852772)) (node (lf 15503515811) (lf 53332287299617) (lf 8053686316) (lf 15503515811)) (node (lf 12416606359) (lf 974899) (lf 98964100382772) (lf 12416606359))) (node (node (lf 1812111379) (lf 12027628456416746422278) (lf 900805697582202908) (lf 1144030862041055308)) (node (lf 87971467575444) (lf 48933972254741) (lf 1144040759390879846) (lf 1071957875780075532)) (node (lf 102266259726498) (lf 57731139018789) (lf 8053882924) (lf 102266259726498)) (node (lf 12953526425) (lf 69826438225983) (lf 1008908577555447866) (lf 12953526425))))) (node (node (node (node (lf 1335429) (lf 34088820228122) (lf 17114710238) (lf 1035930175722520634)) (node (lf 14161207443) (lf 15503777987) (lf 1144000077460652060) (lf 126450683117644)) (node (lf 10805829787) (lf 14295908500) (lf 85769960390684) (lf 101165002719252)) (node (lf 24741830492172) (lf 1892455) (lf 7379535397975390371892) (lf 24741830492172))) (node (node (lf 13221666949) (lf 12953575583) (lf 3350935) (lf 105560633278528)) (node (lf 117108257235077) (lf 44535388921925) (lf 98966247964724) (lf 116556286427220)) (node (lf 123705863938201) (lf 1794139) (lf 85768618475548) (lf 108864000032838)) (node (lf 11215908654132681342992) (lf 66527500738633) (lf 900818889574252596) (lf 11215908654132681342992))) (node (node (lf 106507) (lf 106115221553312) (lf 123151745122315) (lf 954873079682203720)) (node (lf 6789122479188201341064) (lf 16040714439) (lf 109961364242504) (lf 1144034160576233562)) (node (lf 12013887651) (lf 17114603743) (lf 98964099989548) (lf 12013887651)) (node (lf 12550824083) (lf 17114718415) (lf 8486484157588052852788) (lf 12550824083))) (node (node (lf 927837191354318982) (lf 46734412161093) (lf 1035951066443415563) (lf 1035937872975020104)) (node (lf 981886983818403986) (lf 1728595) (lf 123155503677536) (lf 1144040757645934694)) (node (lf 11879637157) (lf 15101313232) (lf 1144030862041055276) (lf 11879637157)) (node (lf 101167016493206) (lf 1859763) (lf 98964100481076) (lf 101167016493206)))) (node (node (node (lf 1597603) (lf 104466155454634) (lf 3195139) (lf 1035930176930496570)) (node (lf 1220629) (lf 48933166964805) (lf 123155503644716) (lf 126451354222668)) (node (lf 12819095707) (lf 14967005383) (lf 810733701544968220) (lf 101166210678822)) (node (lf 7449600047) (lf 130857387704518) (lf 7822284277342989189172) (lf 7449600047))) (node (node (lf 581639) (lf 17114325151) (lf 3252619) (lf 1144019866925072448)) (node (lf 117110136283269) (lf 43985633099844) (lf 954865385785163834) (lf 116556286525524)) (node (lf 106113677861009) (lf 51683154018330) (lf 1035913683048103964) (lf 1071967774337515594)) (node (lf 1466419) (lf 1859755) (lf 98962758008884) (lf 1466419))) (node (node (lf 1155085) (lf 13624713411) (lf 1035926877187244043) (lf 8486484168583169130568)) (node (lf 828750302635262088) (lf 62127843434573) (lf 123155503644748) (lf 1144037459110953056)) (node (lf 55528357404707) (lf 14967070927) (lf 105561169854508) (lf 55528357404707)) (node (lf 3557064724) (lf 62129454063665) (lf 1008905279289163828) (lf 3557064724))) (node (node (lf 10805715085) (lf 55530505150469) (lf 139646433263627) (lf 1144024264971518024)) (node (lf 18143888187405) (lf 14295916739) (lf 1144037460855996512) (lf 738667311682322444)) (node (lf 101166882275492) (lf 1859683) (lf 119854821228588) (lf 101166882275492)) (node (lf 12416622745) (lf 8121147495) (lf 7822320309438543102010) (lf 12416622745)))) (node (node (node (lf 4630814725) (lf 1564735) (lf 3162383) (lf 900825486644019264)) (node (lf 117108257235091) (lf 114362699792580) (lf 837768496938434612) (lf 139646433427532)) (node (lf 53330676293661) (lf 14899888278) (lf 837755299309240348) (lf 882809992917844030)) (node (lf 16040468655) (lf 62129454243941) (lf 864790092555223092) (lf 16040468655))) (node (node (lf 1630343) (lf 4362584112) (lf 10201366539) (lf 109957874286664)) (node (lf 7822230220957683957892) (lf 5302214727) (lf 900825488791502912) (lf 9371954915616207143002)) (node (lf 8264866511433774596240) (lf 122060489244874) (lf 1035913683719208988) (lf 130854232637528)) (node (lf 1482931) (lf 130857051963562) (lf 1144013269854945332) (lf 1482931))) (node (node (lf 10470162573) (lf 14161600707) (lf 1035930175722176523) (lf 1008916274405441608)) (node (lf 50031738707987) (lf 62127843418129) (lf 1008922874964869204) (lf 123153356292192)) (node (lf 98967120789636) (lf 9371954918371161129118) (lf 109959216431148) (lf 98967120789636)) (node (lf 828761849185206420) (lf 62129386946608) (lf 9371954894725486215220) (lf 828761849185206420))) (node (node (lf 11879587985) (lf 109964384813188) (lf 1144040757645852683) (lf 1035944469373550668)) (node (lf 88521223397525) (lf 1728659) (lf 139648178307172) (lf 936849886958714892)) (node (lf 1400875) (lf 15504007331) (lf 123153356161068) (lf 1400875)) (node (lf 12953526453) (lf 8121139288) (lf 8486403096093294919738) (lf 12953526453)))) (node (node (node (lf 13221568645) (lf 11732417495893935505438) (lf 3227943) (lf 8486484164185122619456)) (node (lf 86321931657349) (lf 114362699776136) (lf 954862087250280500) (lf 1008922872280514644)) (node (lf 123705863954585) (lf 53332287332425) (lf 900805694092541980) (lf 909834889216999492)) (node (lf 16040583343) (lf 62129454243913) (lf 8043681235024925491252) (lf 16040583343))) (node (node (lf 110511187435657) (lf 869299194036617376) (lf 10201653368) (lf 1144024264971223112)) (node (lf 10671562903) (lf 16040730831) (lf 981894680130830408) (lf 1035947768579670106)) (node (lf 15235063971) (lf 69825498701915) (lf 954862082686615596) (lf 936856480538820676)) (node (lf 1532083) (lf 62129856897071) (lf 954862084565925940) (lf 1532083))) (node (node (lf 1433745) (lf 8338874188302428700867) (lf 1035944469373550603) (lf 1035937872303915080)) (node (lf 120409073885339) (lf 123159329751240) (lf 116558434074708) (lf 8053981284)) (node (lf 1433767) (lf 53332622901328) (lf 981901273039798316) (lf 1433767)) (node (lf 12819259543) (lf 811091) (lf 1144013269855141940) (lf 12819259543))) (node (node (lf 10134659219) (lf 13490512067) (lf 85772108333084) (lf 119853479051340)) (node (lf 87971467575436) (lf 48384216547396) (lf 10201530480) (lf 828747003763834900)) (node (lf 26941055131685) (lf 57181383442500) (lf 126451891093548) (lf 26941055131685)) (node (lf 1531963) (lf 69826908110942) (lf 102262635069498) (lf 1531963))))) (node (node (node (node (lf 1597573) (lf 32438948806682) (lf 17114710206) (lf 102262098395194)) (node (lf 12013756563) (lf 15503843527) (lf 98966247473196) (lf 7517012044)) (node (lf 12819112095) (lf 117112082825364) (lf 1144000075715149852) (lf 101165405372442)) (node (lf 26391299260428) (lf 4353927054535982596166) (lf 8264979113515059462196) (lf 26391299260428))) (node (node (lf 13221798021) (lf 17114341567) (lf 3162439) (lf 105561170149440)) (node (lf 117110136316053) (lf 44535388921869) (lf 98966248030260) (lf 1144030862041186388)) (node (lf 106113677893777) (lf 52232909840411) (lf 954848889621086236) (lf 936859785516154954)) (node (lf 12953460911) (lf 66528037642313) (lf 9371846808334429126708) (lf 12953460911))) (node (node (lf 221195) (lf 4765294659) (lf 8053424135) (lf 954873080219074632)) (node (lf 828750302635278484) (lf 16040845519) (lf 109961364308040) (lf 1035951066443448416)) (node (lf 15235113123) (lf 15101321375) (lf 102262634922028) (lf 15235113123)) (node (lf 1482805) (lf 17114718383) (lf 981883682330198068) (lf 1482805))) (node (node (lf 1140957193) (lf 55530505183301) (lf 126450683117579) (lf 1035937873511891016)) (node (lf 981886983952621714) (lf 6107603027) (lf 1035951069798908000) (lf 1144040757646000230)) (node (lf 11208532105) (lf 15101313184) (lf 119853479051308) (lf 11208532105)) (node (lf 104465954029718) (lf 1728691) (lf 1144013269855240244) (lf 104465954029718)))) (node (node (node (lf 873787397950718084) (lf 104466155454618) (lf 3326211) (lf 102262635364410)) (node (lf 46732801187861) (lf 114912455614661) (lf 10201464876) (lf 126451891093580)) (node (lf 14966579355) (lf 14967005335) (lf 8486313007608072929308) (lf 101166479114282)) (node (lf 11879702699) (lf 130857387704486) (lf 8043645206227906461748) (lf 11879702699))) (node (node (lf 1122439) (lf 9371810785588751483038) (lf 3187075) (lf 954873077803089992)) (node (lf 6641530511650192507012) (lf 43985633099788) (lf 1008908581313708090) (lf 1144030862041350228)) (node (lf 123705863905425) (lf 50033282596890) (lf 85769423978524) (lf 114361558171728)) (node (lf 3959857203) (lf 1663147) (lf 1035926877187440692) (lf 3959857203))) (node (node (lf 42334217805837) (lf 14161584323) (lf 98964099989511) (lf 981894677446475848)) (node (lf 1269787) (lf 53331750395977) (lf 126454038577228) (lf 1035951067114553440)) (node (lf 55528894341157) (lf 17114587355) (lf 1144019866924613676) (lf 55528894341157)) (node (lf 99517816152213) (lf 62129789796432) (lf 8486511179185817124916) (lf 99517816152213))) (node (node (lf 14026940557) (lf 117111478853827) (lf 126452897808486) (lf 1144024264971583560)) (node (lf 17594132414484) (lf 14295916691) (lf 126454038577252) (lf 855785093665898508)) (node (lf 101166211170440) (lf 6913040483) (lf 1144034160575987756) (lf 101166211170440)) (node (lf 1581241) (lf 8523800679) (lf 8043681238323460374586) (lf 1581241)))) (node (node (node (lf 9463472261) (lf 35738356244527) (lf 3211535) (lf 954868680830386240)) (node (lf 99516339626131) (lf 936859236700815496) (lf 864790094702706740) (lf 981901275053113428)) (node (lf 10625756950164884652048) (lf 14094483606) (lf 837755300651417628) (lf 909831590682116158)) (node (lf 11745452199) (lf 66527500755045) (lf 9371810779537410097204) (lf 11745452199))) (node (node (lf 9740205138888510980100) (lf 4362584096) (lf 126454038847590) (lf 1035937872303718472)) (node (lf 7822230220957885309060) (lf 6375989319) (lf 105563317633088) (lf 119854284439642)) (node (lf 8265006124671624773776) (lf 122060489244826) (lf 1035913684256079900) (lf 130854232637544)) (node (lf 12550840499) (lf 1957999) (lf 8265096207105371308084) (lf 12550840499))) (node (node (lf 10470137988) (lf 15235342531) (lf 1035933474257109003) (lf 8486511190180933402696)) (node (lf 85231410240267290920763402) (lf 62128917192777) (lf 116558433910868) (lf 126451354222692)) (node (lf 1324083581831888902) (lf 1843297) (lf 1144024264971190316) (lf 1324083581831888902)) (node (lf 99517749035156) (lf 974947) (lf 1035926877187637300) (lf 99517749035156))) (node (node (lf 14027071633) (lf 116561454579844) (lf 85772107874332) (lf 116555749425228)) (node (lf 88521223397517) (lf 14698569923) (lf 126454038659174) (lf 999900281742016524)) (node (lf 12550791339) (lf 1859779) (lf 1144037459110920236) (lf 12550791339)) (node (lf 106115288703129) (lf 8121024600) (lf 900822187572265018) (lf 106115288703129)))) (node (node (node (lf 10000375941) (lf 12953575611) (lf 3211569) (lf 1008911876358930496)) (node (lf 99516339658901) (lf 1663051) (lf 1008905282778824756) (lf 1008922872817385556)) (node (lf 123708011454623) (lf 66526963769429) (lf 8486403079600620503068) (lf 936856486981271620)) (node (lf 1450033) (lf 66527500755017) (lf 8265042163909842763828) (lf 1450033))) (node (node (lf 13490069641) (lf 106115624272048) (lf 1035913683047514123) (lf 8043735289215570313288)) (node (lf 1253527) (lf 13893198023) (lf 1008916277895102536) (lf 9371981937213971415130)) (node (lf 11476983971) (lf 15101321435) (lf 981883680853491756) (lf 936856481612562500)) (node (lf 1466531) (lf 17114718439) (lf 954862085102796852) (lf 1466531))) (node (node (lf 1695889) (lf 1613893) (lf 1035947767908483083) (lf 109958679789640)) (node (lf 120409073868947) (lf 114912791167120) (lf 1144030863786229844) (lf 139646433362020)) (node (lf 1892519) (lf 53332622835744) (lf 1008922871206674476) (lf 1892519)) (node (lf 12013854871) (lf 811059) (lf 1035926877858742324) (lf 12013854871))) (node (node (lf 10403094675) (lf 127007083520195) (lf 1035913686403563548) (lf 119854821228620)) (node (lf 86321998758028) (lf 48384216547348) (lf 139648178307184) (lf 828753600833699860)) (node (lf 26941055082509) (lf 57181383442468) (lf 1144040757645852716) (lf 26941055082509)) (node (lf 34638576050203) (lf 69826908110910) (lf 954865383637680186) (lf 34638576050203))))))
set_option maxRecDepth 524288 in
private def p13191 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x33c07f47f1811e107a3f7c39b07e51e8e1cd87a28fdb0c7c19086588107078c085808301c51fae11084088fd30e841e847e7817e0c623bac77507e5102e114840a8fcb023c3f1c11501e51f861c687df87c60c4a3eec36f072a0df23edc08f09091f6617a83e886370bd4060831a8faf086c30447d58a72023c356475987721d623e9c10500c91f4604781ca8f9f023c0e647cd822a1f2e10d82368f930c7418f866085ff0bfc1f0c3e103951f1e18e831f0b49093e0a9824e87df0e5c3d7438787de0e1a3ccc2f1028d11d61cb84748ebf064c3af4333872a09e20cbc10f0665027e04f8798827f065c09f4795829e1e523e2c13106d51f0e0de81e08f830e841fb47bf85d60c0a3dec227080d1eee1f283908d230f9c0f2460587420e6c302439d87460e741d386d88cd319a413386908f730e541d183a10ccd11ce33084730cb90cce0448332816f043c05b47b787d201443dac375001d1ece18f83f08f63048c12047af87da0fca3d6c1a304711eae01a803307210e1e1dc83868f5304541b0477587b6072a305c3e3062d14d617382fc87fb00d401882e9062d0a361f783b907f9090e1108242848f091c146802c80c301840c5445986e20e32199c33301cd096e179825b07d104661f68421006e046422c446f8452108222cc229077e182a094c36508b20b6208cc421006e06741a283ed0f0611bc1e28129023214d2094c42107da1e0c09486bd042a1dd23c1c3bf006d046608c83668eeb0f6c3ba438980ee0d9a094c421042a0d141ed8129019e080a0eec345006e10843c1836503ba0ba4189830307120a3a3d3c3450f2d1e96250847d011e135a3d1c3ed07e11e8617483e88f3f0e843ab479d87ba0e023cdc3d905fd1e660f6874c8f2f089c204479587421e4e1bf879187ae0fca3c7c3eb07e11e361b7837c8f17013c15941d78376026c0eb4429800610a202bc02100ad1e2614183908f0f01040b947858262031a3c1c2e9068a0c523c0c13104891dfe02080ca8efb09ac1be477b842a10823bcc08d0eef0c7c3b3477581a2080a3b9c34506cd1dc603c82e08ebf01d422a410980ea042403240118df200443824475874a0e84332447387360e7c1cb865e88cf09f4007445980621162232c2e90ebd117e0d1823488bb0a8c1da4459806a0c6222bc19900c911560838064889b009c007443f843e105e0de820c866f0cdc122440f854a0d7219bc40f06d509e61b7837e816f01fc07040b3816e000c059404b809611ca0c2c14f030909ce1ef8380814309cc00382788097028402580f108b90ac6175830480971164233804b008a09ac158432f86460fd2157c2e9060d081618f83f481e30ba418240ab817e078a050c0a108be0234023804b008a105c19780f108ba0f84055843e81430bc40508465011a0abc23a8047008a03c421f820508aa113406e874f06760cda226c215040f03740de820e840b0abc23a80470092081c10281af042a086c226845703d21dbe09582408edb085410740a1855e11d4050845d08730c7c3b540a1811a011c02280a101e210fa0a3c0bf062902860508438828b05140a383e88ed70fac1fa476785fe0f641fa40ab81561d9a3b4c3d706f91d9e0e5844c8ecb0b94197476381ba04a61788336823304a408c8064865b068c0c142af855e1194196845f085a0abc2328341075210123b0c2cb06c90cb61578465008e012c20b832d065e117419d82e506260d94147830288e3085411b42af88e21164025804505a60aba3afc0ab0609105e173832e8823042403b841680531044014475d85e20cd2217c10b01060382216c2f1067e0cd209cc37902710e261c483e884af0d141b2425584ae09541f4442b85d20c0a211c1b503a110861a28408883b0dbc1c0440f83260444211428986e20e4213dc1af0401045e006827480b3016408b424f812e0544007417f826e0552028c251049e0fa201bc3450809004e034801302fe01140284029805200da016c02d04f5087616982ac80b310bc02c4001881e00020c5c0350511010e017804282730ddc007410385e20ce2015c18b0056040c10e8139083a10b42104429801609da212c283062d0a4e00e8292884701e420bc2bb00c910560d380648823105c208406f83e6078202ac06f00a9103603a813480b3105402c421d83fe087211dc00100b208ec20640d78206011c06b4419884a10a206bc21d01ae108c21584188863064c1174427843608d220fc1af0395104e0d781c8834b04ac122405180a206942098431083d106e0cd81e4882f10bc213423b8862105a0abc23b045d045e20d8116827304e40ab475b8106039a3acc3ef07fd1d5e1f583f2828305040a183e885af0b5c1ae47558352091201dc03b01951d4e05f81e48ea30344077474f87d610023a6c1b503a51d2e173832a8e930ba405083048d1f045411b468d83f20b8a343c04105350b8e0db80a703a50b7616e805f05c5094e1298748827b04f4343839507421a3a343c693072e1a3209ec6890d0e0e6c342413b836e0742030c061001d04de09d813d07d1018e03181368e930afc151428f857200d4147824b05110d8e084836305760d52149c02f00e60a4c021413f827e05ea177c3e703e6057c0f242d985b20b6c03242ed85da0bbc007474787ea0f6c0e4474583460f523a1c1a303011a0616882d70d01) (ReplayFast.packedGroup 6 0x2de05b810280ff01fc08280e28037057c3a98877017e1c841f383e5062a0c5c02d82c302220a140328885032600e400d816a873311cc1ce8399074a0e7c36b4399873a1b741ce839883db0b4c1e741d58492008c15a40a3836a07b405181d488c306d40f680aa85130ba407880530606029404a828511021eda064c0c9051200da064c3ed07d6118435a86bf09c602fc0af82ef03e6051c18b875303ce0d0c14288810072006c065875f02d5006e011801b019115a60da81ed0ea50a262b4828886e71c6c38781ff0e0d0a261f5828903e6138a144c3eb0d860fb435f815f05120fac1f686bf02be0dcc30e86bb08c20f5c14186b30ca60f9c44084230d3209a41be46b387d61d4c271461d87d60e8435d422d825e0da2094c421045a0d14094434b869608b4204456987da0efc35e86b3068a10843cb82150c3a08d41f681a30ad122ce0058007015d21fe2c0857505a6156a0c6c8b309b1004e0c6801281cf043c07344cd8996133418f84d08f570ddc4264475872a0f3a22ac19d08a911ce23984750f7219aa305c60b0f551f1e1c583e888bb0cc422e444d80a21132106c20d09ab21fc3e3832309a907460e8874d004602c2468c61f063e185a3ebc7d70c4d15de2c18577063e1592467c6190a36023c2ca448d891a12423edc7db09bd122e44081e288ef122c23b808f090d233601280b48fb71f6c25448cb822a1d42464c15f02e1231e19d88a881e7013c04780f2918b07ac3a648c386761e5a1c6c371071902ee04a80bb0191230627582d309a121ce46085be8baf21cc2eb839b0bb1230613585b289cf22bc273436782560d9a45fc6a50f921b2a45dc321117522f632a87c90c8122ee191869a818f07cc06348b981860c5245bc343025122d6253814f09e522ce18f84e689d30c7c27448b1811a224e0f98892881b041420648af86e2057c39440b7816e0cd2456c14f0f2522ae1b88283071b0efc1c64117800a045a163c3bf0f7901ae035800e832b0b1c0ca4729877e0e3a029c2e90e51005e00b805291530ba40a3442381e20094181438983d6108a0bdc38906c905160a2817a914f1b1c350831f0db1229605f80ca91470dcc440875290170a0c40548a1804e055244fc041108d0dce1b98285072122761a782c10545226e1f38314891b123418f848a9133057c1b8838e912f0bb4181475d8236089411e42b785ea0c5a15ac1e90e9909260f4842282af0d3c3ae4107820e055a123c2b7048d00b615a8249005922560a78332840706bc1014195832a0422449c041017e0322448c0c1062e1cd418a488f8182079205cc0b903c922361f381e280d722043ec405380d6014a394c0bf062d08be088822e8e47003c06c87288e4306f43a9427b82fa09ea38ac7150e420fec391418f831e05ea445c1b703a5043608680e691130c7c256425984b20a8a0c4c21503c501ee0c481ff00f51cd6161818a8e6306d41f447198e321cc41fd8734910f17fc20985be910b22041f445518c32086c2ff408583ca02141f4405b80ba016c11741bb8aa60c7c2a841b9837206ec0074881837e2202441c5550aea0c742b148818382003a43fc4bb063e12fa43ec2f503820fa243dc2ed001e02641824879817e051c18c82f3031521de05f81e690eb086c100459f87e61d5c2cf477f817e07cc3bf4873872e0e842ef48718afa053c2f0486f8bca0e8c2d2439987321b8a436c85d03a1218e135886290d704943b9486984421082433c33f0ec521962c0814f0bc9218e134863a81af09ac134863080f701ec06b47f58fea03c2430c3e90f6b0dcc3da4819817e206242fc04102dd214e0a781cd039202341ef8853061121760a88153001d216e06e880e89c30cf42704747863e1d1c29a837b07ed0d4e1a9840490b3117c356485784d609a431c4855819e03ea22cc3d906550d86141845884bb0b4c1b0425b84aa096c179805106e60972429c25f07011db61f3876c90a30d4c1408318909f053c0e44355862a0c5c16183548f87057c0f587c2909b0bcc1f440ff80da008601080fe9097068c1e8484987720f42423c283053521160f98752908707c4055406d81f603fc03680529083087c3e1483f87ea0f6417e483d869e1d8a3e3c31f064212fa143c2870725167e1f685e28b37166c2d285d3063a16fa2cdc59f0f8e0c8c2cd459f8b3e0c842db420d89d6131c18e84dc838b07141064729841e07160e181c5001d1bde394872105521bda410c821039120ee1ef81c881db068c0764839819e20de0de8229041d20d60de8229041920ce17d83f68fc7013c3f148318346206a417c1a307a51ea616987a8905b0cf41464401867a1002415c08d01e1201e403807f04250936175830305620934414c02504e9209e0f9882286eb056c1ba81489033057c40c482582460402139c2730391208e0af87c2904306b4106481f84d60c02403c1bd100d207618f85ce81db08e40768186865f0fac19740ed81da073240dc115047120660de81e4902f053c3e7481585060c4a409c15f00dd20460988366901f06f410f820e8ecf02343b3480d82be0e4a405c15f07211dde047877687c30f841804809852a007414d48078426083408680e2900b0ba4189480387420e942d14801864613023ffc07d06291ff60f781e68ff7043411747f9863e0fda3fbc2f3001d1fd604681ca8fe7)) (q (ReplayFast.packedGroup 6 0x6560188194803700c400d440b8062228a1dec03108990eae0188454872700c420a43358062225a0e2c03103890ca60188722860300c443d41b9806206e2176c03111010b66018885c821300c408442ad8062115a14fc0310821093e018824e80cb00c4032429180620b62007c031001d035e01882ec8113035c04486410c8e07f41f7822905210876018873a821f08a405540d781ae0ca414f8089021e19ac31d84bb0a42196c169878b0aa9043e10e83a10f82043c106859b0452118214fc2ad053d035e1948089107a0cd41c9866b0c7612ec32d865105a60b9c3ee87610cce0134180808d0fe6035a1c9c3930fda0e841d5810f0b350eae04f820c8727022441e87c10c72196432783270e8e0e642d182290f850cd6044883d0cc2197c15686550c6a192c04487a3077a197419d83bf08150ca62378088853f197c30881578caa14743d4863481130ca404481570c8a191c1d0834107560fda0abc3290726055c335821d866a1fb441f41578112119c31d84bb0cb6087414f815688cf1f041d5c46704190e4e1a080888653022423384c0864f09ac3b487b2861b230c35942ad8f92195212cc14f07cd095e01882270d85094e2f983a10bed08ee17d81ca832f085443b410f821e05ee3b483f2821f1dd417d87c0821b184c1d0861481ab00c408740d381a6035411d408983fe022206bc74b06760a8a044c399011218ec317863707da05ea044c3990c86035c1cc83ab011204320a2c7910ef90436135863e8113042c13580cf028a065c044810d081105163ee864d0e960cec18a40d781ae0f8c0a283bf04a6138c1c9830d0545094e1f18253101907fe1c6872904a6138a0a2c399028a1a720bdc0310f6607fc319834504ad05161cc864301ae0e640a282e501421d0413587090c7e1f7417e864d0cce0c7c06884c30cae21ac28f4145814217cc2f685ef0bf217d413583ed0f621ecc19385f104b20f1401b40d7828a094c14f80d70c6218ec31c862f0c6a0e840bd83ed071a18da0bdc2e70f660ca40ff863306760f140bd41ff8f6600dc31940d7828a094c1c6814501ae0e64321839903fe0b9c14f874104d608743ee8657055a0ca20ffc6650cbe0cd43c64145828a1c441cc869d0e2202840ff80d68e230dc41df83b483ff0e643a0864304d61c4419387090f6207fc39c8403076a0db41be47b18bf217d41f687b3068a17c23a0c03107321904330865d07da1ecc32a873b868a095c01b469d8c761ebc31b43ab873219843d7865c828b05141d54691877e101a1d5c3ab080d18fe3c6866481af192c31f864f0c9a035c3ee46438c8e1ebc321419984d61f720a2c19902890c9e3a0873b064e1c22305c3b3042512ee32388630cc110ee1f48139806204e21a0c0310682095c21d443d812610da21dc341080910de018886c85f300c40a8885d06ee0be21c5c2270f610cc60ba8182864b085405542a3877e1012148c4bb0c86209c2f6403582620902019c325054500c614880350062182c019843685230a44019843c85230fb43f7843b006707cc01a803300621a4418b41f786e20efc1c9416182f2084a010c0250041029e32d83a30da901860fb80a70e99017e35c833d0d9500be36a87ed0d390076148801d005e010c00e829102b2092c0af806105ea1cd40a3402f84960a4400e802f00be22040c58161071601aa160c331058209623cbc2ed06111d8613582b280d7213403542f987d20be417b800e8aa70c8418f85528dcf0bc418a448187321cca20dc481011e12920f4c6e70dd20e54370410f8f2e089c0f4810e855b0cec3b082ac87fb0ba41818053083622a20a1c3fd02851ed602088a48f3302fc0f981e28837092c39a414385d203c421586bd04de106c329888102861d4a3b9c881001e0de43d040c78226031a24ac3471171122e05f82ee883721f43d080af1102092c02942db9102106c24540e581ca125212bc40904ae0b6c3b9475f89ba120c04784a68a1b0f941c744ad900621ba23cc5cd0a1a04542c840e588f2023c25640e181c20ce2043c08701c9194e04a80a5001d138e1b884e285b701dc329403b83f600ea116c2db045903261ab80c88e530dc439441078326041a3aec1f10eb901fe07a807e8eb70ba4211410b82161d6a042c1c101091d3e05480990f69103e1f983d707b60df40e5825f011a0c1a1dec31f07790f4605380f0877b0b9c29a840f065106860d083bd07a11b0e0f782508d7f0a0c02946bd814a09c61388306866f0cdc3b746b584de0c0a359c0d106551a6604688548cef0a0c3f0466f85062012329c2bd08a90d962108455006d05ee0bd82df06c903be04780ee8c3b053c13c44e3877e04fc1da4475877211d20a4c179029113661b7877c84a3043c20441db85d203c4181802504ea0944125831703b61e8223fc1bd015511ce16983d488cf0d3c3cc43598e9e1dac1ac823687cf20ec1bf43cf87460e84337433590ae19141338676832b0c5418980c108cd043e120823f032a101a070c0e101ca043c19a40fd800a0024058402d88fe136404784a2803f03f400f80fa805300a4016439f82b21d4a1cec0810fed00ee096803a82d707cc0ae822310ed05061a1836905720c62082c1f3017e057c00d82ef03ca21dc18b83e5044a0a141aa8885026200e406540e384fa0ba41388291110202ec3a98141001d) (q (ReplayFast.packedGroup 6 0x2b405c403d8eb609d42154039807a00e41cc805d072e0e8427b80bf023a07cc0208421068a00dc42888a5045a0eaa02ec039073200f41d0839700ba13dc0f780bf008205ac01d88a50236019414087e7053e1a1a02ec3970742041435484f705d207cc02080530e9222a405d86bd114a0a0413e800f00ba04240ac8170820b0e841cb86cf063e0e841cb84f70ece224a01cc105007a0e841d2830d098a07bc0af884508160f9401c8196820b00f41d2830d00c6148400dc1f30035020e148846700c901fe0de821f0106203a02dc1f1071500f602d803d00fe0e6408284f1023b02fc0f98041114a04c4097811d025205740f38721086205c2094c29100ca0a043434105884208ac094407f807a016c278815f017e07cc422812b03ce143444d8403020900f61cd803d09de0e6c01e805b073202fc0f98041114a04bc09986db0262188c095889300fe044c3e58605037a11c4107413390a20d9201ec3a700b600f411c410f8eb6115201ec0bf025600f40318104807b02fc212828307c61f9c1c883470686058c0328291007a211a05cc09b001d02ae09981ef035208f2044c21f048101860e080b880b7016c364836704fd016e02d8089073213c402d806101560c7c3a486a28157016c030874911261d9c351408980b60184278815f03e602ac43b8753024214343dd82c50755016e02d839b09de018402d83a7021e0c343b5808880b7016c030812303e205bc3da839882df048c0f880ab82be02fc205809d0072031202dc39b00c2016c277839907361d2444987790d41016e45783a700c2016c0f980aa80b70e9c030805b0157043c055405b82be081443b83a700c2016c044876b02de22f202dc0411192016c0c981aa840b08141cd81f309de08140f98252821f0c7c23284d7021e202a129c3a704730c34260420580c20e6c10284ef073611fc11486db0ed61d24453420580c220640de8823045202ac18f84d70f42043e20a80f081571dac27a406180c202ac364839b0d8e043c0a1c21f03de208a087c39b0d8e043c0f984e4821f187c411821508be15c2055c0ab0a5e018408786d707da050c0f584f105c608143514143815608e403080ab0a5e043c1cc84f102860caa087c10f047307cc278410f9046085410f868f0c4902ae03080ab073614b408781f308f9043e0af872108f902ae030839b037a043c10f81ef104602ac277410f80c20e6c11c8623021e07cc277410f89de06f4129810f0db5094e192835884730e9c12981f3098212dc08a8239079a0d7c405828306761f7a129c061104608541d3830d0d1e18420cbc15f11920e3c0d381a90782065c1128064832f05c40f381a9017a0192051c15301450186030839902be0dc41c783b704fe0cbc1d38253011214741f587cd0c2207bc3b58465032e0ffa197c8af0cbe0cbc36f427f8caa0e9c364406184fe0efc1bf83c3066e0c341cd81ef09de01840a1433784fe0efc1bf83c3066e0f6612481d5056a054404d80d702721cc21e1c3d9078614542998519071a140a1ecc6070c4a1b7c3e6852e879f0b6412443c387360c3436d86230f9a18121dfc27f06fe0efc186839b0db6229c3b543bf8dbe10e4351438d8346109a1bfc6c906cf0e6c363830d82be0dc43c4427f84ae0c3413f88af06fe0cde30385d9035e0cdc278427f836a09fc1b3837f8736188c29688310af10d9e312852f022a08dc10a846109e10cde45881ca865714bc35187770bb109fe394838d077e0dc4271813f04fe0afc3e3845d05450c36364839b115e1b1a12ac2f308210946099875483af067c1ea416d83f61e020abc3710f4104ae19f86e6824b049407d410d82560cdc1b3408980c6198c1e7866c80df0f041e1806480c7018c06a84c5021a018c044815700de131c1d083f307ae0f641be825f0f7e12f4186816d0fd60cec41c832a82db0e84207858482af05b423d410d87fa130206ac22703e20942037c0d500c701bc308810d0c2a022428f806301121a3425a806f82ae018c04481bd04520ba403788a900a609543e3873482af13140b680890986055c0eb837f0a42131a1bfc2e90932131a0ebc063036e05b404484c302ae11ec17483e903ae148425680a683af0db41be837f04be052c15781d707a302b409c41578cbe11940ab4063897e018c30880890c2a04341e8851f8b16103e174840e897f018c25a44ad903612ae0d1855480c7018c1fec08905130a241fe4063898a130c0b6808900c60ba4232847b098e14841f983d706fa097c18387bf011a12ac25f88cb0979119633088010ca9018e261816d02ae1f04263405d80ba018a155c46505560a9c15286f085571c7415586f288cb1bd439382a90e3d05b60b6808905d203c41818099015206f4028845482db0224232816d04a6147c25681af0fe914861d084c48a3f02240b7c749098105b6044874901120ba42328089060a02340b6808908ca05bc24cc40f093105be23280890cc201c42d0416d8bf2107c2d2407190561dd2021c16f02da01c4021446588ca0222129c2530bf1130e0ee808984ae02221c9c1a90725119e099836a806300c43cb445780621f4a035c03100d511560188772889b00c432942db80620b6a1b2c03106c91056018874e866f00c419b425180620942071c03101c50a260188288820b00c4082439d80620e72208c03110c1) (ReplayFast.packedGroup 6 0x187424440b583da02d205bc4a503da126a02bc08300ae22b41f7857280af020c02e87af0b9d015601c808300aa015c3ab86cd016e0c8c27a82e30d161b3436f82d303ae07ec3ae80e301f902de34586cd09ea1b7c16988c706b9015601c828f00ae020c3ab812f00aa1a0c19184d30c7a065c337889f05761dc202ac12f0eae020c147805503f60384041828f0eae04bc02a80b700ad015602e812900aa12a2097c13b051e04bc19181950eae015c0b681fb01c610aa0b6c1e7029e155a09dc75700ae01742f1878d04be10aa097c75701061ebc36940b782be050c05e80b7021103f63df810880ab124c2648485029e013c02a86ec80af00e402b808301fa1d5c10240fd825e015c3c7853301fa1a9a097c05700ba1e3c2ee4057807207e402b40e182be217a02bc0e100ba04bc2eb8803074216f42d8826b00ae084a097c05d010603840fd812f0f1e01742cd81b50276067c3f483d507720b2c44f81aa827701743c3859a825f17542e083270b690386097803901c104be02e8039045d038602e875701c102d627b861d091d020e041807982621dfc03c816c80c3018405a40838f4e020c0f78249025e01f603e8170825f00e409d4083847207bc124824500fb10ac097875b01e209bc057800900fa02c416d83430105091611c824902e108e63d38039049207e4117413b8eae04ea117c7570951084e28885b10f16150a0fcc8ad03d71d5c3ba8565011e141a0ecc7a50eea1282070c7db0ee9034e17580e0808f011c06940e381c6014a0bfc05d02fd02ee33780ba81cb03a407241d18d8e1b5c0f68684836b06d42d841cf8d9214bc3bb86a2836f09ac2e041b58ba20c9c2de419d8b5e09ac2dd413b8a66177401c86a70eee03f436684f5064204ec171418b84d6099c192415981820bd41aa414982b205220b7c1bd0f31054e0f881230f6905460f88034827707c409887b482530c8c2764079902201e43e2410985d202fc1aa4103811e1dd207ec08f06c903e62d583230b31037e17084c881470dc41f482a305821c4204dc0f90412101a042c3c7078a019202ec05d036a07ac042408b87460e2a02ec05d036a2314094838880bb01740db81eb0276054c0a8806b01160be406f82130766040a045c1eb00ba04ec0a8888b02a60e740db8807075a0fa202ec09b118a07ac02e808b01fa0e240a980a2813706d446287a101360f42040c1cf097501de3eb86e080bb07ac0da87ab118a10f4040805d118a023403b816e810307740f58421006e06741a28135036a0d2c0c58065045a1d340e8810901020c520c5c1eb03ba06d43d58135068a062c3f3831b03a1063611c869282df12e424884d109061f8c27540b1801e0e743ff40a381621d340da806b06ee01dc0c6408b836a01dc2308569017e028c0ae800b01260bd404581f90ff5028e05181b50ad205640ec405d83d605bc1c4815102a606d416f800b00b905be0da81eb02de02160af8371010a096c21b416f807205bc12281958f5e1d5c27d418d800602040608891032a078c16d822e82df06d412283890f560a3c0a88153036a01ac16c83e301820c541a2818d07da05ba122c1b503d61d3404987ab086d04e61dc884a816f093405b40b9827202e20b7c3f502de0fca033c067005107d627e845f097107a606e82f705420ce20f2c8bd117622fa0e7c1cf03ca1a920f3c38304f219a20f2c26504d21a220e7c26704d219e20dcc6810371025e04b81e881c3002c15080e0826b0f141a9407780ee07540fa874d01260e240da80410269025e13a839b07421b6a03bc2b503ea01dc08681f507b207440ea80770712073c08481e504460894148825100ca10a404b41e5847e05940f3409785020a5203bc2b5049205440a98077012e073c0ecc13900d504d60a8824b03a901de12481cf02a607540fa81d903a2042400581e503c605940b38225048a04d403b827705390766124815103b1092e1e783bd049508e613586ac83b307d40ea809b04720762125c27d053100f6215824b0079075616281b503aa09240a8806b06ee0f8c4488138858b0b14124435186a2019216fc1390f4101e603c82bb05bd09561b881d38fb2095400741b98cd618ec169865a80bb06e402e81d2859f0b3c349438b84d20dfe17e83dd06f900be3f6802f0c890d9e03185a686cb1e6c1f8435989ce13b2159c25f05650d1e01c8756866f1d5c259432f893a0c7c24f432b8836136a192c0630c9107e60db81f885c7018c33141d1836a07420ddc8830376154c191855e85c30c8426f42c5836a07ac0af81e50182096c16c41d980ba0b640ec403f85060a6414a803f05c20f2415d8676851f00e41fb427f80720fca13ac6df072e1b920fcc1f9087a222a129c2f1067e2052127c08d061503362e8831f0b79032e066807d019508e6137842a8063035c11c80af001e09bc0184239860a1ad4226422b8b9a0c7c2dc42058d4e0c7c36641ab903a16ea0cbc1fb0f0d015e165889e80ab015402b41938642099441f40b7816e0ac20b8c0f1116600f20b7c18d0736058e27484da82670bd40608316805f0c8c017412f85d2125205ec1f1044a02f40f3412b84de115202bc057002e0a72094c15302a2093c1bb806a823b139418f84d6821303040e8410584de0c0205dc2e908560a3c18940b785d602da05cc2eb07d102b6115806480bb)))) (q (q (ReplayFast.packedGroup 6 0x104333805b0e921aaa02dc31d01161b62020c06709f2016c020406980ce13e40f8810c80cf019c008860d00ba107c2f0406780ba178404680f1011d00d63ce881e805b03842ed402b80ba0d1c2f1802987da09fa009c1ef00ba004400982270446089403c80290352041c1c9810d068600d403e80b30056019c14883688053004c112822300520194016803586e2057c082402d83de004c1138223044a01e402e81a500fa00a403280b3005622dc033402b82b21d7a014c1ef04a1004e05581ef005200d408f80130ffa223418b815d057e0192009c035023e07bc0a8802900ba1dbc03e80b30f4e02ac0088231085e0ebc1d4823f034e0e4c0718013022e00ac1cc802d0e6d019e1cc8704806b07bc120402983de00d421681ef01561dbc02e8011046201f4059802907ca06fc043823f0482069c0c7811f076a0194071806f00260e6438681490e3500a602e81ef0ede01f4059842d0156004411881e303c2042c061815d027e019411f801382ba057c02e816900260e64382837301ca01ea009c2910025004610f81ef033a00443b7842d00fd00460f7821f0482203c04480d910b603a40ce81ef037a095c0a1805d087e05dc0bc8175043e048c09380f501ee210422b81e30176004404b813d073203c414080291142019c034831310120bcc1944069861e202421d406780ba05b41b182930e3205cc24684a7033e015c2794029855605b41b187150dee00a415486ef07f61bea014c71707f61cb2008c011047e05a439780fd00270a0414d401182da0b7415c828b0052004c0b4872b0df2004439280670dd500a60b281670e561be400887130e4a1bac034802881770224091805d10b6095c01c81b706c60b7405d81c507ed06de01c81ef0e5e06f40448123087e087c0a181ef033a203c07a80f702ee049c22b81e3007206e41d887a1036d0716197811d115a12320dcc1b905920a041888481060a13520dcc30f060a06da009c2310e361cdc37c871300261c2a0dbc1b7099a1cca044c1ef043e022411f41b78e560a9c37c4089837a203c10f8089108610320dac12f0a8902260f78088833b0ebc21f419789c214020cac1110559064e0c9819500c619b20cac7570cd5064e01c866a80a700e4029418b8296062a029c2e900a60c0a0c5c0390f2505c60a7841c82db0af41e5402b8dfe1c0c37e802b0e0105663d287db0f3e0caa0aac8b5092101ee38d870f0e0a01ec38341498e0e00ac387402d86561f6c1dc802c828b230427e40e3916e0192020c77f0082046c0718108827707dc1518711050a2272047c6ab011e14da097c563011e1412096c20d0102028407e82dd0e7904a60e0888e812304a40484021815200841844129815209c208bc37103520e4c082c06f050d01f602e807c81c317941ca85e08083010402e816b02a6224c3bf811b025a038c0ac8065119a0a043f3829f052d02f6020815f119202f40d480e082071a5413586ae81c30dc407040fd83721b54167866a81f3166c21281aa8047008c0aa40e3817e05ac373803b069a0d42070c15f00de0e3a06dc17d040102de0df839e816b06f40a440ad817e0bbc18a834500350246082833480db000c06d809100d9021644484ae8107107c34c820280ab01541944057829e060202ac1790389014e12f817a807f045c450403780ba00fc01b85ad0a4a00e43ba808d011e03c4339403780ba00dc029803900e1014e02a8037007200fc2e683f709420c8c02985a080ab00dc078808d03ba020c01f83470bb900de02a803f010a02b401b8039016a015c3ba808d011e1a6c08a81cf04ba224c0f240b5807e00e429587f90a4d015e2e68479045609742ec4037807e02b401c8757016e02d401b83450f060f1443c822d00ad02de293853303260d1402b822d0a3902d63ab86a702061772056c039007e0762042c05d0109014e02982e911261af413e809508a9021601f8055010a00e40388590810b017402a803f0a32185c2c8808f010700e43ba4057869602142028407069202b201fc05d007e02d40418039081e00e42d583f307ee0fb42d78057093502d601f8083068e00e420781dd0b69020e02e80b5007e00e40bd8083016e1dd4046808f099619c41fb8323112618ba05bc5a90ff216aa05ac03f068e00e40bd8083016a1dd4047867b07de1e0c33a40b58b6a0fbc3c185ae8107142429188330ee900fe02e803902f6097c215803f007222b404183f9016d00fe01f8083007201540bd826b0b1a00e42de80b508e611bc2db40b5834614f2041c03f037a00e404180e10eae0fcc1f681570bc5020e01c80b500721d5c3ba817b011a020a070c039081d020e0c588930fb500fe01c803f0106103c1fc8039115a02de0bd8775031602344498476810700e4456840f03d500fe0418039016e00fc070817b07e6097c1f687bf03fe143c2ef85411062173a070c039016e077401fc3f902f60fcc12f818b07da06743c1803e816f00e43ab817b04ce167c1868366816b1d5c0db817a8107015401c8757010602d401c817b07e6097c13383ed00c602dc45688af0a9502de2c981dd007d02d62cb88ad0a9d020e02a8039010616344568548810700e40a2405781f20c7c35f85a880ab0154457808300ae015401c87bd076e1ebc0e8405780aa22bc01c805501aa015402e87bd076e015c05b80b5099e) (q (ReplayFast.packedGroup 6 0x15ec22f86dc8103085411883f900ee06f410780d901020ba421d80a901e1020610a823107f201dc0de820f019e081c02d86cb01021d2c3524085867a116420040458af61a243138219042e08542348407076e1b743d6882f010a0b541668044810b068c042408186ae0cec3b1805e80f701742ed406f80de21a43f582210d96101c19d86dd076e01ec344406f8dba20dc313805d0102176c067868905a601bc304883502ea0824105857b0f561eb4417832d00aa044c1db804d09e6027404d406f85a601bc10140838c4e020429888310af502063658421042a117c2bd407980161ab2028c051105101ce1a0805a80e305f443a4061842a05ba02dc00b00ba172433f86b90ada053c0e481cd07be02341c0825f04d60abc34b405385a2009a024c269004d00d613580348073002c0404037801618aa017c395017900ae0058074804f002c04780270326030c2aa80cd029e064c01386150826117c0c080790bf1009e2aa81d50b4a009c06181d50b4a064c2aa825902861ee2013c0a50bf1008e0e18160803b18240a7858880331864005c00b00ba0ba401180370e920c1404680e4801700e41fb87570016014c005827f07da00e43ab8019003a1b942bf87950db5007600e80198016006401580ad0105007601c827f07b6072c005801907ae0fdc3ab801d015a13d43ca837d05f6159200ec00b003200e43ab801b09fd002e00e8783003a017401c83f7005e0124005832f0916009a024c1bb00921232017c01d00720fdc0b1802f009302fc1778424801700e41fb80190016234413f83db0396016c02487ac80b70234005801904fe0fb401c83f70eae0d6405f88d104fe0fb401c875706b2031c3d6401d80ba09fc1f6803907ee0f6c1eb821d114e06ac02d823b06f9006600e80d5003200e41fb875700a715dc0058204803b006401c83f702c60174197811d0f2a123200cc1ef00721d5c13f83ed0f4e0fdc00c84fb01be094c170801d050600440868071090a034402e80b30fb6014c37e4019826207c405f810d0f0a22940a0801900c2021c1b5816900e61d7403240618ad2018202dc8a700161582013c27f07da00e41fb805b065d008e09b802700460c1a02cc0c1042a01d40b7805d00b216fa060c0c110b21862060c05d0b7e004402cc887029e1a92022c04500b10006022800081630b7405080fd01021c7a049c0c500e9021e0cd8191047901fe1788281069a0c4a00ec01d00fe1b02027c04f0fc901fe02e80390b8e15ac45686b680f70b4c1af811307a6067c121406381aa01d200ec07b0162024c031801d0ada1ae40a78333061a010200ec093003a1e5430d803903461e54043807e803b159c1d08559003a05ea058c25700f5024e12b805d0b9200e42c78093034614fa049c05d0b3a172404983ed0b8a0d842e183b70fd1024e02e83f30b9101fe35884730cf901ee362807f0ade01ec35d408781920fca03fc05d0b9501d6279807f0a0201d412b84b880ff134402e807f02aa021c0e6808d01e21d7a043c08700ba01fc0aa84eb028a0734046809309ba02be135827281270fe406982b1032d021e03a8013097101d602e807f09fa01d40388231092205540fa80790e8501d602e807f02aa104a025c5b30a26013c2a2404986b61d12022c075008a0d1c01c804b08da22b4024404b80ea011413f83ed009600e41fb87830016118c18f832308b610d435f806280eb011413f83ed009600e41fb834708961e0c222831f0646110c21986bf0881014e085813301c5012602e8452808b011402e8450808b11240228049030a11aa00ec25f04d610ac2ae400b80a600e400e88ad00ba00a43ab800a803b01ec01c83f700ba01d403f832300c60c7c00e83ef010e1d240d5805d017e1d2417780f8810f143c35f850a80eb017403d8028803b03a4043400b8ff21702004c0af00070024001805d1141000e001825f00ba21f41b6803709e600dc0aa83808007002400180931141000e0f981c10182078c094800b00060b6c00482b701620b0c00e81110196019403a817281cb00e43ba807e81c7039c18c40e180ba0222069c35f02260404185804d056502f61d08040804f009c0bf40b983e202f2042c2d300de08d2038c4b1007212c419b84b100ba01fc01c83f7043a01c404240a58826053c0614095814a025406982ed017102d61bc80b4816f07cc05b408981121792066c4ab0c29030e330834705c500a62e980c30052173a061c039115e1d5c2ea40bb829e03b2055c603007202ec04684af112602aa05dc05d0eea161a055c6030be217ec3008267074a05ea041c05d00ff12842538083095202ac163807e8157121c24b84a5074202ac0d187c107aa0d6c3d640ab893e0e841f7875709461e0c25440978a8a158c0da83e0811f01742d2408b8a8e160c10d854c8113022401c875707e604642f340898072022406683f68113022401b814b00721e4c2ec40898e921292043c18b006d020e1a384a680ff00a4251402d8bae00b203ec55f0d3e00e402e85b7115a1a6a03dc0391159016e05f80f880af1f542f2404180b6183402086290dc615f40d186d900ba17844388057046a01e60ba82151041019e033823680df0854204840706760edc1af823307a5016e02e805a80d31dec22f40678226020a02dc5e1082621c436c404189f2019c37180690da2) (ReplayFast.packedGroup 6 0x117a000c011000602cc0628023000211bc04f810d003d0006001802301fa02cc06a81c70136025c0e581cd05fe00541ef81b10366002c1bd804904c60c34000804108320a341238386805b053c005402580761e2a011c05d0022000c061804b067602f40318065011220c40d1845f0f5a00a410a81190e96033c0758331042100261b783810fba0412001c05d000603c40548099001204ac215400983b603c400180a90e920ba4215803d007e0c5c02881df0085000e07882e9004610ac2118003001202dc0184023851200aa007c0cb0112019406d81a3001e010401680ad09b21f74199884b07aa068401480bd04be098413682a5029a0eec16a80730606011c3b2400f811201940d18783001e0f4c1db88988043017c08f401f907203ba007c0210051001e01d8128800b001406e805b004a0112002c05d001e008c00380050022002c006804f00a604d402c803300aa010415187110d2222ac0ca820901f2048400f405581b20664042833280a7003400580110046001402780e506e2202c005803900a60f7c1c0812306f9014e02980e4809f0ba40354023801e002c02783710122028c05a8055042a074c3ec841102ae008c0bc815b05ca009406783750f1201f40a5803905fa0e0c01380a6816b024412d804e8147024402780a302f20952048c011035a0174027800d0016014e02980cc809f013c0a5800b00820dbc19980910701013e05a801100ba0104007800d001603a406b811b009e03ec19980ad010903ee429808881d30174005804106de03ec08280e9070103ee0088041001e002c006802f0c3a030c06581a302290396020811b01b2068c199802f029e049a06cc08901d205c2056c1a3005e11ca010c1170111003e009805d001e003401080ad0081014e1b880d90112030c186805281b3053c139880b021100860058385023600840a782730666024612f842b01d1003e02e800f00ea002c006814f04e6073412f824f020501ae048806a819b032c04281c880d7214c04480c300a7014c0d1811d07a900860448041005a04e200dc05d01850036035800d0042036409680a5019a002c08780b304d61f74083801b008101ae10e80e4801b00340038377037a01aa010c0cd025a02740728021024a02cc097808d01f603fc08983090eda08da097c0e500ba019401080a5024a02cc0e581ad106e083c04d82150eb204ba092c2e7024a207c005402180ba019407280dd019a008400580b304d60f84092c08d024a041a096c01301cb0044066800f013a039404d809f014a06f40968021105a04be0ab8040825b026c00580a5046202cc135847500820dc402282e505fa006c246405b87c60f94305805a8237027401b88950185013e04a809f112a00a2010c0dd009e016c011802102360c02007c229001d04a60138534824f01d4424808880a7022402980ca82470474082404b80ca022422f80650112068c025818302ea085420480750436105c060411f804a051c0154027863a009a08ec3a3004d016e19c805a82370a8402d4119867e016a06ec0dd00b50096178805a80130094004411785a6032a08ac02f08e600a2088c05d00e9043606281150139042e065861d019904261338026810b032c0a780cc80fb01f40428082815b02b4015400f82de00aa005c00b001d0076005801c80b3002c02c404b8016012a058c00b0161041e0058490812f002c04b408b8016022a02bc00b00ad010600580408207002c08141058016219207ec00b025d03e6005812c81ef002c3ea40f5801621ca076c00b01f903a6005818c814f002c05340e780161d7a072c00b10fd038e00588ce81bf002c2a840db8016113a06ac00b088d034e00585ea81a3002c31040cd8016156a065c00b0b6503260058692818f002c29c40c580161412061c00b0b2903060058588817b002c2df40b38016158a052c00b0b01027e0058574813b002c2a6409b8016160a04ac00b0da9024e005862c811f002c374408780161a52041c00b0d5d020600585fc80ff002c2a3407b8016183a03bc00b0bfd01d600585e880e3002c28d406f8016145a036c00b0a750196005854480c7002c2894061801614a202fc34f00b5013e175805a808b06f41f4403b84ca009a007c00f008a01c2007c07500c2182403d81af0076003c298806d001e018404a82b08077011431381f10076013c02f810902360894120405f809e1b8402f80270d96079416b86dc807702fc0308609008a189c0a9816b0efe224c01d85310226046c04680650ea201fc02d4061808a004431340458af613cc02286dd00c2117a022c04f0c1208c402286e0809f01d402787490dba018c041404f8d4a013c298806f010d013e02e85db0d1201dc36580630c4e013c2bd407790d614c40ee807708de182203bc05d0bb61fc4352406d8fa21a92007c00f0c4e01742ed80810dc201b4304807700cd020641e808680db003c31388670101005e10d8066801f005c30480dd03d2008c03a812300da007c0074087802e1822038c0130c4d0116313857b03fa1f5c11a805d0bb609ec2094017802e0114279401780e2005c279407184ae1b82022c57b01d2189c04f80170bb61b840d78413008a036c11a401787f215ec0fe809f0bb606bc20980170c4e01dc0388234802f027c2ed81f3083e02340918825002e02fc04940818102))) (q (ReplayFast.packedGroup 4 0x1940038075051a010422f838d042a0304413802a801b009c0248020800b005c00380050126020c043809b03461eb4089800d030e0134080808d006a002a006c007000a026c0168110800b01740148005001a001c03f80650116019a014c09d000b0054002801b01a6007e0168412800b001400b801f034608d410d80df0102068c11a821b038e002c00e80ae803f005c002838d003d005e00b8007011d005e0708037000a005c03d401f80ba030200cc01900e21fc400a80d2800f095c0018006801f09ac0054007803e003c0d781cb011a00bc0034021823a0dfa003c02906ae03b416e80070016028401c811d0e7d001e010802900ba022400f81af03960234064800300f2001c017c893005500a6014821d012900a601780290026027c0058895058e0102014c05d002600a2017c02f001f007c02e80c3001e002a017c02f013e0344005814f112a1d0c020817502be04ea017c01f00ba002c3c18041005e225408587dd083e066412f808d061602ca011c0bb0015007e00a825700ba030400f807b00fe00ac00580d308be08540558081109e02b40d68812803f01fc03d801300d2034a00ac0050003000405280010046000c03c80c7102e002a000c011000206f401181c7002a008c0e68001005a008a00ac00301ce038c05f81f30312) (q (ReplayFast.packedGroup 3 0x16002801700fe00440004005802a005c003800500ee00340378081001e03cc01281130efe00aa00bc017003e02ca00bc00d0fe2007c062400f81560b4c040400d801a003c015800500160ccc02080b90001003e002800b023a0f9a006c0010026002c0a780050166000404f802b02a60032003c01300010016000805d00f20324044800f005607ec00983e10162054c02b4001800a000407080f7083e005403d40018002005c00280188003001400380170826006c3e7800100dd001e003801b000a005c00a81c700421fc400e807e804301b4037838d0189006e00b800500c2008c059401780360174002804b0676) (ReplayFast.packedGroup 0 0xc02e80050002002c07a8009008207bc009830d0161)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13191 : (runProg 6 (evenMask 217) (s13191,get4 s13191 0) p13191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h116 h117 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s13191 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5566 u114 114)⟩,⟨(R u65 Z422 65),(R u107 Z1796 107),(R (R Z4748 u12 12) u120 120),(R (R Z5736 u102 102) u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4903 u12 12) u124 124),(R Z7108 u28 28)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z5310 u86 86) u120 120) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u65 Z68 65),Z1583,Z3609,(R Z5636 u124 124)⟩,⟨Z479,(R u117 Z1914 117),(R (R Z4793 u12 12) u114 114),(R Z5774 u114 114)⟩,⟨Z795,Z2256,(R Z5000 u124 124),(R Z7745 u28 28)⟩,⟨Z1191,Z2677,(R Z5357 u114 114),Z1191⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1655 u94 94) u128 128),(R Z4207 u86 86),(R Z5666 u114 114)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u71 Z2018 71),(R (R Z4843 u12 12) u114 114),(R (R Z5835 u120 120) u124 124)⟩,⟨(R u65 Z851 65),Z2430,(R Z5203 u86 86),(R Z7815 u116 116)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u117 Z2863 117),Z5381,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z1718,Z4646,(R (R Z5696 u114 114) u124 124)⟩,⟨(R Z646 u69 69),(R (R Z2080 u102 102) u120 120),(R (R Z4881 u12 12) u124 124),(R (R Z5862 u114 114) u124 124)⟩,⟨(R u91 Z958 91),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z5272 u86 86),(R u91 Z958 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R u57 Z2947 57),(R Z5410 u124 124),(R (R u91 Z1389 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1487,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z5575 u114 114) u124 124)⟩,⟨(R u65 Z431 65),Z1814,(R (R (R Z4773 u12 12) u86 86) u102 102),(R (R (R Z5741 u102 102) u114 114) u124 124)⟩,⟨(R u71 Z740 71),(R (R Z2187 u110 110) u122 122),(R Z4941 u102 102),(R Z7375 u116 116)⟩,⟨(R u7 Z1143 7),Z2651,(R Z5338 u124 124),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1592 91),Z3651,(R Z5645 u124 124)⟩,⟨Z484,Z1931,(R Z4798 u12 12),(R Z5780 u120 120)⟩,⟨Z799,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5019 u124 124),(R Z7756 u28 28)⟩,⟨(R u84 Z1225 84),(R u118 (R u117 Z2748 117) 118),(R Z5363 u102 102),(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u1 Z1672 1),(R (R Z4247 u86 86) u124 124),Z5671⟩,⟨(R Z596 u108 108),Z2024,(R Z4848 u12 12),(R (R Z5840 u114 114) u120 120)⟩,⟨Z859,Z2435,(R Z5237 u86 86),Z859⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2868,(R Z5395 u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z337 7),Z1726,(R (R Z4685 u114 114) u124 124),Z5701⟩,⟨Z652,(R u121 (R u107 Z2112 107) 121),(R (R Z4886 u12 12) u120 120),(R (R Z5872 u120 120) u124 124)⟩,⟨(R u84 Z1002 84),(R (R Z2505 u108 108) u128 128),(R Z5287 u86 86),(R u84 Z1002 84)⟩,⟨(R u91 Z1421 91),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5417 u124 124),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1497 u94 94) u125 125),Z3351,(R Z5592 u114 114)⟩,⟨Z467,Z1848,(R (R (R Z4782 u12 12) u86 86) u124 124),(R Z5746 u102 102)⟩,⟨(R u71 Z751 71),(R u107 Z2230 107),(R Z4949 u120 120),(R Z7665 u116 116)⟩,⟨(R u71 Z1161 71),(R (R Z2663 u116 116) u123 123),(R Z5346 u114 114),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1606,Z3868,(R Z5655 u102 102)⟩,⟨Z488,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z4824 u12 12) u124 124),(R Z5817 u114 114)⟩,⟨Z803,Z2332,(R (R Z5045 u114 114) u124 124),(R (R Z7763 u28 28) u108 108)⟩,⟨(R u57 Z1244 57),(R u117 Z2758 117),(R (R Z5370 u102 102) u120 120),(R u57 Z1244 57)⟩⟩,⟨⟨Z268,(R u65 Z1695 65),(R Z4307 u124 124),(R Z5685 u124 124)⟩,⟨Z609,Z2042,(R (R (R Z4857 u12 12) u102 102) u124 124),(R Z5845 u124 124)⟩,⟨(R u84 Z892 84),(R u107 Z2440 107),(R Z5248 u86 86),(R u84 Z892 84)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5400 u120 120),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z1753,(R Z4699 u120 120),(R Z5710 u102 102)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u121 (R u107 Z2121 107) 121),(R (R (R Z4891 u12 12) u114 114) u120 120),(R Z6993 u28 28)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u121 (R u117 Z2544 117) 121),(R (R Z5292 u86 86) u114 114),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u91 Z1426 91),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5525,(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1556,Z3447,(R Z5615 u124 124)⟩,⟨Z473,(R (R Z1868 u108 108) u116 116),(R Z4787 u12 12),Z5767⟩,⟨Z788,(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z4985 u114 114),(R (R Z7737 u28 28) u108 108)⟩,⟨(R u71 Z1169 71),Z2669,(R Z5352 u102 102),(R u71 Z1169 71)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z4031 u12 12),(R (R Z5660 u102 102) u120 120)⟩,⟨(R u91 Z522 91),(R u71 Z2010 71),(R (R Z4836 u12 12) u124 124),(R (R Z5826 u114 114) u124 124)⟩,⟨(R u1 Z823 1),(R (R Z2346 u110 110) u125 125),(R (R Z5054 u120 120) u124 124),(R Z7774 u116 116)⟩,⟨(R u121 Z1270 121),Z2830,(R Z5376 u114 114),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z317 7),(R u65 Z1703 65),(R Z4535 u102 102),(R Z5690 u120 120)⟩,⟨Z631,Z2061,(R Z4863 u12 12),(R (R Z5855 u114 114) u124 124)⟩,⟨(R u91 (R u84 Z945 84) 91),Z2461,(R (R Z5260 u86 86) u102 102),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R Z1340 u94 94) u122 122),(R u57 Z2940 57),(R (R Z5405 u114 114) u120 120),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1764 u102 102) u114 114),(R Z4737 u12 12),(R (R Z5715 u102 102) u124 124)⟩,⟨(R Z699 u94 94),(R u121 Z2128 121),(R (R Z4896 u12 12) u124 124),(R (R Z6999 u28 28) u116 116)⟩,⟨(R u117 Z1067 117),(R u121 (R u117 Z2551 117) 121),(R (R Z5298 u86 86) u114 114),(R u117 Z1067 117)⟩,⟨(R u84 Z1434 84),Z3211,(R Z5530 u124 124),(R u84 Z1434 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3257,(R Z5570 u124 124)⟩,⟨(R u65 Z424 65),(R u107 Z1799 107),(R (R Z4749 u12 12) u124 124),(R Z5737 u102 102)⟩,⟨(R u7 Z719 7),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z4931 u86 86) u114 114),(R Z7128 u28 28)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z5312 u86 86) u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1584 91),Z3611,(R Z5638 u114 114)⟩,⟨Z480,(R (R Z1919 u69 69) u102 102),(R Z4794 u12 12),(R (R Z5776 u114 114) u120 120)⟩,⟨Z796,Z2259,(R Z5002 u102 102),(R Z7747 u28 28)⟩,⟨Z1197,Z2678,(R Z5360 u120 120),Z1197⟩⟩,⟨⟨Z189,(R (R Z1656 u94 94) u128 128),(R Z4215 u86 86),Z5667⟩,⟨(R u107 (R u91 Z538 91) 107),(R u71 Z2021 71),(R Z4844 u12 12),(R Z5836 u120 120)⟩,⟨(R u65 Z853 65),(R u107 Z2432 107),(R (R Z5205 u86 86) u120 120),(R u65 Z853 65)⟩,⟨(R u121 Z1279 121),(R u117 Z2864 117),(R Z5391 u114 114),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1720,(R Z4651 u114 114),(R Z5697 u114 114)⟩,⟨(R Z647 u69 69),(R (R Z2082 u102 102) u120 120),(R Z4882 u12 12),(R (R Z5866 u120 120) u124 124)⟩,⟨(R u91 Z961 91),Z2489,(R (R Z5275 u86 86) u124 124),(R u91 Z961 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R u121 Z2961 121),Z5411,(R (R u91 Z1390 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1490,(R (R Z3263 u123 123) u125 125),(R Z5578 u120 120)⟩,⟨Z436,Z1818,(R (R Z4774 u12 12) u86 86),(R (R Z5742 u102 102) u114 114)⟩,⟨(R u71 Z742 71),(R (R (R Z2188 u108 108) u110 110) u122 122),Z4942,(R (R Z7529 u28 28) u116 116)⟩,⟨(R u7 Z1146 7),Z2655,Z5340,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1597 91),Z3756,(R (R Z5650 u120 120) u124 124)⟩,⟨Z485,Z1937,(R Z4814 u12 12),(R Z5781 u124 124)⟩,⟨Z800,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5036 u114 114),(R (R Z7757 u28 28) u116 116)⟩,⟨(R (R Z1232 u86 86) u120 120),(R u118 (R u117 Z2749 117) 118),(R Z5366 u102 102),(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u65 Z1689 65),(R Z4251 u86 86),(R Z5681 u114 114)⟩,⟨(R Z597 u108 108),Z2030,(R (R Z4849 u12 12) u102 102),(R (R Z5841 u114 114) u124 124)⟩,⟨Z864,Z2437,(R Z5242 u86 86),Z864⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2876 u120 120),Z5396,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z361 71),Z1729,(R (R Z4687 u114 114) u124 124),(R (R Z5705 u120 120) u124 124)⟩,⟨Z654,(R u121 Z2115 121),(R (R Z4887 u12 12) u124 124),(R (R Z6846 u28 28) u116 116)⟩,⟨(R u84 Z1017 84),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z5289 u86 86) u120 120),(R u84 Z1017 84)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R u57 Z3019 57),(R Z5519 u124 124),(R u91 (R u84 Z1422 84) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1498 u94 94) u125 125),Z3373,(R Z5595 u120 120)⟩,⟨Z469,Z1857,(R (R Z4783 u12 12) u86 86),(R (R (R Z5750 u102 102) u120 120) u124 124)⟩,⟨Z758,(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z4950 u124 124),(R (R Z7695 u28 28) u116 116)⟩,⟨(R u71 Z1163 71),(R Z2665 u123 123),Z5347,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1614,(R (R Z3983 u12 12) u86 86),(R Z5656 u102 102)⟩,⟨Z489,(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z4825 u12 12),Z5818⟩,⟨Z804,Z2334,(R Z5046 u114 114),(R (R (R Z7764 u28 28) u108 108) u116 116)⟩,⟨(R u57 Z1245 57),(R u117 Z2764 117),(R (R Z5371 u102 102) u124 124),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u65 Z1698 65),Z4311,Z5686⟩,⟨Z615,Z2044,(R (R Z4858 u12 12) u102 102),Z5846⟩,⟨(R u84 Z904 84),(R u107 Z2444 107),(R Z5251 u86 86),(R u84 Z904 84)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5401 u124 124),(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1759 u102 102) u114 114),(R Z4703 u124 124),(R (R Z5711 u102 102) u114 114)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u121 (R u107 Z2123 107) 121),(R (R (R Z4892 u12 12) u114 114) u124 124),(R Z6995 u28 28)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u121 Z2547 121),(R Z5293 u86 86),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5526 u114 114),(R u91 (R u84 Z1428 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1557,Z3469,(R Z5626 u114 114)⟩,⟨Z476,(R (R Z1869 u108 108) u116 116),(R (R Z4788 u12 12) u102 102),(R Z5768 u114 114)⟩,⟨Z790,(R (R u107 Z2241 107) u123 123),(R Z4989 u124 124),(R (R Z7739 u28 28) u116 116)⟩,⟨(R u71 Z1172 71),Z2671,Z5353,(R u71 Z1172 71)⟩⟩,⟨⟨(R u84 Z184 84),Z1640,(R (R Z4038 u12 12) u120 120),(R (R Z5661 u102 102) u124 124)⟩,⟨(R u107 Z523 107),(R u71 Z2012 71),(R Z4839 u12 12),(R Z5827 u114 114)⟩,⟨(R u65 Z845 65),Z2401,(R Z5056 u124 124),(R Z7806 u116 116)⟩,⟨(R u121 Z1271 121),Z2831,Z5377,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1704 65),(R Z4567 u114 114),(R Z5691 u124 124)⟩,⟨Z632,Z2074,(R (R Z4865 u12 12) u120 120),(R Z5856 u114 114)⟩,⟨(R u84 Z947 84),Z2472,(R (R (R Z5266 u86 86) u102 102) u124 124),(R u84 Z947 84)⟩,⟨(R u91 Z1370 91),(R u57 Z2941 57),(R (R Z5406 u114 114) u124 124),(R u91 Z1370 91)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1787 u43 43),(R Z4739 u12 12),(R Z5716 u102 102)⟩,⟨(R (R Z701 u94 94) u110 110),Z2151,(R Z4897 u12 12),(R Z7000 u28 28)⟩,⟨(R (R Z1070 u69 69) u86 86),Z2576,(R (R (R Z5301 u86 86) u114 114) u124 124),(R (R Z1070 u69 69) u86 86)⟩,⟨(R u84 Z1437 84),Z3231,(R Z5535 u102 102),(R u84 Z1437 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5572 u114 114)⟩,⟨(R u65 Z428 65),(R u107 Z1805 107),(R Z4750 u12 12),(R (R Z5738 u102 102) u114 114)⟩,⟨(R u71 Z733 71),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4935 u86 86) u124 124),(R (R Z7135 u28 28) u116 116)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2613,Z5328,(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1585 91),Z3613,(R (R Z5640 u114 114) u120 120)⟩,⟨Z481,Z1925,(R (R Z4796 u12 12) u120 120),(R (R Z5777 u114 114) u124 124)⟩,⟨Z797,Z2295,(R (R Z5006 u102 102) u114 114),(R (R Z7752 u28 28) u116 116)⟩,⟨(R Z1203 u20 20),Z2680,(R Z5361 u124 124),(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1658 u94 94) u128 128),(R Z4227 u86 86),(R Z5669 u120 120)⟩,⟨Z593,(R u71 Z2022 71),(R (R Z4846 u12 12) u120 120),(R Z5837 u124 124)⟩,⟨(R u65 Z854 65),(R u107 Z2433 107),(R (R Z5206 u86 86) u124 124),(R u65 Z854 65)⟩,⟨(R u121 Z1280 121),(R u117 Z2865 117),Z5392,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1723,Z4655,(R Z5699 u120 120)⟩,⟨(R Z650 u69 69),Z2083,(R (R Z4883 u12 12) u114 114),(R Z5867 u120 120)⟩,⟨(R u84 Z997 84),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5276 u86 86),(R u84 Z997 84)⟩,⟨(R (R u91 Z1391 91) u123 123),(R u121 Z2962 121),(R (R Z5415 u120 120) u124 124),(R (R u91 Z1391 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1495 u94 94) u125 125),Z3319,(R Z5579 u124 124)⟩,⟨Z440,Z1820,(R (R Z4777 u12 12) u86 86),(R (R Z5744 u102 102) u120 120)⟩,⟨(R u71 Z745 71),(R u107 Z2226 107),(R Z4946 u114 114),(R (R Z7595 u28 28) u116 116)⟩,⟨(R u7 Z1149 7),(R (R Z2660 u116 116) u123 123),Z5342,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1598 91),Z3854,(R Z5652 u124 124)⟩,⟨Z486,(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z4816 u12 12),(R (R Z5786 u120 120) u124 124)⟩,⟨Z801,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5042 u114 114),(R Z7758 u28 28)⟩,⟨Z1235,(R u118 (R u117 Z2752 117) 118),(R (R Z5367 u102 102) u114 114),Z1235⟩⟩,⟨⟨Z247,(R u65 Z1692 65),Z4295,Z5682⟩,⟨(R Z598 u108 108),Z2033,(R (R Z4852 u12 12) u102 102),(R Z5842 u114 114)⟩,⟨Z871,(R u107 Z2438 107),(R (R Z5245 u86 86) u124 124),Z871⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2897,(R Z5397 u114 114),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z362 71),Z1731,(R Z4691 u114 114),(R Z5706 u120 120)⟩,⟨Z663,(R u121 Z2117 121),(R Z4888 u12 12),(R Z6957 u116 116)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2507,(R (R Z5290 u86 86) u124 124),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u91 Z1423 91),(R u57 Z3020 57),Z5522,(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1553,Z3382,(R Z5596 u124 124)⟩,⟨Z470,(R (R Z1865 u108 108) u116 116),(R Z4785 u12 12),(R (R Z5752 u102 102) u124 124)⟩,⟨Z774,(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z4973 u114 114),(R Z7733 u28 28)⟩,⟨(R u71 Z1165 71),Z2667,(R Z5350 u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z4027 u12 12) u114 114),(R (R Z5657 u102 102) u114 114)⟩,⟨Z491,(R u7 Z1990 7),(R Z4826 u12 12),Z5822⟩,⟨Z806,(R (R Z2342 u110 110) u125 125),(R Z5048 u120 120),(R (R Z7765 u28 28) u108 108)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R u117 Z2771 117) u125 125),(R Z5372 u102 102),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R u65 Z1700 65),Z4403,(R Z5687 u114 114)⟩,⟨Z618,Z2046,(R Z4861 u12 12),(R (R Z5850 u120 120) u124 124)⟩,⟨(R (R Z915 u86 86) u114 114),Z2451,(R (R Z5256 u86 86) u124 124),(R (R Z915 u86 86) u114 114)⟩,⟨(R Z1338 u122 122),(R (R (R Z2904 u54 54) u64 64) u184 184),Z5402,(R Z1338 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1761 u102 102) u114 114),Z4707,(R Z5712 u102 102)⟩,⟨Z679,(R u121 (R u107 Z2125 107) 121),(R (R Z4893 u12 12) u114 114),(R Z6996 u28 28)⟩,⟨Z1023,(R u121 Z2548 121),(R (R Z5296 u86 86) u124 124),Z1023⟩,⟨(R u84 Z1431 84),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5527,(R u84 Z1431 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1574 u27 27),Z3501,Z5627⟩,⟨Z477,(R (R Z1870 u108 108) u116 116),(R Z4789 u12 12),(R Z5771 u120 120)⟩,⟨Z791,Z2253,(R Z4996 u114 114),(R Z7742 u28 28)⟩,⟨(R u71 Z1175 71),Z2672,Z5355,(R u71 Z1175 71)⟩⟩,⟨⟨Z185,(R Z1653 u94 94),(R (R Z4042 u12 12) u124 124),(R Z5662 u102 102)⟩,⟨(R u91 Z525 91),(R u71 Z2013 71),(R Z4841 u12 12),(R Z5829 u120 120)⟩,⟨(R u65 Z847 65),Z2404,(R Z5198 u86 86),(R Z7808 u108 108)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2832,(R Z5379 u120 120),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1706,Z4571,(R Z5693 u114 114)⟩,⟨Z635,(R (R Z2077 u102 102) u120 120),(R (R Z4866 u12 12) u124 124),(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨(R u91 (R u84 Z948 84) 91),(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z5269 u86 86),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u91 Z1379 91),(R u57 Z2945 57),(R Z5407 u114 114),(R u91 Z1379 91)⟩⟩,⟨⟨(R u65 Z415 65),(R u107 Z1793 107),(R (R Z4745 u12 12) u114 114),(R (R Z5726 u102 102) u114 114)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z4901 u12 12) u120 120) u124 124),(R Z7058 u28 28)⟩,⟨Z1077,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5305 u86 86) u124 124),Z1077⟩,⟨Z1447,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5540 u102 102) u124 124),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5574 u114 114) u120 120)⟩,⟨(R u65 Z430 65),(R u107 Z1808 107),(R (R Z4768 u12 12) u86 86),(R (R (R Z5740 u102 102) u114 114) u120 120)⟩,⟨(R u71 Z739 71),(R (R Z2186 u108 108) u122 122),(R Z4936 u86 86),(R (R Z7360 u28 28) u116 116)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z2634 u179 179),Z5333,(R (R (R Z1102 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1586 91),Z3642,(R (R Z5641 u114 114) u124 124)⟩,⟨Z482,Z1928,(R (R Z4797 u12 12) u124 124),(R Z5778 u114 114)⟩,⟨Z798,Z2310,(R Z5015 u114 114),(R Z7754 u28 28)⟩,⟨(R u84 Z1213 84),Z2683,Z5362,(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u1 Z1663 1),(R (R Z4245 u86 86) u124 124),(R Z5670 u124 124)⟩,⟨(R Z595 u108 108),(R u71 Z2023 71),(R (R Z4847 u12 12) u124 124),(R Z5838 u114 114)⟩,⟨(R u65 Z856 65),(R u107 Z2434 107),(R (R Z5233 u86 86) u124 124),(R u65 Z856 65)⟩,⟨Z1288,(R u117 Z2866 117),(R Z5394 u120 120),Z1288⟩⟩,⟨⟨(R u7 Z335 7),Z1724,(R Z4675 u114 114),(R Z5700 u124 124)⟩,⟨(R Z651 u69 69),(R u57 Z2089 57),(R Z4884 u12 12),(R Z5868 u124 124)⟩,⟨(R u84 Z999 84),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z5286 u86 86) u114 114),(R u84 Z999 84)⟩,⟨(R (R u91 Z1392 91) u123 123),(R u121 Z2963 121),(R Z5416 u120 120),(R (R u91 Z1392 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1496 u94 94) u125 125),Z3327,(R (R Z5584 u120 120) u124 124)⟩,⟨Z459,Z1845,(R (R (R Z4781 u12 12) u86 86) u120 120),(R (R Z5745 u102 102) u124 124)⟩,⟨(R u71 Z746 71),(R u107 Z2228 107),Z4947,(R (R Z7650 u28 28) u116 116)⟩,⟨(R u71 Z1158 71),(R (R Z2661 u116 116) u123 123),Z5344,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1603,Z3866,(R Z5653 u102 102)⟩,⟨Z487,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4819 u12 12),(R Z5788 u124 124)⟩,⟨Z802,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5044 u114 114) u120 120),(R (R Z7761 u28 28) u116 116)⟩,⟨(R u57 Z1242 57),(R u118 (R u117 Z2755 117) 118),(R Z5368 u102 102),(R u57 Z1242 57)⟩⟩,⟨⟨Z267,(R u65 Z1694 65),(R Z4305 u124 124),(R Z5684 u120 120)⟩,⟨Z599,Z2041,(R (R Z4854 u12 12) u102 102),(R Z5844 u120 120)⟩,⟨Z882,(R u107 Z2439 107),(R Z5246 u86 86),Z882⟩,⟨Z1322,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5398,Z1322⟩⟩,⟨⟨(R u71 Z364 71),Z1740,(R Z4698 u120 120),(R Z5707 u124 124)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u121 Z2119 121),(R (R Z4889 u12 12) u114 114),(R Z6992 u28 28)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u57 Z2509 57),(R Z5291 u86 86),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R u57 Z3029 57),Z5524,(R u91 (R u84 Z1425 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1555,Z3384,(R Z5611 u114 114)⟩,⟨Z472,(R Z1866 u108 108),(R Z4786 u12 12),(R Z5766 u124 124)⟩,⟨(R Z780 u12 12),(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z4977 u124 124),(R Z7735 u28 28)⟩,⟨(R u71 Z1167 71),Z2668,Z5351,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z4030 u12 12),(R Z5658 u102 102)⟩,⟨Z492,(R u7 Z1995 7),(R (R Z4832 u12 12) u114 114),(R (R Z5825 u114 114) u120 120)⟩,⟨Z808,(R (R Z2344 u110 110) u125 125),(R Z5049 u124 124),(R (R Z7768 u28 28) u116 116)⟩,⟨(R u121 Z1268 121),Z2825,Z5375,(R u121 Z1268 121)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u65 Z1701 65),Z4451,Z5688⟩,⟨Z620,Z2047,(R (R Z4862 u12 12) u114 114),(R (R Z5854 u114 114) u120 120)⟩,⟨(R (R Z938 u20 20) u27 27),Z2454,(R Z5257 u86 86),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u57 Z2939 57),(R Z5403 u114 114),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1763 u102 102) u114 114),(R (R Z4734 u12 12) u86 86),(R (R Z5714 u102 102) u120 120)⟩,⟨Z680,(R u121 Z2126 121),(R (R Z4895 u12 12) u120 120),(R Z6998 u28 28)⟩,⟨(R u117 Z1064 117),(R u121 (R u117 Z2550 117) 121),(R Z5297 u86 86),(R u117 Z1064 117)⟩,⟨Z1432,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5529 u120 120),Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u91 Z1580 91),Z3546,(R Z5632 u114 114)⟩,⟨Z478,Z1871,(R Z4792 u12 12),(R Z5772 u124 124)⟩,⟨Z794,Z2254,Z4997,(R Z7743 u28 28)⟩,⟨Z1182,Z2674,Z5356,Z1182⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1654 u94 94) u128 128),Z4103,Z5664⟩,⟨(R u107 (R u91 Z529 91) 107),(R u71 Z2016 71),(R Z4842 u12 12),Z5831⟩,⟨(R u65 Z849 65),(R u107 Z2428 107),(R Z5200 u86 86),(R Z7810 u116 116)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u117 Z2862 117),(R Z5380 u124 124),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1712,Z4631,(R (R Z5695 u114 114) u120 120)⟩,⟨Z644,(R (R Z2079 u102 102) u120 120),(R Z4867 u12 12),(R (R Z5861 u114 114) u120 120)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z5270 u86 86),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u91 Z1381 91),(R u57 Z2946 57),(R Z5409 u120 120),(R u91 Z1381 91)⟩⟩,⟨⟨(R u65 Z418 65),Z1794,(R Z4746 u12 12),(R (R Z5730 u102 102) u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4902 u12 12) u120 120),(R Z7097 u28 28)⟩,⟨Z1088,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5306 u86 86),Z1088⟩,⟨Z1461,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5549 u124 124),Z1461⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13191 ok13191)
