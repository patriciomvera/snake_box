import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035922481624170540) (lf 9127378952) (lf 57349)) (node (lf 1351717) (lf 9150666008041444212760) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 136347495596090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011597390000) (lf 8855473106447699329120) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 110511187435657) (lf 1008911876090232839) (lf 882787996242837526) (lf 110511187435657)) (node (lf 97318390292621) (lf 8486529189186280128556) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973385237) (lf 8486484164185122619456) (lf 5973385237) (lf 5973385237)) (node (lf 1720444884026638398) (lf 1130525561656688652) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 119856096428122) (lf 7010555475006696325162) (lf 14161191059)) (node (lf 1098981675319459988) (lf 9150548929844295155764) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 69825498701915) (lf 1035937873914544200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 1103503965503078436) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 83571339903000) (lf 999906875724726340) (lf 50031738740763)) (node (lf 14161633475) (lf 1026920777310175286) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 1026943867054456916) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 16442392646) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1138823) (lf 98965375500340) (lf 936823495189987336) (lf 1138823)) (node (lf 15369412773) (lf 864785690750566444) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 1080987063388209210) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 1080989263351119972) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1008916276754251848) (lf 855768596293861402) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 819754093328646196) (lf 7449485359) (lf 7449485359)) (node (lf 135254360342678) (lf 1080969472141819968) (lf 135254360342678) (lf 135254360342678)) (node (lf 3318163) (lf 1130488178931875862) (lf 3318163) (lf 3318163))) (node (node (lf 10268876933) (lf 1080989262411497483) (lf 1071950177185087530) (lf 10268876933)) (node (lf 1414164371814629418) (lf 1080962874132480052) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610177982670) (lf 981902372551442508) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244337) (lf 1130507971483648042) (lf 3244337) (lf 3244337))) (node (node (lf 12684796045) (lf 900803495471939608) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 1008906379203444790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098313) (lf 136347495776340) (lf 8121098313) (lf 8121098313)) (node (lf 3457387) (lf 1130534363252768862) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 100064887128118) (lf 8781415867995595816972) (lf 1409392645)) (node (lf 11879637129) (lf 7896107278036934131756) (lf 11879637129) (lf 11879637129)) (node (lf 1071978771065200842) (lf 8043681241621995257920) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7986798679) (lf 1130493675550572552) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 131950724382796) (lf 8781415881189735350308) (lf 1695883)) (node (lf 11216124835161333661712) (lf 8265006135112823734324) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865737) (lf 1035937872303784008) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 1130494776270176282) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 774702702684110872) (lf 111063425695806) (lf 118209782145171)) (node (lf 69823216705591) (lf 864791189114060854) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668512) (lf 123152416637004) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522875) (lf 1130534360165761072) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 1035911484024717336) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 105558753935418) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 9150593984532266614870) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 675614716802023432) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7231862348606289805445) (lf 126453166161978) (lf 9932832788) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 94566456328236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322158224) (lf 105561572606016) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181909236) (lf 1130525561388253192) (lf 17181909236) (lf 17181909236))) (node (node (lf 11879456909) (lf 136348770959444) (lf 107763280150566) (lf 11879456909)) (node (lf 3959840787) (lf 1035926877187440692) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 8855419050058031251528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 16442982432) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233353) (lf 7084369463003828371480) (lf 882809985267433534) (lf 48930482233353)) (node (lf 141300197744801) (lf 8855337975369133785142) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806309) (lf 131949851967564) (lf 6778806309) (lf 6778806309)) (node (lf 3342663) (lf 1130511271360757822) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454617) (lf 8412724187497681911832) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455598217) (lf 109959619084346) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584211025) (lf 1008926171754922074) (lf 7584211025) (lf 7584211025)) (node (lf 83571944095768) (lf 747672309632122888) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 155655) (lf 94567329153068) (lf 7453340364479616499720) (lf 155655)) (node (lf 55528894275589) (lf 810742496027377708) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263322349706) (lf 1026938369496236090) (lf 113263322349706) (lf 113263322349706)) (node (lf 1666396739890462770) (lf 123153758896224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1138699) (lf 1035933476740448320) (lf 936831191771381782) (lf 1138699)) (node (lf 130304007577741) (lf 1026915281496997932) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 8486511185782886891584) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 1130494775867523092) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 119856096591962) (lf 104465013653546) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 8412724202890844700724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 9150666034429723279432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 1130500274633703462) (lf 3260711) (lf 3260711))) (node (node (lf 10404369013426501148682) (lf 8043645190834743672856) (lf 130849266401350) (lf 10404369013426501148682)) (node (lf 46734412161093) (lf 1116992771199762486) (lf 46734412161093) (lf 46734412161093)) (node (lf 135255434215590) (lf 1117015860944044116) (lf 135255434215590) (lf 135255434215590)) (node (lf 3318163) (lf 138004682096710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 100064886734902) (lf 7453160222693544607756) (lf 1204363)) (node (lf 125906229436549) (lf 1008900880973905964) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214727) (lf 1117018059967332410) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 9150666050922397696102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774698310208405636) (lf 1117002668079775816) (lf 8781559990880253329434) (lf 774698310208405636)) (node (lf 4228243495) (lf 8855256909476329340980) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 981894675969966152) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 1130496975025029142) (lf 3482023) (lf 3482023))) (node (node (lf 810731505810817156) (lf 1080990361923141639) (lf 1071950177185234986) (lf 810731505810817156)) (node (lf 12953559221) (lf 864791188308705334) (lf 12953559221) (lf 12953559221)) (node (lf 6510338081) (lf 117654858416204) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 1130517867088445482) (lf 3424565) (lf 3424565))) (node (node (lf 103364428988556) (lf 83568521478168) (lf 103364428988556) (lf 103364428988556)) (node (lf 56630687899719) (lf 8855464076158700388406) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 136347898544212) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 630578720528236552) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 5100748807) (lf 114358605185036) (lf 4630683653)) (node (lf 96768164659336) (lf 8855337969871575646252) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750363153) (lf 8855337980866691924032) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 16442785800) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 117657073008724) (lf 11006574628) (lf 1140957193)) (node (lf 106114751766673) (lf 900818887158333492) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 109959619182664) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 16845586458) (lf 3162383) (lf 3162383))) (node (node (lf 963870386017198214) (lf 8855211858086892765208) (lf 130854635290686) (lf 963870386017198214)) (node (lf 12886466742) (lf 8265006136212335362102) (lf 12886466742) (lf 12886466742)) (node (lf 6913040483) (lf 1035953265466703948) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 2007110) (lf 3440961) (lf 3440961))) (node (node (lf 10625612834976808763408) (lf 83571340115992) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964745) (lf 1026926274868150330) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 1026938371241181270) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 7010456377123196321800) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 131950724382778) (lf 87970996813846) (lf 581639)) (node (lf 11544125578) (lf 1035922479140995116) (lf 11544125578) (lf 11544125578)) (node (lf 1080987069898621072) (lf 1026926274868314176) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056381) (lf 1130488178260787212) (lf 2056381) (lf 2056381))) (node (node (lf 14026940553) (lf 1035945571099918422) (lf 11140792358) (lf 14026940553)) (node (lf 12282388643) (lf 98964502839348) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1008916274808094792) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490073) (lf 1130514567882424352) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421454856) (lf 8412535036313332006936) (lf 104459510792254) (lf 10330573015638421454856)) (node (lf 1153027620231151792) (lf 963870381587398710) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307497435301) (lf 1026938369496236116) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293515) (lf 138001460691006) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 1008889887871205400) (lf 2617548835) (lf 2617548835)) (node (lf 13490487432) (lf 123151745384506) (lf 13490487432) (lf 13490487432)) (node (lf 1657386792661942320) (lf 8855473103149164445786) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1116976279800709144) (lf 8781397851398063046664) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 548883) (lf 98965375254580) (lf 882780299661443080) (lf 548883)) (node (lf 12148056227) (lf 8412526040109193527340) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1026940568519524410) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 1035953265735155812) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 1116998270033264704) (lf 747682205236772890) (lf 614411)) (node (lf 8707709976289488486564) (lf 1035922480751755308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 1026926275271098432) (lf 52232641372183) (lf 52232641372183)) (node (lf 1157561459784024256) (lf 16845537300) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 46732801122323) (lf 1035951068926492768) (lf 855777392386883626) (lf 46732801122323)) (node (lf 135802505322647) (lf 8486529193584326639668) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195735) (lf 119852807913548) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 137999849930790) (lf 3195179) (lf 3195179))) (node (node (lf 10805797013) (lf 9150449835259330035736) (lf 8781650089261079969866) (lf 10805797013)) (node (lf 55531042021381) (lf 8855401025763917086774) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121016421) (lf 1080989262411497556) (lf 8121016421) (lf 8121016421)) (node (lf 3391845) (lf 1130525565817438282) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 100064886882358) (lf 7010501415318493364236) (lf 1597587)) (node (lf 10847144907794593103878) (lf 7379562415175108132908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 126452293746746) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 131949851967594) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 117656804573260) (lf 7674593220167616217120) (lf 385035)) (node (lf 35737416622125) (lf 98961684119604) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769431) (lf 109958276939848) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 1130507970141470742) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 126452293746699) (lf 8191210149419573297200) (lf 47832447000599)) (node (lf 1548469) (lf 963870381587251254) (lf 1548469) (lf 1548469)) (node (lf 6510288929) (lf 1008926169741606988) (lf 6510288929) (lf 6510288929)) (node (lf 3359031) (lf 16443113520) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 83569997873176) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 9150620988537844842550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 981902373625217110) (lf 15906676909) (lf 15906676909)) (node (lf 3359091) (lf 5682272789415183171592) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 117657073008698) (lf 7674701295563557027852) (lf 11074084997)) (node (lf 1400875) (lf 963864884029259820) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 963875879145537600) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117028512710705334) (lf 134699301781512) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214731785) (lf 125353654517844) (lf 7231889380094826070054) (lf 2214731785)) (node (lf 16174817457) (lf 8855337974269622157364) (lf 16174817457) (lf 16174817457)) (node (lf 103971162662587912732344344) (lf 8486466154184659615816) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293455) (lf 1130514567479771162) (lf 3293455) (lf 3293455))) (node (node (lf 13745439023113) (lf 810731501447970840) (lf 15972810822) (lf 13745439023113)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 125352782102604) (lf 7181459491) (lf 7181459491)) (node (lf 3195205) (lf 16443375696) (lf 3195205) (lf 3195205))) (node (node (lf 10805780625) (lf 8486466127796380549144) (lf 10805780625) (lf 10805780625)) (node (lf 44535120437257) (lf 1116998268757737530) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332299202606) (lf 9150666042126304673878) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408255) (lf 8191047997842755108872) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 900825483422728199) (lf 96767089967126) (lf 1122313)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 1116998268757901376) (lf 5839151123) (lf 5839151123)) (node (lf 2007277) (lf 1130496974353940492) (lf 2007277) (lf 2007277))) (node (node (lf 7674638256168252833928) (lf 1117010364392734806) (lf 8191210143922015158310) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 1035926877187506228) (lf 169328347856932) (lf 169328347856932)) (node (lf 794715) (lf 8486529204579442917448) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 1130494776941264932) (lf 3277083) (lf 3277083))) (node (node (lf 88520954912905) (lf 864774695634288664) (lf 936853182003937342) (lf 88520954912905)) (node (lf 1153027620096835744) (lf 1035927976699068470) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9003074083391570215076) (lf 1117010363385823316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260753) (lf 138001863196740) (lf 3260753) (lf 3260753))) (node (node (lf 11476967587) (lf 1026904286380720152) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 131948912148538) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507191877809) (lf 1080983765792981082) (lf 132507191877809) (lf 132507191877809)) (node (lf 864785695783780396) (lf 7453250292487068925960) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1138821) (lf 1008905281906409524) (lf 74772696842248) (lf 1138821)) (node (lf 12148121765) (lf 819749695819005996) (lf 12148121765) (lf 12148121765)) (node (lf 5167996941) (lf 1117012562409111610) (lf 5167996941) (lf 5167996941)) (node (lf 2023635) (lf 1080989262411546724) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 109956800512007) (lf 8781442897289941483546) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1116987274044571692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804653068439) (lf 8855473088855513284672) (lf 135804653068439) (lf 135804653068439)) (node (lf 3219847) (lf 1130514567077117972) (lf 3219847) (lf 3219847))) (node (node (lf 10182981044251920580612) (lf 1117015862219309152) (lf 882798990151155754) (lf 10182981044251920580612)) (node (lf 1107986125593821334) (lf 1035926877456089140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708973774) (lf 7114227788) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391789) (lf 1130525563401519142) (lf 3391789) (lf 3391789))) (node (node (lf 12684845205) (lf 7896107267041817853976) (lf 12684845205) (lf 12684845205)) (node (lf 125907571876035) (lf 981884781439172662) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016393) (lf 1080990361923141716) (lf 8121016393) (lf 8121016393)) (node (lf 3342697) (lf 1130525566220091472) (lf 3342697) (lf 3342697)))) (node (node (node (lf 872488965) (lf 1008906381418037302) (lf 8781397853597086302220) (lf 872488965)) (node (lf 15503646887) (lf 864785693569187884) (lf 15503646887) (lf 15503646887)) (node (lf 16040730831) (lf 136347898544186) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 1130484879457419272) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 123154631229516) (lf 91270471270436) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 1035926877187293236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882073) (lf 963880277192114248) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 1130525562327777302) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 9329164394) (lf 999895880608448560) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 1035927976698921014) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490593) (lf 1117012562409111628) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 1130514568956166192) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 963853888913047576) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1080963974583681078) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 8412724221582542372950) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 7231799291609604079624) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 123154631229498) (lf 82473304375316) (lf 13221601413)) (node (lf 32438747488291) (lf 1035922479140929580) (lf 32438747488291) (lf 32438747488291)) (node (lf 123709085524113) (lf 1035933474257207360) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200477940) (lf 1130517864806744072) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5436088337) (lf 131948912214023) (lf 96768163708966) (lf 5436088337)) (node (lf 1466419) (lf 963869282075770932) (lf 1466419) (lf 1466419)) (node (lf 6376087627) (lf 963880279876485192) (lf 6376087627) (lf 6376087627)) (node (lf 3227925) (lf 1130534358689366042) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346057) (lf 8855247886883911794712) (lf 130855843250256) (lf 48929945346057)) (node (lf 1441187619047604256) (lf 900819986669961270) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 126452293746764) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 16443490398) (lf 3211591) (lf 3211591))) (node (node (lf 15100813457) (lf 963853891597418520) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 981894675969933370) (lf 5973352521) (lf 5973352521)) (node (lf 16108085454) (lf 8486511200076538052698) (lf 16108085454) (lf 16108085454)) (node (lf 136348770959367) (lf 6272640657369000624136) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 9740205143286557491204) (lf 105562176651328) (lf 122055857782806) (lf 9740205143286557491204)) (node (lf 1351106279510458404) (lf 8486484153190006341676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 8412679173491640680512) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 1130507969470382092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 1071947978161831974) (lf 1812127763)) (node (lf 1098981675319574692) (lf 98964502904884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794701) (lf 1026930674659786824) (lf 794701) (lf 794701)) (node (lf 3277089) (lf 16845668388) (lf 3277089) (lf 3277089))) (node (node (lf 84122707067016) (lf 1008889885857628184) (lf 8781650082664010203198) (lf 84122707067016)) (node (lf 5033746499) (lf 100064014467126) (lf 5033746499) (lf 5033746499)) (node (lf 7449927719) (lf 1035947767908483156) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 1130534361507938372) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 1035911485635477528) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 123151745450042) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731837104) (lf 8855464099248444571744) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 94567328743468) (lf 7010555456314998652936) (lf 94567328743468) (lf 94567328743468)))))) (node (node (node (node (node (lf 155653) (lf 94567328989228) (lf 111059801817096) (lf 155653)) (node (lf 55528894275619) (lf 1080947481909264408) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416439491) (lf 8456405050) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 9150621011627589025888) (lf 974947) (lf 974947))) (node (node (lf 13490069641) (lf 1008911876090232843) (lf 82469278236694) (lf 13490069641)) (node (lf 95119232770189) (lf 1026915280154820652) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 8855419045659984740416) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884494345342271550) (lf 1130534357749841932) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10403111059) (lf 1080983766665396314) (lf 792726997603581994) (lf 10403111059)) (node (lf 1499191) (lf 963869284760207412) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 1080973869248757832) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 1130525563267301412) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 7379562404179991855128) (lf 1071967769371164742) (lf 50031738707987)) (node (lf 15235375299) (lf 1035927976699134006) (lf 15235375299) (lf 15235375299)) (node (lf 135255904018658) (lf 1035951066443415636) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211615) (lf 16845045830) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204359) (lf 1080962875944468532) (lf 999873890375893000) (lf 1204359)) (node (lf 15369281669) (lf 900814488306401324) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 1035953265466703930) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 1080990361923174502) (lf 1859795) (lf 1859795))) (node (node (lf 9887797121270329483274) (lf 1026930675532202056) (lf 8191210137324945391642) (lf 9887797121270329483274)) (node (lf 3154468903) (lf 819754093865517108) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145686) (lf 1116998269160849472) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326211) (lf 1130491477466808342) (lf 3326211) (lf 3326211))) (node (node (lf 12147957909) (lf 1117018061242564708) (lf 8781559999676346351658) (lf 12147957909)) (node (lf 1414164371814629402) (lf 98964503085108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1008923970718318668) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 1130511270018580522) (lf 3309873) (lf 3309873))) (node (node (lf 87971266199692) (lf 8855337958876459368472) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026930679425286276) (lf 9150593966940080570422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621357445350457416) (lf 8456585300) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3162479) (lf 5534653800828964536328) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 7010555458514021908492) (lf 2483134469)) (node (lf 11879620745) (lf 8265042159511796252716) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 8265042170506912530496) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1130494775062216712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 136348502523980) (lf 7010555471708161441828) (lf 1695879)) (node (lf 12953460909) (lf 8412580087702768582708) (lf 12953460909) (lf 12953460909)) (node (lf 48933972287513) (lf 109958277005384) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 1130496975293464602) (lf 3260685) (lf 3260685))) (node (node (lf 819738705199775878) (lf 774702703892070424) (lf 114361960628286) (lf 819738705199775878)) (node (lf 69823216705583) (lf 864791189650931766) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564843680) (lf 1080987063388209228) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 16443228222) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 83569997938712) (lf 35736342749209) (lf 35736342749209)) (node (lf 5436416071) (lf 963875879145439290) (lf 5436416071) (lf 5436416071)) (node (lf 61030076833839) (lf 8486529212276024311894) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506553) (lf 8191029983444245594120) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 7114014727) (lf 122055723565076) (lf 73735)) (node (lf 90068884532267570048622602) (lf 963864884029325356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080978823360086160) (lf 963875879145603136) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056411) (lf 1130534357481406472) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 9329164372) (lf 11140644902) (lf 14026940557)) (node (lf 12282405043) (lf 98963160662068) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 981894678385999944) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 16845635616) (lf 3293463) (lf 3293463))) (node (node (lf 10330320810210796666888) (lf 819738700165857304) (lf 7674728344649111994430) (lf 10330320810210796666888)) (node (lf 106115557105825) (lf 9150485880549023481910) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 136347898544204) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 138001460543550) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454609) (lf 8486511163792654336024) (lf 123708011454609) (lf 123708011454609)) (node (lf 13960290500) (lf 5637767226) (lf 13960290500) (lf 13960290500)) (node (lf 7584210993) (lf 8855464095949909688410) (lf 7584210993) (lf 7584210993)) (node (lf 83572212531224) (lf 7453232278088559411208) (lf 83572212531224) (lf 83572212531224))))) (node (node (node (node (lf 548871) (lf 98965375107124) (lf 8781505937789120135176) (lf 548871)) (node (lf 10773132750418740527108) (lf 7896017206044386557996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516682) (lf 1080981565829988410) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023669) (lf 9150666047623862812768) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 105562445267008) (lf 999881586957287446) (lf 106507)) (node (lf 103915460010125) (lf 1035922479409578028) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 8855446067257749012544) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952545) (lf 1130496974890811412) (lf 17248952545) (lf 17248952545))) (node (node (lf 7748434236364146507923) (lf 1026943867054456839) (lf 11409227818) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 8486511179185817124916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658228184424664121374) (lf 1080973870188331080) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 16443031590) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 8412580072309605793816) (lf 1071978764487606342) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 100064014532662) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255904018598) (lf 123153758814292) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342687) (lf 1130517869235929162) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 864791193341919286) (lf 7674521151578461880332) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1035922479140782124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 125352782102586) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1080990362862747750) (lf 2040053) (lf 2040053))) (node (node (lf 139271) (lf 109960223506504) (lf 999883785980543002) (lf 139271)) (node (lf 7449468967) (lf 864790088797077556) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 1008916274136842312) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 1130500273559961622) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1080990363735162982) (lf 104465416306736) (lf 1237015)) (node (lf 12953559213) (lf 900819985864540214) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1080981565829988428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 138000118513706) (lf 3473717) (lf 3473717))) (node (node (lf 103364831641740) (lf 963853888912982040) (lf 103364831641740) (lf 103364831641740)) (node (lf 56630687883331) (lf 1026920779055136822) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545428901930) (lf 8265123247394833252438) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408241) (lf 81372987424776) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 9328754746) (lf 9395961868) (lf 4630814725)) (node (lf 11141415048) (lf 9150485875051465343020) (lf 11141415048) (lf 11141415048)) (node (lf 101553310987325458780586000) (lf 9150485886046581620800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 16845438984) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 119856096297044) (lf 855774093852000292) (lf 2214731789)) (node (lf 132504104607917) (lf 7896107282434980642868) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 8043744296414825070664) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 1130507970409906202) (lf 3211535) (lf 3211535))) (node (node (lf 963870385950048390) (lf 9150359763266782461976) (lf 13154058308) (lf 963870385950048390)) (node (lf 1573055) (lf 8412580088802280210486) (lf 1573055) (lf 1573055)) (node (lf 7181475939) (lf 125351439925324) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 2056262) (lf 3473729) (lf 3473729))) (node (node (lf 10625756950164884619280) (lf 8043744270026546003992) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4899528713) (lf 1035933474257109050) (lf 4899528713) (lf 4899528713)) (node (lf 69826438291503) (lf 1035945569153761366) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 7231817306008113594376) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 136348770959418) (lf 91269531746326) (lf 1122439)) (node (lf 94569476931722) (lf 1080958476085788716) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 1035933474257272896) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 1130491476795719692) (lf 2105589) (lf 2105589))) (node (node (lf 11879587985) (lf 1035945568885194763) (lf 122056931524646) (lf 11879587985)) (node (lf 12282388627) (lf 963869282075836468) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 8855446071655795523656) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 1130517866417356832) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929301) (lf 8855256894083166552088) (lf 999903577189695550) (lf 88520954929301)) (node (lf 1153027620231151776) (lf 981884780365316150) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008066820260036) (lf 1035945568885194836) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178833) (lf 1130525565012131902) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 8486529178191163850776) (lf 2885984291) (lf 2885984291)) (node (lf 13960290440) (lf 125351037075514) (lf 13960290440) (lf 13960290440)) (node (lf 132507192107217) (lf 1035947769519194202) (lf 132507192107217) (lf 132507192107217)) (node (lf 83572212875288) (lf 93467615510536) (lf 83572212875288) (lf 83572212875288))))) (node (node (node (node (lf 548899) (lf 98965375320116) (lf 8191237149027105013768) (lf 548899)) (node (lf 15369281699) (lf 819749694074175532) (lf 15369281699) (lf 15369281699)) (node (lf 5436448843) (lf 1035947767908483130) (lf 5436448843) (lf 5436448843)) (node (lf 2007219) (lf 8855473108646722584676) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 105562445430848) (lf 8781397861293667696666) (lf 1155211)) (node (lf 8707655931444491223180) (lf 1080958476085968940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 8855464081656258527296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 1130507970007253012) (lf 3162371) (lf 3162371))) (node (node (lf 29138736029701) (lf 123154631311456) (lf 7453340383171314171946) (lf 29138736029701)) (node (lf 855784546461073558) (lf 8855464075059188760628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195727) (lf 123151745450060) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 1130514568285077542) (lf 3244331) (lf 3244331))) (node (node (lf 10805797005) (lf 864774699795087384) (lf 999913472794493008) (lf 10805797005)) (node (lf 97926090784102505085681668) (lf 9150548930943806783542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040457) (lf 1117018059967332436) (lf 6913040457) (lf 6913040457)) (node (lf 3457381) (lf 1130534361910591562) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 100064618512438) (lf 738667310608580620) (lf 1597603)) (node (lf 10847144912193109417990) (lf 864785691555921964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 131948912394298) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 136347898544234) (lf 8523817079) (lf 8523817079))) (node (node (lf 385055) (lf 117657073008716) (lf 104464342564896) (lf 385055)) (node (lf 35737416605713) (lf 963869282075623476) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 1080973869248512072) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 137998776188950) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 126453166358630) (lf 8781505959779352690736) (lf 84022336846697872777953286)) (node (lf 1548461) (lf 981884780365168694) (lf 1548461) (lf 1548461)) (node (lf 53332287299617) (lf 1035947767908483148) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 16845766704) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 1080947480969445400) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 1035927978309894198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957302001836) (lf 8855419057754612645974) (lf 131957302001836) (lf 131957302001836)) (node (lf 3391859) (lf 6272568599774962565128) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 119852807700487) (lf 855760900920426508) (lf 13221568645)) (node (lf 32438747504683) (lf 981879282807177260) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178595529) (lf 981890277923455040) (lf 132505178595529) (lf 132505178595529)) (node (lf 2039929) (lf 137997836664840) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 126450682986503) (lf 765703200816054310) (lf 3288473609)) (node (lf 16174686353) (lf 9150485879449511854132) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297584074776) (lf 963880278534307912) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326223) (lf 1130517866014703642) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 13556711498) (lf 48929945346069)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 126450951569484) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 16846028880) (lf 3227973) (lf 3227973))) (node (node (lf 12953329817) (lf 963853890255241240) (lf 12953329817) (lf 12953329817)) (node (lf 5973286981) (lf 105561572507706) (lf 5973286981) (lf 5973286981)) (node (lf 132507192058063) (lf 1080981566769725526) (lf 132507192058063) (lf 132507192058063)) (node (lf 3441023) (lf 87970057289736) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9739988966106397196292) (lf 900825487650652224) (lf 104463671476246) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 8486466138791496826924) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 105561572671552) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 1130500272888872972) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1117010364661170262) (lf 909818389160575014) (lf 1204243)) (node (lf 169328347856916) (lf 98963160727604) (lf 169328347856916) (lf 169328347856916)) (node (lf 745557) (lf 1026930673317609544) (lf 745557) (lf 745557)) (node (lf 3178785) (lf 1130496975964553252) (lf 3178785) (lf 3178785))) (node (node (lf 720660063086346376) (lf 900803493190123544) (lf 8781587032269226901566) (lf 720660063086346376)) (node (lf 1597507) (lf 100062672289846) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 117656200593492) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342673) (lf 134703328460868) (lf 3342673) (lf 3342673))) (node (node (lf 12013838499) (lf 1035911484293300248) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 136347495530554) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057660081) (lf 1117012562812010586) (lf 132507057660081) (lf 132507057660081)) (node (lf 94563100622855) (lf 765686709349597192) (lf 94563100622855) (lf 94563100622855))))) (node (node (node (node (lf 1204357) (lf 1026919677798285319) (lf 999873890375745544) (lf 1204357)) (node (lf 11611185285) (lf 8412535047308448284716) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 119855223881786) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 1117018059967381604) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 109960223162440) (lf 104463939911706) (lf 1155085)) (node (lf 3288719403) (lf 819754092120686644) (lf 3288719403) (lf 3288719403)) (node (lf 135254830145746) (lf 1035933475868033088) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227907) (lf 1130517865612050452) (lf 3227907) (lf 3227907))) (node (node (lf 10268876947) (lf 123154631475296) (lf 882798991359115306) (lf 10268876947)) (node (lf 1107989974220062870) (lf 8855473082258443518004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123160269373654) (lf 131948912214092) (lf 123160269373654) (lf 123160269373654)) (node (lf 3457325) (lf 1130534359494672422) (lf 3457325) (lf 3457325))) (node (node (lf 10805747853) (lf 8265042148516679974936) (lf 10805747853) (lf 10805747853)) (node (lf 125907571875973) (lf 981884782781349942) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098341) (lf 1117019159478976596) (lf 8121098341) (lf 8121098341)) (node (lf 3359083) (lf 1130534362313244752) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409359877) (lf 1026920777309929479) (lf 7010528436916257636364) (lf 1409359877)) (node (lf 1035927981061849222) (lf 864785694911365164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 900825483691229248) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 1130485978969063432) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 125353654517836) (lf 7010528450110397169700) (lf 1187979)) (node (lf 11216124826914795126800) (lf 7379562419573154644020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332425) (lf 981894675970031688) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 1130534358420930582) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 1117024658312331376) (lf 8781650074967428808752) (lf 100615582834835)) (node (lf 69823350956087) (lf 100062672142390) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345375905) (lf 119855223881804) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391803) (lf 1130517867491098672) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 981868287690965016) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 1116992771602710582) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 8486511197877514797142) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 675614715594063880) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 125351036928007) (lf 87970862596116) (lf 11074183301)) (node (lf 58827831894059) (lf 94565114150956) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178546321) (lf 105560230428736) (lf 132505178546321) (lf 132505178546321)) (node (lf 140754200477940) (lf 134699301928968) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5436219409) (lf 131948912214027) (lf 792724798580326438) (lf 5436219409)) (node (lf 3691421747) (lf 981883680853688372) (lf 3691421747) (lf 3691421747)) (node (lf 6376087579) (lf 8265123239698251857992) (lf 6376087579) (lf 6376087579)) (node (lf 3162391) (lf 1130494776672829472) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 9150395792063801491480) (lf 14898937944) (lf 18143619751945)) (node (lf 175926222913568) (lf 8265042165009354391606) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 131948912394316) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 16846143582) (lf 3227975) (lf 3227975))) (node (node (lf 15101075617) (lf 8265123213309972791320) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852041) (lf 1026930672914726970) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957436235982) (lf 1008926170412744794) (lf 131957436235982) (lf 131957436235982)) (node (lf 864774695634010119) (lf 91268592222216) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 9740205143287027277830) (lf 105562445086784) (lf 855766398478565398) (lf 9740205143287027277830)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 9150548936441364922432) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 137998105100300) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 1026940571136852058) (lf 8781559997477323096102) (lf 10134659219)) (node (lf 1098981675319574676) (lf 8265105214304626065460) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 696397) (lf 1035937872572366920) (lf 696397) (lf 696397)) (node (lf 3326241) (lf 1130507971080994852) (lf 3326241) (lf 3326241))) (node (node (lf 87971199107208) (lf 1026904284635545624) (lf 936856480001867844) (lf 87971199107208)) (node (lf 13624713411) (lf 963870381587464246) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 1080983764853276756) (lf 6912794663) (lf 6912794663)) (node (lf 3178841) (lf 138002265882694) (lf 3178841) (lf 3178841))) (node (node (lf 12013887651) (lf 1080947480969691160) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 125351037141050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1085498367919390896) (lf 9150612004428334268512) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 963864887586111532) (lf 792708307113869320) (lf 963864887586111532) (lf 963864887586111532)))))) (node (node (node (node (node (lf 286725) (lf 1080958477897957420) (lf 9127526408) (lf 286725)) (node (lf 29140078338053) (lf 1116976278928293912) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860593516738) (lf 981902372551442490) (lf 119860593516738) (lf 119860593516738)) (node (lf 974899) (lf 1035951068054077536) (lf 974899) (lf 974899))) (node (node (lf 13490135177) (lf 1008911878976176192) (lf 7674755344256643710998) (lf 13490135177)) (node (lf 130303739125901) (lf 8855464070661142249516) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704818709) (lf 981890280339488832) (lf 5704818709) (lf 5704818709)) (node (lf 17249018097) (lf 1130485979774369812) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 792726998811541546) (lf 12013723795)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1117002666804592712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 1130534359360454692) (lf 3211559) (lf 3211559))) (node (node (lf 10404224882845061103626) (lf 864774696976515096) (lf 114355115524166) (lf 10404224882845061103626)) (node (lf 1017928978064244931) (lf 100062672355382) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365720846502) (lf 123152416637012) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244383) (lf 134705073340486) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335431) (lf 1116991672963498036) (lf 8781650052977196253192) (lf 1335431)) (node (lf 125906229502117) (lf 94563100737580) (lf 125906229502117) (lf 125906229502117)) (node (lf 6376005711) (lf 125351439925306) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 1117019159479009382) (lf 1859763) (lf 1859763))) (node (node (lf 11611021453) (lf 1035937874786959432) (lf 8781505947684724785178) (lf 11611021453)) (node (lf 4228243499) (lf 7896026217641687826484) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951382) (lf 109956800544840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 1130493676490096662) (lf 3350935) (lf 3350935))) (node (node (lf 99516071190661) (lf 125353654730852) (lf 8781587021274110623786) (lf 99516071190661)) (node (lf 1414164371814563866) (lf 9150666023434607001652) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338137) (lf 1026938369496236108) (lf 6510338137) (lf 6510338137)) (node (lf 3375413) (lf 138000118366250) (lf 3375413) (lf 3375413))) (node (node (lf 103364831690900) (lf 9150485864056349065240) (lf 103364831690900) (lf 103364831690900)) (node (lf 125357547602052) (lf 8486529194683838267446) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076604459) (lf 1117024657037197396) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 7010393326728413020168) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630618117) (lf 100064887291958) (lf 792710506137124876) (lf 4630618117)) (node (lf 96768164659336) (lf 8412616112101741101100) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192783) (lf 8412616123096857378880) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 1130496974085505032) (lf 16712130791) (lf 16712130791))) (node (node (lf 113259362467974) (lf 136348770959436) (lf 792723700276658212) (lf 113259362467974)) (node (lf 11879686289) (lf 8486367063997741006900) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 1080973869248577608) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 1130500273828397082) (lf 3293453) (lf 3293453))) (node (node (lf 963853893275631750) (lf 774702704428941336) (lf 12751405118) (lf 963853893275631750)) (node (lf 69823216705567) (lf 7896071254737473241142) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589553824) (lf 1117015860944044108) (lf 140752589553824) (lf 140752589553824)) (node (lf 3375425) (lf 16845881406) (lf 3375425) (lf 3375425))) (node (node (lf 35736342700049) (lf 1080947480969510936) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120453641) (lf 981890277923356730) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 1026938369899003990) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 6125012661583527231496) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 9060565050) (lf 130851816718356) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1008900880974118956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 981890277923520576) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2105595) (lf 1130484879725854732) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 1008923973604081750) (lf 111061815083046) (lf 10805715081)) (node (lf 12148170915) (lf 1080962874132234292) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 8412724213885960978504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 1130507970812559392) (lf 3326231) (lf 3326231))) (node (node (lf 10330573015638421454868) (lf 819738700702728216) (lf 882809986475393086) (lf 10330573015638421454868)) (node (lf 141300197630113) (lf 900819989488533558) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603336999258325028) (lf 981902372551442516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 1130514569895690302) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453030032) (lf 8855446045267516456984) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114362699776136) (lf 117653516156986) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856716849) (lf 1026940570264436826) (lf 62129856716849) (lf 62129856716849)) (node (lf 963853892201398296) (lf 747672310840082440) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 286731) (lf 900818890580885556) (lf 882780298453483528) (lf 286731)) (node (lf 10773348923200854310916) (lf 8043591158634331406380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860392116362) (lf 117656200593466) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056437) (lf 1080987064327864416) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 1080969471201902599) (lf 91269800181786) (lf 221195)) (node (lf 130303739076749) (lf 8855473077860397006892) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 9150593972437638709312) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952513) (lf 1130500273425743892) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 1026943867054456843) (lf 122057199960106) (lf 1220629)) (node (lf 105015642841239) (lf 8855446060660679245876) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658228184424395685918) (lf 1117002667207360584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 16845684774) (lf 3326247) (lf 3326247))) (node (node (lf 14698111123) (lf 8486367048604578218008) (lf 999910174259609674) (lf 14698111123)) (node (lf 55531042054213) (lf 8043744286519220420662) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 1035953265466703956) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 138002265997386) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 675616915825278988) (lf 1597579)) (node (lf 1368103) (lf 94565114003500) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 126450951569466) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1117019159881777254) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 9060384844) (lf 8781650062872800903194) (lf 253969)) (node (lf 7449600047) (lf 900818886352912436) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 1026930672914759752) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 16442900502) (lf 3547567) (lf 3547567))) (node (node (lf 30238247673875) (lf 1117019160754192486) (lf 11811881008) (lf 30238247673875)) (node (lf 1581245) (lf 100060658876470) (lf 1581245) (lf 1581245)) (node (lf 53332690018337) (lf 1117010363385823308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506485) (lf 1130525563669954602) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 1026904284635693080) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 1035927976967716918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 8412697199984778100822) (lf 16175177957) (lf 16175177957)) (node (lf 3457393) (lf 666607516339306504) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 9328820282) (lf 130851279847436) (lf 9463472261)) (node (lf 11812520072) (lf 900814491930394668) (lf 11812520072) (lf 11812520072)) (node (lf 101553901283135817486237712) (lf 900825487046672448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 1130507969201946632) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 123154362794068) (lf 7453340379872779288612) (lf 3288473613)) (node (lf 132503030833297) (lf 8265042163909842763828) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426767385) (lf 8265105225299742343240) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 1130511268944838682) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 774702707247513624) (lf 720966) (lf 1253401)) (node (lf 12886466742) (lf 8486367065097252634678) (lf 12886466742) (lf 12886466742)) (node (lf 7181492323) (lf 1080989262411497548) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 16443326538) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 8265105198911463276568) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852101) (lf 105560230330426) (lf 48933703852101) (lf 48933703852101)) (node (lf 110620845065368920025317422) (lf 9150621006130030886998) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359103) (lf 693629114103578632) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 9060728890) (lf 7010528442413815775254) (lf 1237127)) (node (lf 11476942986) (lf 1116987273641623596) (lf 11476942986) (lf 11476942986)) (node (lf 5839167571) (lf 105560230494272) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 1130493675819008012) (lf 2105581) (lf 2105581))) (node (node (lf 14027071633) (lf 1035945571368353878) (lf 130853024677926) (lf 14027071633)) (node (lf 819754100241744018) (lf 1008905279020630068) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 9150593976835685220424) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 1130525562998865952) (lf 3195163) (lf 3195163))) (node (node (lf 84122774184073) (lf 9150404799263056248856) (lf 909831584239665214) (lf 84122774184073)) (node (lf 9445602264933595480224) (lf 1008906378532192310) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008066820260004) (lf 117654858416212) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211601) (lf 1130534361105285182) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 8855464059666025971736) (lf 2886000675) (lf 2886000675)) (node (lf 114362699776136) (lf 126450682921018) (lf 114362699776136) (lf 114362699776136)) (node (lf 141303419363537) (lf 1080983764853407834) (lf 141303419363537) (lf 141303419363537)) (node (lf 810742500255236140) (lf 7010528434717234380808) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869285632622644) (lf 909801896486158344) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 7084369473998944649260) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 119853881704506) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 9150621013826612281444) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 109960223096904) (lf 7010528444612839030810) (lf 1269899)) (node (lf 8707709976289488486540) (lf 94566456573996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511405016791359471638) (lf 1026926276613275712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 134700107087892) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 1080987065200279648) (lf 855777393594843178) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 9150611980239078457396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025162959) (lf 125351037141068) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 1130517866820010022) (lf 3309867) (lf 3309867))) (node (node (lf 12684894363) (lf 900803493458673688) (lf 1071978764487606360) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 963870384271835190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098343) (lf 125352782102612) (lf 8121098343) (lf 8121098343)) (node (lf 3506533) (lf 138002668650576) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 100064886947894) (lf 91268860657676) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 864785692092792876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 8456585274) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 1117024657439916144) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 119856096297036) (lf 10738139168) (lf 647199)) (node (lf 62126769446957) (lf 1008905279020417076) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 1117002666804346952) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 1130514567211335702) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 131950724382826) (lf 96762929397808) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1008906378532044854) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 119853881704524) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 1130507971886301232) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 1116976278525280280) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1080963973644107830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 9150566962934502342742) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 82472499068936) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 119855827861562) (lf 1071933684510670860) (lf 10000375941)) (node (lf 58827026571307) (lf 1008900880974053420) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353743) (lf 1008911876090331200) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147481) (lf 1130514566271811592) (lf 8121147481) (lf 8121147481))) (node (node (lf 5435957257) (lf 126450682986507) (lf 7453250308979743342630) (lf 5435957257)) (node (lf 132504104607889) (lf 900818889976905780) (lf 132504104607889) (lf 132504104607889)) (node (lf 103972048137830297449857048) (lf 8855401035659521736776) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178773) (lf 137999044771866) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768329) (lf 8412526029114077249560) (lf 122059347443786) (lf 18143619768329)) (node (lf 175926223028272) (lf 864791192469504054) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1080990361923141708) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 2007128) (lf 3342661) (lf 3342661))) (node (node (lf 15100813465) (lf 8855401009271242670104) (lf 15100813465) (lf 15100813465)) (node (lf 48933166948361) (lf 109956263641146) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085478) (lf 1117010363788755030) (lf 16108085478) (lf 16108085478)) (node (lf 3473791) (lf 720650711867850760) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176585792) (lf 111060741341206) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 8043744292016778559552) (lf 14430134467) (lf 14430134467)) (node (lf 1941693) (lf 16442818572) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 117656804900950) (lf 936839987327451174) (lf 1543675923)) (node (lf 169328347742228) (lf 1080962874132299828) (lf 169328347742228) (lf 169328347742228)) (node (lf 745549) (lf 8855464086054305038408) (lf 745549) (lf 745549)) (node (lf 3211553) (lf 1130500274499485732) (lf 3211553) (lf 3211553))) (node (node (lf 720660063086346376) (lf 83567984459800) (lf 999903577189843006) (lf 720660063086346376)) (node (lf 4765294659) (lf 1080963973643862070) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1008926169741606996) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 138001863344196) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 8855473066865280729112) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8456339514) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303419117745) (lf 8486529217773582450784) (lf 141303419117745) (lf 141303419117745)) (node (lf 94567060308012) (lf 8191120055436793167880) (lf 94567060308012) (lf 94567060308012))))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 1071931485487415304) (lf 1335429)) (node (lf 15369347237) (lf 819749697295401004) (lf 15369347237) (lf 15369347237)) (node (lf 5436448781) (lf 1026943867054456890) (lf 5436448781) (lf 5436448781)) (node (lf 2056419) (lf 125352782151780) (lf 2056419) (lf 2056419))) (node (node (lf 9887652990688889487364) (lf 109956800512011) (lf 10335485978) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 7084369478396991160372) (lf 3288719399) (lf 3288719399)) (node (lf 122060220809366) (lf 1080969471202246720) (lf 122060220809366) (lf 122060220809366)) (node (lf 3252619) (lf 1103512760522489876) (lf 3252619) (lf 3252619))) (node (node (lf 99516071190675) (lf 1035953267949748324) (lf 909820588183830570) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 9150620987438333214772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 136347495596108) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178801) (lf 1130500274902138922) (lf 3178801) (lf 3178801))) (node (node (lf 12684894357) (lf 8412616101106624823320) (lf 12684894357) (lf 12684894357)) (node (lf 125357748953282) (lf 8412724203990356328502) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584129097) (lf 126452293746772) (lf 7584129097) (lf 7584129097)) (node (lf 3391851) (lf 138003608223832) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483101701) (lf 1026920777309929483) (lf 765688907164893196) (lf 2483101701)) (node (lf 11879637157) (lf 900814488574951468) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 900825484228100160) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1130488177992351752) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 126450682920967) (lf 765702101304426532) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 864790089602433076) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 1008916274136907848) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 1130491477735243802) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 131950724497520) (lf 107764890763326) (lf 118207768879251)) (node (lf 69823350956079) (lf 1116992771199549494) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589668560) (lf 1026943867054456908) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 138000521166896) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 1008889885857841176) (lf 6375596055) (lf 6375596055)) (node (lf 4899528773) (lf 900825483422728250) (lf 4899528773) (lf 4899528773)) (node (lf 62129856897071) (lf 1008923971389489238) (lf 62129856897071) (lf 62129856897071)) (node (lf 3424633) (lf 7453160220494521352200) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 125351036928011) (lf 91269397528596) (lf 13221666949)) (node (lf 58827831861283) (lf 1080958476085723180) (lf 58827831861283) (lf 58827831861283)) (node (lf 132506252353681) (lf 1080969471202000960) (lf 132506252353681) (lf 132506252353681)) (node (lf 140754200477940) (lf 137997836812296) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731940489) (lf 131950724382804) (lf 8781442903887011250214) (lf 9731940489)) (node (lf 3959857203) (lf 1008905279020564532) (lf 3959857203) (lf 3959857203)) (node (lf 6107521051) (lf 8412697192288196706376) (lf 6107521051) (lf 6107521051)) (node (lf 3211543) (lf 1130496975696117792) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233365) (lf 810731504266543128) (lf 15972810840) (lf 48930482233365)) (node (lf 106115691421857) (lf 8412616117599299239990) (lf 106115691421857) (lf 106115691421857)) (node (lf 1035953273856082082) (lf 136347495776332) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 16443621486) (lf 3260743) (lf 3260743))) (node (node (lf 106113677861009) (lf 8412697165899917639704) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436416009) (lf 1035937872303685690) (lf 5436416009) (lf 5436416009)) (node (lf 16040902862) (lf 8855446081551400173658) (lf 16040902862) (lf 16040902862)) (node (lf 864774700667502616) (lf 7010510420318724866056) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 10268778629) (lf 963875882702389312) (lf 7453367393773962166294) (lf 10268778629)) (node (lf 1351106279510409228) (lf 8412724198492798189612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933397) (lf 963875881829974080) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884563640382) (lf 1130514566540247052) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 1035947770123173978) (lf 8781587019075087368230) (lf 10403094675)) (node (lf 1098977826827436180) (lf 8412679166894570913844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 8855473093253559795784) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 137999715713060) (lf 3178789) (lf 3178789))) (node (node (lf 87971199090824) (lf 1080947480969297944) (lf 107758045675588) (lf 87971199090824)) (node (lf 14161584323) (lf 981884780365381686) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1117012562409111636) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 134704133701702) (lf 3227993) (lf 3227993))) (node (node (lf 15235113123) (lf 1116976278525526040) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 126450682986554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9445818464107209818288) (lf 1026943868799320160) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 981879286095626284) (lf 104462731952136) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 548869) (lf 1116987274916986924) (lf 855758700689211400) (lf 548869)) (node (lf 55528894341157) (lf 7379508371979579588652) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 1008923970718318650) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 1080987063388291168) (lf 679987) (lf 679987))) (node (node (lf 7379382255801213173892) (lf 1026926277485690944) (lf 909809594007109654) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 8412724209487914467392) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249018081) (lf 1130491477332590612) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 119855828156506) (lf 8781442906086034505770) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 9150566944242804670516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418639) (lf 109959619362888) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 1130496976098770982) (lf 3227943) (lf 3227943))) (node (node (lf 10404368998033136959498) (lf 7896071238244798824472) (lf 1071971067906097222) (lf 10404368998033136959498)) (node (lf 1613893) (lf 1080963973643927606) (lf 1613893) (lf 1613893)) (node (lf 130857387704486) (lf 1080987063388209236) (lf 130857387704486) (lf 130857387704486)) (node (lf 3277151) (lf 138003608223814) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 98965375664180) (lf 7231799293808627335180) (lf 1597575)) (node (lf 125905692565637) (lf 981879282807029804) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1080989262411497530) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 126452293779558) (lf 1728691) (lf 1728691))) (node (node (lf 11610988677) (lf 1117002667811340360) (lf 1071941381092065306) (lf 11610988677)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 963880277192048712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 1130494776001740822) (lf 3449251) (lf 3449251))) (node (node (lf 12147925125) (lf 126453166194790) (lf 999892582073565226) (lf 12147925125)) (node (lf 1414162721943142426) (lf 1080962875072053300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338129) (lf 1035945568885194828) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 1130514568553513002) (lf 3391797) (lf 3391797))) (node (node (lf 103364831690892) (lf 900803496814116888) (lf 103364831690892) (lf 103364831690892)) (node (lf 125357748953220) (lf 1026920777712959542) (lf 125357748953220) (lf 125357748953220)) (node (lf 1630363545429098570) (lf 131949851967572) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 630578719320277000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 105562444922938) (lf 104463000387596) (lf 2483200005)) (node (lf 11812520100) (lf 8486403088396713525292) (lf 11812520100) (lf 11812520100)) (node (lf 62128917192781) (lf 8486403099391829803072) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 1130500272620437512) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 117656804573268) (lf 104464611000356) (lf 1187857)) (node (lf 16174686381) (lf 900818886621462580) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769417) (lf 1117002666804412488) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 16442933274) (lf 3326221) (lf 3326221))) (node (node (lf 7896026202252887867526) (lf 7895981166252251250712) (lf 122058542137406) (lf 7896026202252887867526)) (node (lf 12886466742) (lf 8043645207327418089526) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 123153758814284) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 16443277380) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293657) (lf 1116976278525345816) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973286983) (lf 1008911876090232890) (lf 5973286983) (lf 5973286983)) (node (lf 69826438324271) (lf 8855464093750886432854) (lf 69826438324271) (lf 69826438324271)) (node (lf 3187075) (lf 6272586614173472079880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 9329000506) (lf 81369766608916) (lf 319495)) (node (lf 94569476931722) (lf 1026915279752036396) (lf 94569476931722) (lf 94569476931722)) (node (lf 8855446076609906933904) (lf 1008911876090396736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056429) (lf 1130485979237498892) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 1026938372113596502) (lf 114360350015526) (lf 11879456905)) (node (lf 12148170899) (lf 1116991671688069172) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 8486511190180933402696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424537) (lf 137999447277600) (lf 3424537) (lf 3424537))) (node (node (lf 10330573011789929414664) (lf 7896026202248525037592) (lf 936853181466984510) (lf 10330573011789929414664)) (node (lf 869299194305052832) (lf 100061195894838) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 125909316706469) (lf 1008923970718318676) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 1130517868430622782) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 9150593950447406153752) (lf 1335331) (lf 1335331)) (node (lf 114362699776136) (lf 119852807847994) (lf 114362699776136) (lf 114362699776136)) (node (lf 7583965233) (lf 1035947768177016922) (lf 7583965233) (lf 7583965233)) (node (lf 1116976279532273688) (lf 8191102041038283653128) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 286739) (lf 900818890849321012) (lf 7674728314962298044424) (lf 286739)) (node (lf 11611185315) (lf 8264952087519248678956) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 1008926169741606970) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 1117015861346893920) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 1080969473014235200) (lf 7010510430214329516058) (lf 352267)) (node (lf 6936768500368374268044) (lf 9150620983040286703660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 8486529200181396406336) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 16442884116) (lf 17248821441) (lf 17248821441))) (node (node (lf 29138736029715) (lf 1026943869671735392) (lf 130853293113386) (lf 29138736029715)) (node (lf 105015642742935) (lf 9150593965840568942644) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 117653516222540) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 1130507971215212582) (lf 3162411) (lf 3162411))) (node (node (lf 119857170497674) (lf 8855301930079440338968) (lf 1071967769371279434) (lf 119857170497674)) (node (lf 55531042086981) (lf 8486466144289054965814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145509) (lf 125351439925332) (lf 7584145509) (lf 7584145509)) (node (lf 3375461) (lf 1103503968053215306) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 100064618446902) (lf 8781343810401557757964) (lf 1335443)) (node (lf 10846928735012479320070) (lf 94566456180780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 1080990361923141690) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 1117024657037197418) (lf 2007221) (lf 2007221))) (node (node (lf 647185) (lf 9328820300) (lf 91270202834976) (lf 647185)) (node (lf 1450033) (lf 98961147248692) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 1035937872303718472) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 16845553686) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 126452897923174) (lf 855780692129726512) (lf 30238650343447)) (node (lf 12685058221) (lf 100061195747382) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 117656200593484) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 1130534359763107882) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 1035911484024651800) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 8855473083357955145782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 8486484176279750525014) (lf 16175177901) (lf 16175177901)) (node (lf 3482023) (lf 666607517547266056) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 117656804573242) (lf 7231979437793722482700) (lf 10000343173)) (node (lf 11812503688) (lf 94563637755948) (lf 11812503688) (lf 11812503688)) (node (lf 101553901350691461298454544) (lf 105558754033728) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 1103489669972656136) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957261) (lf 123154631229524) (lf 93469628776486) (lf 5435957261)) (node (lf 12953460881) (lf 8486403092794760036404) (lf 12953460881) (lf 12953460881)) (node (lf 103972048137830297584173128) (lf 8412679177889687191624) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260687) (lf 137999044624410) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768341) (lf 810731500911099928) (lf 14898937926) (lf 18143619768341)) (node (lf 1564854) (lf 864791191127326774) (lf 1564854) (lf 1564854)) (node (lf 7181459523) (lf 1117018059967332428) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 16845979722) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 8412679151501408124952) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416069) (lf 1080969471201902650) (lf 5436416069) (lf 5436416069)) (node (lf 110621361578709332567638062) (lf 1035945570495938646) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3383707) (lf 693629115311538184) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 9329164346) (lf 8191120063133374562326) (lf 1368199)) (node (lf 1417261) (lf 94566456393772) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 1080969471202066496) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 1130494775330652172) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 1080981567373705302) (lf 855775194571587622) (lf 14027202705)) (node (lf 1482805) (lf 1026919677798547508) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 1008916276150272072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 1130534359092019232) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929289) (lf 819738703521300504) (lf 8781560010671462629438) (lf 88520954929289)) (node (lf 1153027620231053472) (lf 1026920777310109750) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099004218327990436) (lf 1080981565829988436) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 134703328313412) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 9150611964845915668504) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7114162234) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 119855224012890) (lf 141303419363505) (lf 141303419363505)) (node (lf 94567328596012) (lf 765686708141637640) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1106053) (lf 981883684142137396) (lf 936823494653034504) (lf 1106053)) (node (lf 125906229436579) (lf 819749695282135084) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 1080983764853276730) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 1035953267077333092) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 109960491532360) (lf 8781415875692177211418) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1080958477025542188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976631447) (lf 1035933474525855808) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 137998641971220) (lf 3195139) (lf 3195139))) (node (node (lf 10182836929063844724740) (lf 1117015861950873696) (lf 8781505956480817807402) (lf 10182836929063844724740)) (node (lf 1107989974220161174) (lf 1026919679543509044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245099727) (lf 126450682986572) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375405) (lf 137999850078246) (lf 3375405) (lf 3375405))) (node (node (lf 10403094669) (lf 900803493995544600) (lf 10403094669) (lf 10403094669)) (node (lf 97926681115941660810297348) (lf 8486484158687564480566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584145481) (lf 126450951569492) (lf 7584145481) (lf 7584145481)) (node (lf 3539301) (lf 1103503968455868496) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 981884783653765174) (lf 747674508655378444) (lf 1089541)) (node (lf 15503515811) (lf 8412580083304722071596) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 131949851967546) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 1130480481410842632) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 123154362794060) (lf 87966836375584) (lf 647215)) (node (lf 62126769446929) (lf 1026919677798334516) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106505241) (lf 109959619117128) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 1130517865746268182) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546404981246148614) (lf 136348770959466) (lf 1071953475719970864) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 1026920777309962294) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 1080983764853276748) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 138000521019440) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 83571340050456) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 100064014712886) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 981902374967394390) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 7010438362724686807048) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 119856096297018) (lf 999876089399148556) (lf 11074117765)) (node (lf 58827831877675) (lf 1026915279751970860) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353737) (lf 1026926274868248640) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307161176) (lf 1103496267042521096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288604689) (lf 9329000532) (lf 8781415882289246978086) (lf 3288604689)) (node (lf 1080969475564863632) (lf 98961684267060) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 9150548940839411433544) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1130525562596212762) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233367) (lf 8486313005409049673752) (lf 13959364688) (lf 48930482233367)) (node (lf 175926223028256) (lf 900819986133090358) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1117019159478976588) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 2056280) (lf 3162439) (lf 3162439))) (node (node (lf 12953329809) (lf 9150548914451132366872) (lf 12953329809) (lf 12953329809)) (node (lf 4899512329) (lf 109956800512058) (lf 4899512329) (lf 4899512329)) (node (lf 131957436235982) (lf 8412724223781565628506) (lf 131957436235982) (lf 131957436235982)) (node (lf 3539327) (lf 720650713075810312) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205138888510980100) (lf 105562445021248) (lf 10067050518) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 963864886713696300) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 1153058959936815292) (lf 16845471756) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1812111379) (lf 117657073336406) (lf 91265371258918) (lf 1812111379)) (node (lf 99517816152213) (lf 1116991671688134708) (lf 99517816152213) (lf 99517816152213)) (node (lf 794709) (lf 9150611991234194735176) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 16443015204) (lf 3244321) (lf 3244321))) (node (node (lf 87971199107220) (lf 981868287690752024) (lf 1071961172301512766) (lf 87971199107220)) (node (lf 5033730115) (lf 1116992771199696950) (lf 5033730115) (lf 5033730115)) (node (lf 7449927751) (lf 1026940568519524436) (lf 7449927751) (lf 7449927751)) (node (lf 3490133) (lf 1130525565414785092) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 9150620972045170425880) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 117653516222522) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731837136) (lf 1026943867457142880) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 94563100622859) (lf 8781415865796572561416) (lf 94563100622859) (lf 94563100622859))))) (node (node (node (node (lf 1597573) (lf 1035926879670681652) (lf 8191264170624869285896) (lf 1597573)) (node (lf 12148056197) (lf 819749698637578284) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 123152416636986) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 9150666049822886068324) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 109960491597896) (lf 122056126218266) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 7379517383576880857140) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 105561572851776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 1130534358286712852) (lf 3260675) (lf 3260675))) (node (node (lf 12147925139) (lf 1080989262411497479) (lf 936842186350706730) (lf 12147925139)) (node (lf 34638576050203) (lf 1035926878798266420) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340878) (lf 8456405068) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211569) (lf 16845717546) (lf 3211569) (lf 3211569))) (node (node (lf 12684894349) (lf 8486403077401597247512) (lf 12684894349) (lf 12684894349)) (node (lf 109964384813188) (lf 8486511180285328752694) (lf 109964384813188) (lf 109964384813188)) (node (lf 8121000009) (lf 131948912394324) (lf 8121000009) (lf 8121000009)) (node (lf 3441003) (lf 138004682096728) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 1035927979182309430) (lf 765688908372852748) (lf 4630585349)) (node (lf 11208532105) (lf 900814489111822380) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 7896107289032050409536) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 1130491476527284232) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695889) (lf 126450682920971) (lf 765702102512386084) (lf 1695889)) (node (lf 11216124835161333678096) (lf 7896071253637961613364) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332377) (lf 1026930672914825288) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 1130493676758532122) (lf 3195149) (lf 3195149))) (node (node (lf 118209782161559) (lf 136348771008632) (lf 12751257662) (lf 118209782161559)) (node (lf 69823350956063) (lf 7379562420672666271798) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709957996704) (lf 1035951066443415628) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473723) (lf 1130525564072607792) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 1026904284635758616) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 105558217064506) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 8855446079352376918102) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 7674521149379438624776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 125353654517818) (lf 104463537258516) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1116987273641558060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670280) (lf 1116998268757835840) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712122612) (lf 1103503963624030216) (lf 16712122612) (lf 16712122612))) (node (node (lf 10805715085) (lf 136348502523988) (lf 104464745218086) (lf 10805715085)) (node (lf 3959873587) (lf 1026919677798481972) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 8486484168583169130568) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 1130500274231050272) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 819738698957897752) (lf 130856782774366) (lf 48929945329673)) (node (lf 106115691323553) (lf 8486403093894271664182) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1117024657037197388) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 16846274670) (lf 3293511) (lf 3293511))) (node (node (lf 123705863905425) (lf 981868290106933272) (lf 123705863905425) (lf 123705863905425)) (node (lf 5973286921) (lf 1080973869248479290) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 9150593986731289870426) (lf 1974385) (lf 1974385)) (node (lf 83571944030232) (lf 7231871349203642138632) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 10268844169) (lf 981890281211904064) (lf 7674728322658879438870) (lf 10268844169)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973385285) (lf 8265123235300205346880) (lf 5973385285) (lf 5973385285)) (node (lf 1720444884563509310) (lf 1130517865075179532) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 1035947770391609434) (lf 8781650069469870669862) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8855401024664405458996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034775) (lf 9150620998433449492552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 1130514568150859812) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 1116976278525132824) (lf 936856480538820676) (lf 1269787)) (node (lf 15235326147) (lf 1008906378532257846) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 119855223881812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 138002668585030) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 83571340296216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 131948912214074) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1153054011731607728) (lf 1035951066711900256) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 1008900883859898412) (lf 107761266884616) (lf 1008900883859898412) (lf 1008900883859898412)))))))
set_option maxRecDepth 524288 in
private def p36735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8405580af01b64ad495452bf8e161a843af83af07660de42448f8b0876148295ac06d256a4aee21b80c4a56b01b478a8f7f069e0314181843b04663e2c38583790d421d7c1d752a981b602ac04982a125724aa495a92bb1e523c5411892bd83ce09b295dc085009a01b433486670c42187c30e86150c1a0f842b5849b02920514181802f01f608cc12382fb1e0e0a0c11552a981264aa479652b99eb602ac15092b51e1a4ade0f68230a56b036c05780ab0e161a843af8f4b076e0ebc1d9837509163e541f08f749e7b122c79e52b386f20eba958c0930cc6102a957c257185d4ab614880a8a5570de424883b4a55309a41418246a52b00bc136523580ce08bc91b81e704da3c72913c1931dbd1e8e04a92348e3f3d7c3d1926d2552489c1a5834f061e08e479986650cd20dc41a880ad054e023c03786631cee09cc95582b90e3a1c7c34a86990e1e1afc94a91af01da4a740628191086a0274002804104c2169474c52958cce19942fe85e3152f2a3454b8a92a44f3d7c95487a324da01bc913834b069e0c3c11c8f331cee0d443318273252a107c21384332556031407681e30a3a3e62955c809100617044004a978b822a5a913c6690cca489a94ac08f04e6033494a52a98f4649b49258f1ea54f03cc07c92231d854a96039800302654a1e94380b8a5471afc3e4871ea543026421a80c4a5134a2405c4ca18f6e1b7a64ecca1193a170464c529f89223aba94bc6df251b1edc36652898d9e4a168e881328f4749ec942809303ee01bc7af86690cca0d2c1a780c506a20dc41878193251a09bc3d152878da20af4391c6a10e451e8e20f86670cca198c94b80ad01664a1c94482b90e3a1a543d1929d235e10ec2fe929f036a3adc75a85e50b4a30cc0c08deca53f3b4c7688ecf0bca16942bb85cca53b4a6c76b81bd1d414a6e0da81b91d714a5e94b8f32a533001c1d75297a522107c94a80d30cce1994331823f047238f4729928f0bf210d48e085e30aee37a294ac2a124660194949c0691d654a46046808f1d854a3e06d80d31cb14a3602b928b812602a2942c09303ee01bc7af86690cce1994148834b069e0d44187927b06e203140c992851e3e3abc7998ec9054e06d4046841f0126019491980d3248a392a944cec5036a3aaa943cec3036a3aa2942cf3325073be41388f1ea5031f1c36d525780ca495a93fc073017248b691686b0a4fb124409c46f18f4e1bc293dc6690cca037c91341f783ee09b293cc2c3069549de24d8144a4eb0a7403380b924661b341a8869d06921c1c181822ea4e748dc1a88303069149c615c91d7045d49be3e486eca4db19a43338295053249ae04b81f104d949a63e38756a4cf1bb43e486caa4cb0d7c1a552638de6072a930c34b018a0d4420f81c90172497e91686f2a4bb188430a806d00de496e18c834ea4b31a543588072a4af03e405c86c90d961b3434a86990d3a1bcc37686df0396061c27f8134a4ab03ec0a152538dc21e9c3845251826601cc36d87c70d61493e37a924d8f921b5a925c09704d149260498095034d491e0499245809a02a2921c1931d05490637181ed045e48fe350870aa47b1f443cec7cb0f3948ee38580b90d421b4291ac663246948e604a9234a46f07b411752358206063a919c2b9246302e4917c71d245b1f1c364522b885e3e223d6c6650c2a183432d46a98d521eb2914c4fd0a85489e1b8834aa44b08848f152238cc6488604a818ea43f15ec7c4521d8cce199416887378bf2180421c85dc8d5b1ab439b51f9a3f21ce2355c6ab0f85486e8ff86af8d5e1f3290cc13f0631485e319867ea3e347c439c521585ba484e32b82f324231eec393c7cb0e4d482e317920aa41f116c06246af8d5e1ee432b520d866219da905c2e305f5482632492078c561a2432e52058c561a1432c52038c66195a900c1f500691d163578744a3ff18fc33f51fd8d5e1d141ab473186ae0c243a287298f9e1cc2353c72906ae1a9c3a451fb8f9a47e63e78724a3ef0b6c17951f5810a0faa8f9c13106111ed63da86088dd31aac37451f18f9e1ee28f7c62b0cb147b60ed8544a3d71a9c39a83088ef31f3c3bc51e98f7e1ca216ac2d5018911a632184b30262124a15bc2b7038a0d6a22fc45f017e11a28f3c63f06760c1a8f2c01b00620e7a8f1c62f06520be28efd1df23c347842c7859b1aad47866af85911aa9477e6a78d4d0b2a35228eecbeb17e6166c5f851dba3b640841e190188cc31a1c33051db87b20f1c80b51d98576475e38187c70e39475603580e502e2021a8e9c0070006000421183c1091e0eb409a875d23a31e9c37051cf8182030c01a41f583e607d431451cd8bee472e21f80c4a393185c311849ea38f10dc28c51c58d1219828e1c6450cbd470626b91af23651e063e38780a37f18ac33051bd886e119a8ddc44b23731d5c251c7c70ed512762518619093946de29d8676a36b14d433b51b39caa138473051b18c5e08842b9440781320dec20351af8a6e46b621b851ca35701ac07483e1010d101e21a8406a35311d423b86270c220be410bc229042e00d28d3c6390996195a8d2c32d0ced099e0fb82668f231f2c3c851a388a2116406251a18cfa467e3dc919d8f9e1f328cdc6370972195a8ccc6390cad181632b860505e145e616f8337064143c68bc916b0afa43c28cbc1f70475) (ReplayFast.packedGroup 6 0x4a9e11c921da43a175293ec0651e5a3c9495381bd24f94bd61bc8014a5e7325c7bd52f1885e3c42977c0fd24454a1e2ea85dd0bbe107c94352859dd206bc75a527385ba49ca93bd2771d4206b475152759dba06b40d78ec30f463aa22e4d28500ce1b3c38480b90b9208d2387c7c70e1d3bce77992751ce128ae0339237145608ca976c7a5246d4bae3db8706a5d33aa47458e4525cf054409952e581a6033471b4ef384ee09cc77952d38dee4b0e3db86b4a463019c91852af8b4a3c4a954c06501724a5c09c4f238cc6122424885211e3102ae055871f1e454a3606d80b8a4e70bc48fc83229f1b1f3c39c4c9d87923e3264bc6630cb91a6664b8c9d0b76327a34ac1ed00ce098438787110d2a1a6438e870524e60ae293bc1af036a3af293ac2711cd9475602791d4976b2edc5da85bb175948c601d80729e47188430a925a951f3c4c2be8f7a815702ac5478f22a3b31f2435f51c1a4620aea791c71f1ebe2a5e2bb8f10951f02ac2bc8f5e94e715e4760424581260912515c57d1e491e9694687068d43076c1b8469d8126015c122c0e3015102be03392b681571e8c7af8f3305421c7c33386650c3a18542c68245015e024c055826f04e2178c35085fd01c64ac434e85a514563bfa34ed2b3256a198c6f385cd0f4a1a7438392b71d8213747894a2b80ae02a2350d2af1c4502ae0578245011e1c7c95a86150c3a16343d18f5f1e660a84333866501563b040f692b70e061c1434a86990e3a1c4413085a51da24ac42fe8ed301b6179496140ab8cce091435080af011e02ac38f92b50c2a18742c68f5f1e66199451585fd0bc629ca53cc5b91bd529ce3d182a10cc6388c6f48c2f1c56029496d85c5251e4aa2515c245015e02ac38f92b50c2a18742c687a31ebe3ccc15080e3256229cc2f192db145529ce33185a509ba379a515cf131caa4adc06991d88d4302bc122808f01561c7c30a861d0b1a1e8c7998f5f0cce19943318a7914562a2c5488a7304ba16942e285fd01c64ac47898ed1030249d406b80d325b6470477440af8f4619a405781a68cbb026420540af81563ccc7af86630cba02bc213843308623dfc8d78f868cbb01b4331861f0c2a031c06d80d3019a39fc71b91af02de021c00d9276815f49b4122808f0e3e4ad430a861d0b1a1e8c7af8f330542198c05780bf06961a840f182730a3a3c8a057d26d048a02ac38f86150c3a16343d18f331ebe199c332865d0bfa02bc53982731cf639fc1e292db1c6d29ce5458a910b722a5a32ed2b50f460a8433286630c3e185430691af1e4609cc53c8a91148e197424d8a8f14e6141425a8f9c9e47023c7378e691d024b4c95b46a18542198c53c8a2b15162a442dc92a8848b1c7c95a8f5f1e660a8435082451e0e3c94722843101a63c8c73892df25714b860d680b9013e4b3e36487c70d793c8e97086a10e3e09147228f2501264b3c1e283bf1e523c8c07192e380b202a2970c6a10e3e09147228f2524da4b3c96fc3c91e55091604b8269048a49b2350c0ab00da19a433286a1012e09a4136834b24da007406e808702de0dc2350c0ab0f461a8407492daa5bb30c42dc8c2ca5b701b433492d5010e05bc0b681a4a5ab19a4960c04d009e06a2350cf5f1e4a02ac38f86150c3a163479986670cca17f479485e519fa0f0479540ab8e3e4ad430a861d0b1a3d7c79982a1076e02ac936924b0d4239c47838f25019a10c495c8e45010a199c33286150c1a17e432c8f2b0bc636644fa84c51c514ae601c929900ee08c435880130d2a1d5c1d746a18f4602ac936924b25220edc38f86150c3a16347af8f330cc64b5495c92c10d424b6604c92d7886a102a960c08525814ae633180d701a603347358e37235e4ae296ac0af01b6033473f40ab876e1c7c30a861d0b1a1e8c7998f5f0156091494892cf25aa4a3c05752d58d424ac621a92b08d430a8433192b30d42035c0698e3f1c7a39548e085a51bcd4ace21684311ef51a8695a86630d423c447678f7b256e16943838c2d1bce1a740c092d08d434b5495b870b25321a8472a875f25654b563318ec11e2616941bc8c2d1bce0ebc0c086a58ec202e435286d2a5331c0c38586950d421ac43af9298a59f1c7c1228093256a185430e858d0f463d7c79982a11e0e3c94722843101a64b3c07187a31d864a44036834f018a0c0c21b82331e5a4b4e38381b90d3a4b4636680b8a59f199c33285fd25990916049826905060912966d28f0542198c9488ec31e4a3ca472284310bca37a46178181258f02e436486cd0d2a1a74358875b25334a6403b40ab8e3e3d7c799808501564b0496352cb81720ebc36692c98f6e1d6a954c7a306960d3c1a88303057e1c7434a86c90e0602e411992a8a58f024c1238f1f258b0a0c13452c1a56a185430e858d0542199c332860d0bf219642f189f525863664714871d098a1a5478b8703256d02be04792b50c2a18742c682a10cce19942fe80af25824adc38187070d2a1a7438e86cd258617947bf8ed31f3210c40dc80b8a587388c617825705754b0604782a11e2a3b0478c84270bca06e47118c2f0172095c36892bf8e460aea95ac06700d23c42057c08f0542198c05784270bca388c6f48c2f04ae0aec38e86950d921c0c05c92b72553060476040af8cc63c547bf92b708624afa055c0dd01260edc38f8f5f1e66)) (q (ReplayFast.packedGroup 6 0x9a29add35b05560ab4787535b9e360aa47b6535989c23ce29abc6631e423c9c33c84e11bd54d562be92b6a47748ec11853538c3a18542c68c2ca6a310c4773534f8b4a3c823d9c7cb0f66182212fc1ed063e09bc12f4b9b8cc62e6c19b833b183532163318b47190a0d045e2534780c64d1a9a6c0d12697018c03d53498912148c28d5347807a01ca9a2c5750bb94d0e797827f1e094d06031927ea67f0a9414d8f34a67b14bc2488c06a4b3018c92c533b807200ec73781971d114ce6031803f07ae01d299bc2ad1e5d4cd699085df1e4a3cdc7738f63054a034c999c353057d4a96297844ea4a3018c95287890e1608bc007800524a14a9603186b90dc64a92915c43324551e963d282329737198c5cd83391665497e05c925f039d496692c86c8a6633cd41828eaa8ddf32843774a8395062f3238ac7890e294cbe77a926b1e394cb69968ed884ff07c413f532d863e3cba3a9c7b70ea54cae3a18760a653024c1408268a59f4b3c05c53278d9602e2992c31f24cf02e49338184894702e422784a30d914c8e78e831f1e694c8604b81f6a63f307c1ad427f812e09fc135531d8c3a18542c4531980c6032498c531b82a23a4298cc09d00ea4c5e96186c0a62b03e40995313a44603f40d5531186720d5297bc7a325de05ca93dc1bd0376485c191926d8fa21cee3e5873aa48b018c06881af039204cc65086f6a45b19a491180fd0356026c3d18e651d0a056c751521d8ee647f63a186c69c6349947624e0983c2151260fc7bd0e912c6675c86791d752a5605c922d00e92a4e2f885d88d571aac3bb4739a3fa1ce23dec7bf0f792a2e36880b894733b2c3d18eb0945b3abc432c7a31d911dd63e587748d33053c179425385ba0bca08bc1170d32094c7648f450f46219433486630cca199c5458a93145a28e41b6818f032600bc13682949527188430a83169517188430a831715070d447048c1f186928e67048bcc945b487451648658cd2199c04b8093052a200a34ac067246e08bc95e8ec284a70d2c34c811704a63b1497b8ec1053a019c922926d012602ac1a8925d24f60d3c0628303087a10e47688ed30122036c34a82b91d861c8413687b703ce1c1c1174699822e188430a869910ca3b243d1834f06960c6416182d104722a4c2ea9311151528762ea8f5e90cb1a6493c8a948d33219430686210c3a18543338b191d96287416382c31c121a6419c8e31062a08f411c856d1c4e163c70e469990ca2c647658a1d0586382416386210c2a1a6411c83148d33175434c8ed8943b2c6476588650c1a188430e86150cce2a5419c8341147228741688a93062a08f411c856d1516163c541521d952a0d0450e4e099c120cdc1a08c9e9c132edc19c8b4e8e8b0d543a2873896331e8c43286210c2a0c5c58c82c3152a382450e4b198c42185418b886516322d3c64f8e0986823d1258cc6210c2a0c5c4328f4506720cdc5db48658c42185461a8a2d05862f341a58ec90f460c5c90e41178c42185408b8c351632219476487a3069e0d2c18c82d1047230cc61685d52621219658c811710ca3b2260fc33b1675219661a86210c2a1e8c18b8b3b10ca38245e6486590ca219c3318c15186a19a4332836b05a20b3c61980c503b6307c2808f5b086e3d4c2238bee9633045c58c93131d91484690882f0a6271e8c61a86690c4218543328369062e2f3490ecb3b1c130cec7a24b238bbe175258ccec904a74a9c79941178cd218343108615022e1ce43e787170e4a094c76487a3069e4bbc18c82fb069608e458c921d01552c661a7823906964a9c97786690c1a18743339265047a0b440d5856d0baa026c7af8b2316322e641038e110b763862591cb231c3a081c13e4ba18c7a140c33f425384a63d125ccc2dd05e12c8664b8f648daf3d942168f6c85c30254135802f2445045e08b82539d920cd41298341066e327c3318def0cd219941b581db09e23822129c7a3066a094c19c87a30cd2198c31086150cca0c5c5cc8b4f06d6076c2788ba084a7188430a8317176d045e334860d0c420c8c19282e105be0b74129811716460bec9778ec8822f1b5c5908ecb1c9a1e8c75893131cf2065c0c98e931dca053c3d18eb103263b940d781971d26019409986db0dc21f1c3d386d50e12045c91b80471e1e08fc77d531384ea09cc77d82431e691b5e3318b211d9602543d18eb126263b940c7819301fa39e474980c902a21b5a989c7a31d6203440aa86d7a61e018c03986b10d661f1c3e487030dae48dc78781171cf209d41398efb047a3cd208bc197022e3a4a987c039007639e40cb8e9296433b2458cc66925de4a9c1a58b19013606ac9328f3296331e8c97786690c1a188430a930f05a20d3c17d831904722c842ea8b19262316ec7af530f8cd21994739819306e14a9e3d186210c2a0abc055834f06964a9c18c530d85be0d041914e6582aa054474381931cc91f363e787cd242d4c2e76185a51da146ce8d98e3ca613111c1fa8f8aa60f198c982c6650cce46bc21f92fb8c021762947c0f9255149161a7924b25ee0abc055830306960d4497e92fb018e033406d9303018210e494792451cfd4c0e30e8615260316242ee52ff8872031297ec29b053a3c1a97dd2b505721c843db870725f648dc78652fba56a3c1c792857b04654be6157824ca5ef0abc055834b069e) (q (ReplayFast.packedGroup 6 0x1edc3ad86cb0f920c7c9d0866309ba098c2908489193a0eb4376808d00220612131d345054a098c26e93a1086e3e2c1e2808d036e018c05c86cd0f6e1d6c36487c70d624fc4a0ac063000e01daa09c523089d4d965479364a82315ec95b536187960eb2131d345054a02340db806301721b243e3876b063e4e8433182631f2610fc2ec93b90a3a177c7c5852326c1098e9a282a5011a06dc03180b90d9a1edc3ad86cb0f921c4437686c90f8e1dac358831f2742198c9bb940f078a502c1d683f5082a122401b886704c6148413780bf087e02a4741540f80c6198ca06852109120eb41da83c90aea17747cf540d886e10fc7cd540b80c6198c1e283ad2692112a9a2d3a10cc64d14a04c09927f5501604c866327f710ec2055345a7424d1495993fb055a06dc9d0808d00c602e436687b70eb650149908f271e4a4b7e99083792812018c331852109124b7c1d65409a64210dc7948577279150169fd93a127fe5014a03c4dd1ef5501615681b71dfb023403180b91dfa500e04b86c90f8e1ac4031826d03e23bc401e807707923c5a77ec09700c615f413681e7247539b604b808d00c602e413f932904d209b413781e71cda3bf2a00c0eb0a893bf636487c70d7a023477e8e7b007a0272736c08d00c602e436487c70d7a39b401e92c7013a39ba963c063258d39b636487c70d7a0234736803901394ffe156808d036e018c05c86cd0f6e1d6c7938f071e4a4ff6031866306f215f41da93c909123ca421b8520a7f74e849a292b31e5e025c0fb833526b606dc046806301721b243e386b11f123c1678292c587923e7a782c09700c601dc01c803d1d064b1478253478d9a1edc38386c90f8e1ac4797809703ee3c6c19a935b00c64d0c0f4934704da08bc0a68025005e0c0c18281431d754d160db808d00c6198c21f851d0a464f7499085d91e4a4c042ef93450eae1d6c1e587c70f6e1dac366844f01720a7c9ce53f9860a4942980d3f71ef63c9421093011efd4fde21484231e4e4c047c553f5853e0aa478453f38cca199c2ec93a90c014d16331843f0a4212240318eff06f24d141da4eff9e4e4c0477f53dd887e4c0a9d0c4db1eb54b5e0f692c78afa48ea7bbd2c7011a06dc18f8f76a58f032406a93a09eef3e841538f770cc63e1c218809927ba3cfc9638c3725ae3e6261bc6650cce110c2f285fd186e170461953dd9f423e1c21882a700c602e436687b70eb64f8c7cc93dd27e315dc9e553dd8132198c9ee4f778cc63e1c1df83c51eee101c7cc53ef9e323e8430e86151f0e4fb62c693e18afa30b22e7d3e10bca173c9f5c09900c6198c1e293e90b6e4faa9f4c0990cc64fa29f5c44f09fe4f7a9f4d3dd27954f9e9f192651dd54f96181834ea7c70264331843501de4eae9d5840ea7c3018c1e280990cc614149efc3ad27bb0dcc20653db807202829ecc57d258d4eee06880d327763ba29ebcf930c3a18542c68a8f18614f560319236a7a710f464b53d181a610a49ba53cf89b613747c851d7857e475c91b53c98842018c1bc93c8a79b17742ba842101aa023403182a501721b2c36687c90f6e1bb4388875b26ee3e1c9e5c06327930f141d753c7a46e1c0c94c93af8f8e15d438e93af0ba94b8e13792e2a78b018c0fb826d1e3207c4154938b1e054f0e06980c91ce54f06069842f0af64dd29dfc76b08994ef692e82d4a777499479c53b9887217642f893a927724eec062806f26054eee79c86690cce4eea9d4c09704da00949d453bb812639f414a82730fdd4ee679c8f27066a19a4332866701da038c774836d276f39f414a827326d14ea63348667012e09a413680c503e24ea29dac42501aa018c1e2844f09fe0eca9d9c3ad00ea4ec6244814d02894ebe2ef82bea757009c06252f5811a19a4333831f1e5a025c0fb8269274e09b478c8f9103ce07c41548f03007a4bd47cc843927554bd603180d5084202e436587c90d2e4bd47c353ad8872187430a834f0bba0c3c2c453ab8bb203142f893a981c60a629d3c09704da00cc331843d081d3bfe0318f271f16025c0fb80d51dfd4c0621c861d0c2a025c0fb93009dff09b41e28f1303e20aa477f938b817200f49c553a58bb23cdc2f88f7ea7473e842488ebaa7433a049588f98a73f3cb47388f2909c24ac479353598be239cc79f92b126b14e7678e85f11e513db675d8f6d01f24e6e18f818a87e70fcc5f35399a6423c7a9cbc6d301714e5675c84e11d694e4e9c982a51ec54e4e9908f24a7231edc34d538fa66e3c841538f6ca6fb103c9be837b1ec12c669488663271e306c0c580f916314e3e996831f1d523cb433c84910a1d4e3605c938b8d921f1c3588076a7130f140a88074a70f054409a537f80c64dfa01bc063006e01da9c2c4911d694e0e08b930b1db14e062d28400a66f0a9499b537f81724df636487c70d62018c01f83bf00ed4dee331876f0ee61edc3a1875b0da60ebc05c837306f20a942078f26894714bc2515379a5861dba9bbc2a5063e0044009818b07f209929bac3cb258f018c963537389ba30529b8c49125514dbe0aa9244a6db055498a52b3a5663e242148f92a6d71b2405c536986a60c7c5105367a67e0a7c79053338172470436487c70e3a4ccc79082711df548be91780b8a6cb07b491d536381720d4c917d22f057d4d861e2844ea6bf0c7c607535d858e) (ReplayFast.packedGroup 6 0x3c1c1bc932904d20eb4737826f0ec210548fe93daa863018c36586cd0f921edc376875b04c60eb273fce7f062a052a9d0c57b1e3212447534e7f836e0234079818684c706dc0c1808d00220de40c5831f1dfd060e9d082630306031c06880d301920354369941f1cfe49940498eeb086e50ca9d6c0c50126069a9a2c34b0cc619a433291af06e1060e0c18f4aa5f7198c28e866524ca1512947c0b9252e04d2202c6650cce4bea0c1d3a10cc6060c290848904c60234031928f080a4d149d68f5f0e3e10c479a8f690da60a841e481ad02c202e436486cd0f8e1edc358875b00ea001c1d653ad8cc64e842908263011a185433286670c3e17642ee943d0aea180498393d3288212849d68f35267e4f447b25345880a4a3c0c182632742023403193451ebe10c4a1793fd0eb61edc36680b9035a02ac369c6630da550ae2058f64a6c30dcc1bc94391f154d160c193028da73d9c8d78ee4880b4a3c33193a10306147429185210912098c046806308460f14202932127ca3d7c38f8f211e6a0a9c2f2844f0ede1dcc3db87430eb61b4c1d980b9030230da202c3c508464a3c33193a10306147429185210912023403193451ebe4ff49b08181017239b420253618c2a18742c6942b28614d161e2806327c94a3e33193a103061484131808d00c6185430f9345192e4a3ca1194351ebe4acca1e82a7288202e49b0943b1ec951060bf81ad24ee3b94a1fc30f069d4d861bc848900c61b343db875b26c150f699086630a42185430f8f2128770d3c18784a0a86b17642f88f52a51f4d1433193a10306147464b93210a4614842448263011a018c21183c527ca3d7ca1a8f651e4e49941a782a71dd20c0c18781ad251e3ad2a1ac06303064e843318521091214742919345078a4f947af8423088602343328379075a1d5c3ad87c70f6e1dac366844f089610541fa9435017206044339401284950d699082a70b7e39c449c80e128494f9621185d90bba177c8dcc57523714d160c182632742023403193031ebe10c49f29435285e1d6c3db86cd017206b49a294231dd24f9c77254238cc646bc9328f66a68b060c9818f5f086202349f2943500c64e84a17875b0f6e1b3405c8181035a1d5c3e386bd02fe19a433183ef2846507404d8039013e0fd49a291af034d50be21886630a421224031942f06e60de4a1c8a8f193a0ecaa1cc663286f02642075435854e0aac9ad8f071e2a025c0779433a4ba0312a17c4310cc614842448063075a0ed41e4857d1e2d4f96131818326063d7c218866327421484244808d00c60f14a17840527ca15f4a198f0f054e499405c81ad1db54f9603181832742198c29084890a3a148c9818f5f078a50bc20284310c2a18742c6808d27ca50c2a19c663151e15f404c840f1e0e00cc136543188624b748dcc3b32372113a202c4310cc61b343db875b075a0ecc1b98405151d50be1e2818326063d7c21886150c3a163433193a10a3a148c2908489011a018c1bc83ad0eae1d6c3e387b70ed61b34227844b07ea30d49f2c18101720aac7864c358bbe30d42dd942883073d2c9d084371ea6098c9d0843f0876060c9f2871f09ba3d92a09d429186a16ec6194e6d8d9a1edc3ad86c90f8e1dac1e280630cc60de49e483ad0afa1224784851b0bca504a0c1d3a108763d3c0c193a1087e3d7c73684370cca199c2d28c35285a30b42dd85f7186550b630e86150b05060e9f293a10876098c0c184dd1eca0d3c1a5926506060c3c1a88ee926de3ad29f2d3a11cda10ec9f28f4f274210fc30a861d0b1a3d7c2d28c2d0afa3c329f2c263274210fc7af8e6d054e10ec20f808d00c6060405c86cd0f6e1d6c3838f0d03da15f49e4823527ca3d92736d3a1087e098c736942d26421c7c790542da74210fc21b86650cce39b42fe83c51ebe107c0bf861d0c2a16349668efd030250a4a15c57d186e3c22a14d2dd185d3bf677e93fd85420aac78452cd80c601c478e8f070afa4b32736d39904c64e8421f8f5f0876107c060808d00c6187430a858d285250ac5f78e6d26523c84783926505564ff493a86a49cdb098c73c8e6d24ca06b47354bef882a2fbaa15cf27151e3d9413492dd06960b2c6174bef97de2fd42e08beca8534e8420f808d030250a49f68e6d26523c7a736d3a1087e3d7c20f8e711cda39baa14d3a1087e3d7c21d841f1e4e3c4c736c2ab1cd94fb601c8379082a027c36086bf0f6e1f243ad876d2815098e9d0866304c6034406a93ed1efe46bc7735427886e3dfa9f6d3a104c6034406480d51cfe024c069941f283a0c7c063866327da50942059422a84b01bc06253eda74210ec9f64e7f8cc639fc8d78e6aa847198c30e861526061634a1091af1dd23bbc76d85a527c150867c58f9b0b4a4d12a0fc6631dbe46bc79d541d8cc650648d78edd265239aaa0cce7f26523ca2a04cf2f26523a0a9f6c26301aa4e8421b84dd1f154d1630e861527da3c52131d3a10cc650241314f758cca199c221842725f63e221f8c3c9077e3dd2131d34504c650647bd934504c60c7c1f883f717dd506e19a86690cc619947bf8f37235e3b9c1b683531799506618f842908464acc9dc8f8aa80f01ec96981ce84c7098ca0353358cc6147429185d9282e4c1c99a5417855e4e942ec85df07ba113a9f8c43f1f11098e9a282a5011a06dc03180b90d9a)))) (q (q (ReplayFast.packedGroup 6 0x60c331852f1bc2376c2e087a48757097c93283ab035a3b8a1d5c3ab1ebe3c3412f834f0606023403182ab0afa1e921d5c43907563d4a3d2c7a501710eae12f9265087e3e0c1d58f4a9f0706e40d68eec87573c3412f843d011a0eac151857b1e9e0de49e48183011a1d643e4876507f6105478f93291ced0eae1a7830300c602e436687b70eb61c1c2bd93cb002608d212fc18304be0eac7b380ef1f06107c7ca4f8384be0eac7b380ef03063e0c7b584371f293e0e12f83ab1ece03bc0c181b91f063e565498f951ec54af63318097269e24027cacf5f1e1e198c30e86150afa163447e88ff01893e0e12f83ab1ece3c3c0468063086a10e47b28f6326b63d7c1bc857d190302e436687b70eb60f2c1d743ab8756107c981850f8cc6107c32e92b287570eac12f850f036e0234031930326b602e436687b70eb6241ca1786c90f8e1bcc331851d0a463dfc8d78ee71f062f660b081ca920f198c290848900c63e249628bd88a1f060c331861d0c2a030421b843f08765034a138f151f1616342be8de7182637ac2d283390b724ffc6408de9059609a21d5c25f0306198c1d593030a1e3c6478a8f1b0cf203bc4838f1792120312287c1b7011a018c1d5930326b6143c05c47619f323cb40778e7e8a1f060c331861d0c2a16349ef93770afa23f46f38c131bd60c7c33c85b91e5a0b346f443ab87564d6c7b881b7011a018c05c86cf0f4e1e1c0c1861d0c2a16343b08f191e363c5c2874761836e023403180b90d9a1edc38380c10306198c3b0857d182637ac18f83410cf23cb495e82348ec306dc046806301721b2c3e486ed03064d721d5c1b704be0234031843d08723e2c78a8f7f06f20aa405c86cd0f6e1d6c2bd83af07923e5212fc76104be3c3c1d581830cc64f64290851d260612242918f5f1ec6198c30e8615078a1c442be858d0eae37ac6f387c70b721dac22753d98306023421f843b1ec63d7c7b2857d06f24f249d593b18eb24d7e3e4876484bf097c3b0c41f0846109c9818f8884bf0eac12f930326b61d8273fc09701891d86331852109124c0c04681b700c602e436687b70eb61c4436587c90eca1b243e3876b0d6214742918f891f060f6c22587610cba3dea3b0c183011a505420a93811cf64ca4792471180c60f145ec425f836e0eac0c1808d00c610fc21d935b01721b2436586cd0f8e1f243db876b0eca1d6c12f8f111e263c6c1bc935f2815097e04681b700c602e436587c90eca1c4436487c70d7a10ec06081831cfe0f149f88f7b04be0ffc1fd85a5000e1d8273fc08d036e018c05c86cb0f921d9438886c90f8e1ac430a843f0c3a163421d80c3030639fc7bd825f282a0fea73fc08d036e018c05c86cd0f6e1d6c36587c90dda1b243e386b10306198c73f831f0316304c0798011000603e42be83ad00ea4ec475d4e7f811a06dc03180b927b24d1a1d5c3ab1cfe3d8aa21c4251f0d39fe73f83ab03064c0c9ef543b81d603129efc6630c3a18547c38f890b1a19e46f58c1b1bde241c2db831f1be20b3479253c580c602e436487c70d6201dc002923a859b025c13482cd018939fe1d58e7f1ec54eae9c083fb1e4210549948e789cff0eac0c180631cfe3dc29bbc6cb0f921bb40db8183011a4d769a38f9f863e0622287c6790a1d3dc606081830cc6187430a8f871f12163433c8c1b1bde37ac18f85b71e4a4d746f84e7f836e107c060808d087a3dec78882a901721b2436587c70f921af437687110eca097c1fd800726ee1d86792932904d239ec13780a084bf0aa405f80c1011a104420a8f711cf64ca402c8f2504be02a21d5c183011a018c331861d0c2a108c1e2876126064d6c2c683ab1ed63c3c7af81b90afa02e46f58de70d921b342dc87c70f6e1dac3ad844f0a062f621d5c76126064d6c1e28423011a018c33181b701721b343db875b17b239fc07583ab01324eaa1d5c6cd0f6e1d6c36587c90eca185430e858d0846060c04683ab27963e7c547857d07f64d7e9c084151cdf3c1c9948e6e9f3f3e842458f9e8757198c1bc83ab1f223e4c33c8dea9cff4c0c36687b70eb61b2c3e487650dda1b243e3876b036e198c97a865d078a108c0c1808d1cfe4f2c547857d08023c6476d85b725494bd622186650a86060c3318fa11dde4d1c297935e9cff060c0468011030d2f661d683b306e60de4a1c8a8f1f251d861e284230306023403186630c3a18543b08f6b1e1e06e45ec8f5f26b616342be80b91bd6379c36486cd0b721f1c3db876b0eb6113c28183b297b3108c0c1808d00c610f47b2837917b215ec9e44bd98eb21d6c3e487b70eca1b341fd80b9082a0a8c58cce7926523c823b0c3c50846110c0468063036e1d849ad844101721b2c3e486ed17b2122473f8b18a3fb00c42064e7f8186060c31086151cfd2c6604681b700c602e436787a70f0e1b2c3e486ed0182060c0bf8b1927464f14136849103ce4b1c7534bd98d9a1edc3ad80c1078a108c031866327bd1d860db8423011a018c3b08bd901720aa478c8f1789163c5a5ecc761091210f40db80c3078a108c221818300c601c433186c90d961b343e387c90f6e1ac43b586ed0eb6098c9e585750baa177c22793a123fa053403a83eb00062f64671850325e947f60618eff8c42185418a81488ec310f40db80c1078a108c0468063286202e415282a91dfe) (ReplayFast.packedGroup 6 0x3e5605c8ddb26be1b2a640c08d0cc603e42488db11b6e171c95443ab811a198c30a86650c3e10fc21c8de10a8612947948eb71f0603e42488db104b64aa20e7c03704be4c840c1808d00c6073c640938f01721b2c36687c90f6e1d943ad8f9507564c547bb8c9725be32741bc8ddb281d0eae046806304be4c8401b81cf19024e3c05c806f0306198c1d5831f1836215c33c80c501de3e6a640c2af00c617642ee8a93273a15d47b39361054a32020e7c03704be4c840468063039e37849c780b9265a3d9c21b8f6aa65b1b2c3e48765006e378412f9321030602349ec8f77086e10eca068ddb1f15378621f84391f31073e01b825f2642060c0468063039e4e3c05c86cb0f921d946f08f959e423d9c7af93e31bb63d926f0c08d00c602e436587c90dda060c7cf83ab8d9e1e9c3c386cb0f921d9401b825f2642060c04693471e5219e49f1850b1e4e0de427c83fa839f023421c8f6726ba3ca201bc25f00de023401b81cf036e510493280eb24ba031404980991ec639e49f68f64839f0eac12f834f061e00dc33186150c3e073c7ad8b21894214820e7c3ab1f2a097c1a7830f06060d2c932803708864c840c186630c2a199430f84fd039e150c2528f5f1f0617649de82cb1202095c3fe43ab806e097c046806307564e4c05c86c90f8e1c743b58b211bc24a7c7b152bda57a3d9294fd3210306198c7c48c971e4a0c7c60a8ee78b4a3dea6f0d3351f0d2c86046806304be0eac9c980b90d921f1c3b58b211bc23d8a590c03704be4c8403781830cc6505c7b18f250a5e0c7c773885728750eae01b825f2642060c0468063078a0eac94f938f01721b2c3e48765262a3c847af8ddb16414c5636687b70eb61b2c3e487650dda097c9908183011a018c3318f770a42122464b83ad25be00449cd4f77830602347d08f2d1eee376c7c8529f84be4c8497a929f1ed54bd61e280630cc6148428e84890a464f9294fc1830cc63cb49e6831f253e3e421d5c03704be4c840c1808d00c6198c1d5938f01721b2c3e487651bc23c847af8ddb1eca02649be4de1806e097c990806f030605fc3318de101d6031442b89090cf24cb26f0c6cf0f4e1e1c27e825f2642060c33192f50cf2306c285831f0a5e3b721d5c3c5006e097c990806f0306023403186630bb2177c6f083ab1dca03ac0628093013239e47b28f79882a22d21d5c4fd0756128a6f0c25f006e17742ba85d90bbe4c840378183011a018c3318de101d6031404c88571212098c1a180b89bc313f41e284430306023403186630cca150c7bc8de11dba02e418f8263253f215c2054f798cc614bc95288f926f500de01b8f4a9b573acc9b68ee6839f02340318f1f054e02e436687b70dbe3abc98a81551dc500de7bc825f069e0c3c181834b06a20cd493294412642060c04680630cc60f1401b8f5f1b563d6c21d8f95054e02e436486cb0d9a1f1c3e487b70de61d943ad86df0272122428d85231bb63ba475a8155039d376e1bc938082730eb4008837902723ad26d5c3c50306023403186150c3e13f46d584a5054e02e436687b70eb64a7c331937e806f10fc7ad861f1ef2097c1a7830f0c2a10fc252844324ca19942a1833528824c840c1808d00c6198c6d5803701723e0c12d8def1bb6140c6d84f838cc6306c6078503180900de21e8f7904be0d3c187833524ca510403186cd0f6e1b7c01b8ee91d6a055407c8491026900de36687b70eb61b2c3e487650d921f1c35883c51ef2097c1a7830f069602fc0608183011a018c1bc93c9075a0fec2ba8491082a175401b8e67059602a26d5c61f0c2a129422186650a86198c76e8ea90a5e12446d54f799ef23e0c0db8f629f073de47b1825f26423e0c9c7808d00c602e47bc84430306198c332866726ee3c9418f8c15183616e42fb8c169ef33de40db8f449ef3097c9908f83271e060c046806301723de436587c90eca502c7b58f5f08763d941bc93aaa817097c9908f83271e023403180b90d961f2437686c90f8e1ac47bc83c503064f6418f93ff8316000c03b53d9a6423cb421d92df8d9a1edc3ad9321268e4b7c7934f799f063de47a2537f9b620ecc2e08db69ef3023403180b9088613f422080c10306198c9ec831f18364dfc33c8f7906f610329ecc6cf0f4e1e1c0c193470cf24f2e293850a9f07097c9908183011a018c21f925d1f063d8c792935d863e0a9497dc0b90d961f243768188a4bb06dc0dc8f6a9f0702340318f8301723e541528f449f2b4e6412f43ab888619940e0852f0a860eaa7c1c3c5087a10fc12f93210d92098c3e385750ed617542ef844f1eb610f41e28f1f1e8a3b6e0c1866328620c7c2818c1a9bc33b941528edc8757198c6078de11bb6096c1a18f2084c71b343db875b0d961f2437693c92796098c7b2425f84be0eac20f8edb26063d7c2188f7f27c64aca76dc41f0886108c97d94428757097c92e81830cc60eac76d8f831e2a03bc9f18a93018a3c4c7af8097120216947834f839e963b6c1d5825f24ba060c331861d0c2a4c0c7af858d0afa3d4c47f80ef01893b6e1d5825f069649940c186630cca110c97d85431f063b6c78c852f1bc2376c47c93bd0bb237742dc8f5e9f0749947c1834b1f2a3d7c9a7c2d10bb10eae1d58f4a9f2b4b14221834f0606499433285431f2a3d6a962d2651dc53e5604680630556)) (q (ReplayFast.packedGroup 6 0x2e436587c90eca1c440608437086a3b6c136826304d13b6e7978f770afa4d5a60bc6150c3a163433186650cce3c542fe8f9b0afa02cc6f44a7980f636c401b8c1714f24cfc7b1808d00c637b605c86cb0f921bb40c18f9e9b6306dc0d686d324b9305e53c8037267e060c046806301721b2c3e486ed182e3e7c7874c178d9a1edc3838063282129e653c8b2388724c0a53cc71100f63c547948f670552025c1368269036e098e0f3826f04c51c4601b8f3280f7073c03d440186720afa131c08d00c602e436687b70e0e060c919822f06062e6a09cc6630bca19e46f8407b9e96110c01b81830cc6187430a86650cce04e42fe807b0e3e3d7c2c68c171cda3c242be80b394f2379a03dc443006e199433381390bfa02cc1e2818300c6198c03d932104c6100492e8f5f0a4214742f28c170912148c8dc4401827201ec990938f030600dc22186650cce17f413180b3011a018c33180b90d961f243b284011ebe3c842f28ddb120650aa200c13900f64c849c7808d00c602e436587c90dda1b243e3876b0d62060c01b84430cca199c2fe826301660f14388831f08011c463318f2f0bca37c422786790a461474796407b888600dc3328667027217f40598183011a018c30e861526b6163403d80b9036e3d7c60b8f3480f7185430e858d26b6110c33286670bfa0f1433186c90d9a1f1c3db86b10eb61c1c38884890a422c8c60b93a300da01ea60bc5e51cd901ee24480631e364e8c03b807b000a0534117830302912c8e30a861d0b1a198c79a8f091e823cfc33c857d1bd504e601b8443080a02ce22180370306198c332866701664c8409c871f0bfa098c59181b724ba3d7c790843b0bca3d942d28dec9647060c01b80b3264204e438f84430cca199c2fe8263271e0f14046806301721b243e3876b1ebe179422784f9089910060c1808d00c64ffa131c66326463d0460a8c1b0b72305a09cc0b3087e04e492e943f253504e621e843f01664c841e280370306018c33186150c3e098c1a5834f06a20c0c18784a5058204e414d86b51b62096c6024139878a00dc046806301721b343db875b0dbe04e435a8f5b08024e1235acf3f09223aaa160cf2d1e4e3aa41bc927d09221b9499583ac84c710f421f83c5006e060c046806305824cfc05c86c90d96098c3e387c90aea1dac37685d50bbe113c35a8f9f1ed51ad61e2852b1db63da2160c43d087e02cc99083c5006e02340318f211e5a3bac78e40b3878a110c01b81830c3a18543328667016617f42c686b5058206dc7af8e6d0bca2c8c79a4e6d8cc637c46f685c11bd12c8e0318f09246a15f494c42c1806e02cc055803701661ad4160808d00c602e430a861d0b1a110c33286670bfa0f147788b231e323c3c78d843b063e39b454794289de300dc35a818316463c3c7ca8f1a964702349e2857d1ebd1d5e79a8f951e811ad69fe8f5e858300dc0bf8443078a02cc160808d00c602e436487c70d623bf478242c18c2a18742c686650cce17f49668f2e81670f1401b8063087e0b0405981b924ba3c6479f834b069e0d4418186b5278e3cb235ac0c104da09a40f3826f24e10b0621f8037011a018c795834f06060b0478c8f3f053a02e4976929e858300dc16082510d6a4bf41518f088d6b0b04795834f06060d2c1a8843d006e023403180b90d9a1edc3838f3308024f547894401811a018c05c86cd0f6e1d6c36587c90eca1b243e3876b078a060c1bc93c908020eb42ba84890baa4a1c2ef8257089e148c7c142c19e560d2c1a8843d01820f1401b808d00c63d84136826903e209bc94f8f3d053a3c4c778803d00ee1ac435a87c70f6e1d5c39093c9058215d45914f3d806e018c79c932f06f200f403b86b10f8e1d5c79e83aca53f03041e2834b06a23d84134826f00c602e436687b70e0e48cc91ac34f0606030491a8f089ec3018c78e8f07053a02e49e293af0d913cae21f83c5011a3cac78c8f6b055215ec9e24f2b887a03041e28037011a018c7b08f2b04da07c494f8f0f1e6a3bec14e938aa53f110c01b808d00c6199433393f50172098c2ba92458c0217527b0c43d017e03041e28037011a018c99f80b90d92098c3e385750ed617542ef844f089a3b6c7b28f35082a10448e08e7925c63d82795c43d006e02340318f1d1e423bae14f80b9286236ae2458f2a806f0abc01b841f039e36ac9d2850e9b57073c20f842904be4f8c54992b284bf325c7c541cf883e108c21092f2806f097c01b81cf036e5104932942324b9073e01b825f264201bc157808d02fe018c33481cf253e49941a5834f06a20c0c1878dab274a3d7c92282a701721b343db86df1dd603bc9d652459dba3aa40aa80f9248936ae04680631e4a320415380b90d9a1edc36f8daa9dd7018c775936d1d6d4a7e0e7803704be4c8403782af03064b7c9d2929f1ece3d7c07793e3257a031278bc6631e5e3c84794867901de3c5a96fd4271e4a32047b18f871f2b198c18f8679183532067c483ab88723dfa0e7c03704be060c0468663039e0cd41a78303061e0eaca1a8f5f25be03e46408f5b0a4250f424482a725510eae0e7825f069e0c3c1819265006e4c840c1808d00c60eac7af92df19023d6c21b843b1e523e2c1538f949903185430f84fd094a320296fc1cf04be0d3c18780372642060c04680631d6e3aa49f182a71d6a) (q (ReplayFast.packedGroup 6 0x1d6c9da8ed71f2202542054761806e10fc05b843d083e03040e782a5011e0fcc031866301721b2436687c70f6e1ac436f8a2b0ec23b4c6f087a3031e3adc07980fd09224e1c74d4a2b806e018c3318ecf0f46063c75980fd1d2e241e01d88fd82a201ca3b0c03700c6198c0c48ed11f221e8c0c78eb501e603f424893871d31143e3d1818f1d6a03cc160c30526e1073e1f980370cd2198c28782c126423ca476181cf012a063c07e8761284a215607080eb03551d8601b8ec30f463aa43318095031e03f474581510076045c031843d087e097c79683ab07f30fe43abc3c5092201d4388c3ad0d4b49a435843f388722a4a0fbc0370cc63b2c790809503ed0b06981850f006e030421e843f05820eac12f80b705520fca287c0c901aa50621f9c091083e00dc03180b90d9a1edc3ad81891da637842bd87a325563ada1d5c0370cc63b3c0fb8f24858300dc3318ec103ee3c1a12fc0370cc63b4479381f7a52a063a0c4c037022e0fd405940b7837606fc75c87a31dad02ce04883c500c602ac05c85750d9217543e385df277d02ae03180910d4a4f2201bc037018e034c06a80b3016e4f0c79d80930156060e21c9432816f02cc01b80d1258902ce01b80d501a603440c180b3031202dca0f87571e7d02de0c48183006e034c06480d5016602dc331861d0c2a4f8c0fb8f5f1eca3d8c2d285830aee379a0fbc189063e060c05981f70cc6183430e86150cca199c11e856d0b06196c6088c130b2230620fbc189030600dc06980c901aa02cc05b81f71cf23d7c9588f650b4a08be7878f5f0cc6187430a858d1ec615f46f341f78cc6060c0c4831f0166306c60a861d0c2a163460985c1243e3c6a0c5c57b1e3506260c1803701a6035405980d10cc606249e1941f1e6a3d0478e80931e7e07dc33c8f09031615e46f5418b806e034c0c480b32786024c78e81f7045d06260c1803701a6032406a80b3016e034430e86152812507458c818900de4c8479693e31e2e4b7c2c1857726ad062601b80c91cde034406a941d016650240c1818927be198c30e86150afa163447e8deb0cf21d820c4c183006e034c06480d5016602dc30e86150b1a3dc42be83cb0cc6379c6f58cdf0b72114c73640b78cc63cec7b38f9b28320c7c7ca8c151f3216947c5843b04bd02ce01b80d501a6031c0c18663016610e4549818b27863cd4049831f10aa0312059c03700f703547a94037806e0eac05583ab0166107c03d803706960d3c2ee85d906a20c0c2ef818905824f4c11c80b7268a0fcc28792f11e31143e03191d687e73ce42158f3e858300dc059841f0809062620f818b058206249e98f2708564d1479643ab8166143c1d580b30e224f4c1f98f6308523d921f9d3d30306198c18f93b907e63052388c07b1efe02cc03d8429085e3e2ca028f9888032e6c64243ab8756143c05943ab816600dc1608f25085e4fdca028f2c8583107c9f9418b9e764ea478e40b3806e02cc05580b30e2201ec01b834f03160a6c16083ab0872177411c80b3006e01ec1a7871103160a6c16083ab087217642ef834b06a2023403193451e3206e491743ab8606023478a830f080a3adc1d58de101f206d49b842c18e22062c14d80b3069e0c0c1a5835100f6023403192370e161c0c3c487c70da21c7405c82bf0372177c6f085d8831702cc1a78303066a1c4403d803700c6062421c93d32752062c187943d1e4a0f2c160418b8e2201ec0598b2303130d3c181834b06a2018c794809703ee492c1368f1504de079c14e927081671c4403d8037030602340318db101664c849b380b90d961f24376840103123d8c6d8818a831310040c4807b1b6202340318711006e02cc990936701721b2c3e487650306198c4838f671ebe376c96c8f64920f100403d8db1011a018c388803701664c849b38dec88034e64059418980f636c404680630e2200dc059932126ce02e436587c90dda06242008f67087217742ba93751ec510060c1818b811a3e7a0c4d3211e5210e42ee857526ea3c92059c07b1b621c44046806314f24d6c05c86c90d961b343e387c90f6e1ac438e86ed0e0e02cc0c48f63030601ec12892df26b6198c18f8c15192e062c131d2af1e35062e03d8db1011a060c18f818b000603cc33188551836018c91b92b700e60c0c131814d02863db20c4c0b303123d8a117c61d0c2a16120c4c0b31e2202cc03d8db1011a018c53c935b01721b243e3871d0e2200dc0c186630cca199c11781891f12098c6f785b70bf237c2131c6630b8216ec2008c14845f02cc7924189812e02e436487c70e3a1e9491d830303ce2e6c135826f057102ce03d8db1011a018c53c935b01721b343db87070d961f2437680b303120c7c78793551ebd06260c1808d031102ce30a8a790c3a16349ad807b1b621c440c1808d00c6198c0598f0f1e423d7c04b857d1bce48ec6f581e70b7209ac13791c0816701ec53c8db1011a018c9ad80b90166500c78340b3830601ec53c86150c3a16346d8808d00c64d6c05c86cd0f6e1c1c36487c70e3a1c441318a2b012e02cc2ef91c1057e09bc5cd826b0606079c11740b38c2a18742c681830cc6241c2be80b31cd9241e046806301721b343db875b0e22241c9e08fa09457198c7978a2b0afa304c1a08dea84c7060c01b807b14f2305c30a861d0b1a36c4046806326b6) (ReplayFast.packedGroup 6 0x2ce01b811700c6198c05981cf1d9628e47af8095031e4c3c01880fd1d2605440fb808f054e16947b2840f1ec6107c21a843b00f63d9c7b583c5037a2a520fbc1f7039f02cc33181cf0a1e4c84205865d0755143e28781cf0816305a497c0631d763cbc78d81bb060a490464246e18cc602540c780fd01e61e8c01b811700c6024421685a51e0e3a2c7548151060a04cc37087a70d9e02e406880c91dba064c738470b806e02dc3318095031e03f407987a300c63cbc7d08c85011e48ac37087a70d9e320405c450f81664d6c0e7803700c6198c2878521091224bc04c840f006600c41b992231db23b045398431076a1d7c3c4870b04da00dc03192b71d8524be0e786630a1e148424480b326b6185430f892f0f461282497d2b3006e018c76c8ec11da20eac2be837904fe0ed475f875f03d21e2438582308a1f1854059861d0b1a4d6c0e7803700c6198c05b850f0132103c018837306f6488c7668ed91dae29cc1df84310cf20ebc498875b0f6e1b3405c80c900f64ac4734450f8166073c287840b125d36c63318095031e03cc3d18037016e3aec9d18f1b060a4aa4640c0d101922152497c6150c3a163401b8ed31db23b0476b83ab01de19e42be8097125e0312287c0b3006e02dc9ad81cf0816035495980371db23b04768857d0155102e334866308150eae01b9382839f073c1d580c301664c8464087a30cc603040c7802f285a143a64bcea926de3b72640c037022e3b4c76c93e326150eae01b81cf1456030408b866307563204767818f005e09b479285a51ef64f8c7bf4a2b818200dc08b8663086e503421d8ed31f16063c2d2802f04da3ca21d5c615016618742c681cf006e187c1d593e31f363b4c78a8f990afa1e8c33c8eb7094a12446e743ab806e02dc059935b0182045c33186210c2a0eac3d1818f063a00bc07980fd04da306406880c907f221542d28ee9032639f21fcc6150c3a1634796875707f10eae20f80c1006e045c76c8ec11da24c2c048932904da39a40f380c9258d073e06180c10166198c30e8615039e0eac60b87a3031e00bc51543ab806e073c1d580b701664d6c64b43ab818200dc08b93f108763b9c1d54c9781aa107c06080630cc6305c3d1818f005e03cc07e826d1e4a3c447598e97011e0c140a892889833107c01b811700c6306404780b90d9a1edc36f8c850b4a3c4c75a8a931d3132160318ebb1d3e2a4c78d4c19883e0304031807104be3c1c7548091060a02e494b92e8982f00dc7674c11878a035420f80c100c602ac12f8eb51d32023c01d81511529073e30a80b3039e1e8c13180c30cc603040c7802f0c3a28ae2c1850e84c70304331818f005e09b407e80f30f4600dc08b86210c2a0c74515843b04c62c8e0dd8ebb1d6a17262d28ea884c74cdc06a841f006e045c03185c90eae023c05c86cd0f6e1b7c13180630afa3aec74f8a93860a4b9a2e4c6150c3a163406a841f0182018c0558f931e26097c75a8e9903da023c2e44a2b8182198c0c78031088610342204855a4863bba2e4c30502a217245d947579e5e15f478343f99e5e3c1c75483438cf20c145d941cf81aa107c01b811700c63b6415681cf26424a44985843b016e3b5c05c86790d921b3436787c70f6e1e9c3b5875b0f0e4fac9e541cf806e3b6415683c501aa107c08b8ec10afa073c985843b0311073e01b806326524ae47344189806e3b64760857d0c2a18742c682ad01aa110c20f8063016e110476b8679126202e436687b70eb64fa2059c0370cd2198c1f9807b01663b2c7b38095031e008c07e81cf006e28e47658663012a063c07e8e9302a24c3c031841f087a10fc7b28f6b1ec60de43ab40b387e600dc3348663016621540598189006e0fe42ec834326050fe63318095012602647348f791da10d0e1699424816706241f9807b006e198c30a861f0182107c21e843f016e28ac0598ed31bc23e2c3d1818f01223adc25280f3092236dc602834307f128ae01b843f016e107c06083f300f6018c1d5808f054a02e436487c70d6228aa059c037087e02dc21e841f018206241f9807b0cc6185430f80b304be3b447c8808f054a1e8c0c78eb5094a03cc2488db7180a0fe61a092a881670fe49908037087e02dc20f80c301820fcc03d80630cc602cc3d1818f005e03cc07e850f0aea4f24055875d054a1e9c7968ea91d161b843b0c491270d143e3108615062e08ea059c3f9264200dc21f80b7083e02fc06083f300f63b0c15280b30156104420a85751d9a39a42ea8059058e02a21fcc037087e02dc21e841f01820fcc03d866307f23c4c12f8ed11f220aa4047850e87f300dc21f80b7083e030433183f90f46063c017826d0ec20a9453cc2a91e0d1d861bc8091078a0fcc03d8063015602e436687b70eb64e841d643f9806e10fc05b841f07e601ec76082a90af602aa0c4c3f300f600dc334866303123b2c7b38095031e008c07e81cf006e28e47658663012a063c07e8e9302a24c3c08b8063083e10f421f8f651ed60fe47b1418987e601ec01b86690cc61d840c488559da6102e04a818f004603f40e7c855018906261f9807b0ec200dc33486630312073c7678095031e509407e8854839f0fcc03d8761260506261f9807b0ec217642ef85dd0aea073c152808f006e018c331842325ea02dc05c81890d921b343e387b70ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae01b800d14723b2c3318095031e03f47498151016619749878117012202ac78793211e4224c42d28f5f015a4d040de81af1ed64c1477240ad88523d8a055c091006e003451c8ecb0cc602540c780fd1d260544059865d261e48c435987c90d7e02ac0de81af1ed63b9436981931cf2105404f40ab8166003479a803714723b2c3318095031e03f474981510cba48c435887c70db61b2414e809101e6018c05c8135083e10ac24485211ed5003605980370cc602ac04c800d00de4c8449893d3015a4fec05b40ad8cc6026401b80ad03123b3a056c663013202d40568189a3fa063a09cc5e5089902b601b80630cc63b1475092911db2034c21880b90d921b3436887c70f6e1e243b5875b0f5202b4a1c837306f63b341df83ad091212442908ed6816b00dc03187a31d8a4a4476c80d3086202e436486cd0da21f1c3db87890d621dac3ad87a9015a50e4018837306f63b3401f83bf276502b601b8ed908623b1406986650cce10d421d8ed30bfa3b5c2e78138801b198c055803700c6003405680b5016e10ec2909439182212241b9837b0f463b3476783f1007e1c4403b400d81664fd433180ab013200dc0068f371d9e3c4406987a3031e03f4640400d816602ac9fa81cf0cc6026431086150c3e00343d1818f063a00c42078263086a10ec75b8f151f363e6425283050cf212445ca400da7ea073c01b80631db23b147608a730862034c0c4943906f63b341df93c5253200341184189806e10d421d81891da5073e01b8063087a4e9ca1c803106f6488c7668ec51d9e3b04761803f077e034c03b86b10f8e1c0ca0840ab806e045c05581f726420eac3d18b23015607dc99083ab0cc602540c780fd016619743d18037022e0d1499b81cf00c601c4334866504663e2475a8e991e4e00ec0a8808f24b202e420f8f75245617147c58f91235e0db49a8835302ea264a119c0ab03ee4c841d58663012a063c07e80b30cba1e8c01b8117068a4cdc03180710cd21994048850f046602e4215842d07ee108474f8fa11f3605448d7836d1dde05d41a98988846700dc08b93210a1e018c36487c70d6208cc2d289071d1508ce36487c70d62018c4838e9e83ef073c60b87a303ee06ec75941f7816602ac0e7935b182e198c04a818f01fa19743d18db701564d6c05981cf182e1e8c3108615063a07dc119842d1ebd08ce17080910cc602540c780fd01e619743d1806301721b2436687c70f6e1ac436f8c8507f208cc99d8ea711fa3a22119c09100c602e436687b70e0e1b243e3871d0d7a09bc01b8117057648cc2db8b9b247608cc1fa800503d20c140508ea50506399a1fcc0631d563a345498f0883ef198c04a818f01fa03cc3d186e1125d073e05580b3006e045c0e7932107561e8c32e834516460eac3318095031e03f43d193372566018c1fc81f71e4e3ad474c808f0076054405c86c90f8e1ac464e807483ef198c3d186150c3e2c8499b8063012202e436487c70de61ac401b81170f46143c3318095031e03f421b8a2b03ee4fb42d28e6510aa0d4c0e443f98756198c04a818f01fa03cc3d192b3006e045c03183f9012202e436687b70dbe143c2e485a527464e1c74f45c980c63a2c3b08f2c8a1f172475d43f980c63c9c75a8e991f22023c0a88491251d0d1679c8f1d0b4a3d020e7c0ab016600dc9ad83450f46073c05b8c1104c628aa0e7c0b301564d6c1a28663012a063c07e80f3005e18543d1865d0c3e143c59080ab26b602cc1a280950f461974331818f005e03cc07e850f2566018c38580b90d9a1edc36f8a95015602cc9ad83450f461c2c3318095031e03cc3108615063a197495981cf07f20b8413786b48e17187c30a84a50c3a16340488f931d6a3e44547849111d51ad630a861d0b1a018c6d89233238215f496e83370f490fe679c93311d561ad404892a8839f0d1404a87a30cba198c0c7802f01e603f428792b300c6073c1fc870b011e4d92287c26d18310d1630a861d0b1a4acc01b86630cca199c76c8ec51da23b042be850f036202dc75e91af0bfa3b4ca1485e5068a38aa287c57d012200dc76280d326e902ae28780ab0166198c60b8095031e008c07e8dda9bcf115c3004ddb8cca199c2ec80c51bb61802640ceb319023a5a6edc6691bb5143e05580b30cd2198c2878095031e008c07e8405018a376e07680e3035536de7898eb51d323206182815124a1304601b86630c2a187c59080b68cbb034406992272785073e1bc842901224fd43318095031e03f407987a300c602e436486cb0d9a1f1c3e487b70d621a5c36f8707039e197454acea71d123c8c9c3465d8cc602540c780fd01e61e8c03181ed002a00ec7428305246d073e3318095031e03f43d18e8b1d52073c783450f815602cc01b86631d8a3b4414f8091080a17742ba93d1036202dc8d78ebc815702cc01b80630cc6030420f8439087e01ec05b80ab0f46063c01780fd04da24c42878f7b1d663a5c048803b02a249fa287c0b30182198c055818f005e09b449880fd0f4600dc21f80b70872143c2ba865c92634cfc9b38f1c8cbb30447948f8b1e76023c9e8450f8cca199c92241f780f6018c7458ea91e5200ec9c441cf82a248c2055c037087e02dc21c807b083e018c7628ed11da63b5c767829f012202ac1e280b90aea1b242ea87c70bbe1dac227852b1da9) (ReplayFast.packedGroup 6 0xd045b5418b801a062c72a41cf805e009431086150c3e0c5424d814a831700347218e591c8238dc1548043082a033c0c1d2cf014100de30e8615006e02cc9c181b71eca3c3c7908f5f0b4a16347b1822f0afa060461640b381663b2c9ee80b681674f7492e40a989c24e541828f18806f3d1430a80a90c3a163405993830c4200dc18e831f03063c4c75a8f93151e0c1459c4183816602a49c186210c2a00dc18e831f0cc6137460a8b330b4a3c6c1828eb31d76143c2be9352816702a49c186210c2a00dc18e8f211e4e3c1c75483050cc6187430a8f250b1a1d5c26e8b968153188430a8037063a02a47658ed11d823a8418286630c2a187c9ee8ecf094a3b5c24884d9171902a601b80a90c42185418e80ab25223d1430f861527ba129498183f3063e02cc0c1939503163c4c7bd8f91060a124459841838cc610045998c05030607844bb81311d5d062e9ca84e11e320c1459d818987ea2cb2059c61f0c2a129420f92b50cca150c0c19395016603e47898f7b1f2207dc16041838cc62ccc7c18f19060a3ae2059c41f09c24e547768de101f2036493340a98c42185418e8f211e4e3c1c75483051d52198c30a861f27ba3c942528f2d092213845c640379e3e00dc9c180b3015104ce01883a48153185430e858d0152039c03681331eca3c3c7b18f5f0afa169449380c48267185430e858d01ce01b418f81331e263dec7c9857d10c20312099c31f0c2a18742c681330b4a30b42bc8a968267185430e858d0cc63c6c7c4857b182630b41fa8bec816700dc78f8133015206240b780bf0cc602cc8d7851503ca0b447a786150c3a16340c18f0f1ece3d7c2bc85a50bc2388a0c1c31f1ebe1694a0941339e3e00dc20f80ab252202cc21b92b502663c4c7bd81f725ae3e4a099c03725223c7c05480b3256a10dc20f80bf015604cc7878f6303063d7c1bc857d01721b343db875b075e0edc96d4133a56a107c331831f0266137460a85a51dde036497d4133a8423dfa059c441088602cc7b28f911f260c7c33c93d6816702cc7b58fa1063e16949f740b38c2a18742c684e125be02cc099822e8167198c18f8f950316304a054c00d0c3a18547218e4d1caa398c18f85a50b1a4f847294037a60600dc00686150c3e10fc05481cf1c7902a621f8037001a185430f80b30152073c73040b3801a185430f81cf1ca902a695a843f083e00dc78f80ab2522185430f80a90f921b2c3ac80b90166073e24d818982de01b477f40b389c24ad421f841f07e6003433186651c9a3964729831f06f2306c059853d181d02ce28181888153138421f841f018203ac1f986650eca073c0b780b31ece3d8c1bc83fb082a39e402680a9058614f40f241cf8dda13840068f9f1c9900de1f980ab039e3b4c75e80d9006e4c0a0e7d30307e63c7c055843f006e060c0fb81cf1dda03646f041f79f16036477441cf863e19942a186150c3e138424d8f82831311241d641839ece036477240b38dda13847cf40ad801a38fc06c8e58815702ac15282a31e1d02ae53c8f20806f4ad421f841f07e64a4405c8037015602b4764841f256a02e436687b70e0e10fc0598f0f28223d8a059c303279e1002058c4e11eb502b620f92b501721b343db8707018202b434a8ec0815b107c95a80b90d9a1edc383843f0c42185418a92371e1e3c4c78c84e1080102ae168807ba63a175201bc6cf0f4e1e1c20f8f271d863c947948f2d1dba13842978dab0a110036006807b01560d2c1a7835106060c3c01b80b124ca49dc056843b081502c601b80ab0162003201bc00d01664a9c055800d006e1c7c059809500de0d2c3328669069e0dc40eb80c5087e0c3c03d8eab037a3cfa01bc0b3001a02ac1a7830f06060d2c1a8932124ca102c01b80ad087e3d7a059c00d01560d3c187932100f6198c93b929d07564994982403780f600dc08b92750b4a4a12056c663012a063c07987a300f602b49b781bd1dd902b675181b31d7101ee006807b015602b4058d3d30e3d02b6006807b016202ac1a7830f06060d2c1a893210132198c93280ad031e062420580f3087a325c1538f5e8163003406880d501664f9c32e407b801a00dc08b866301564c841a5834f06a20c0c18780b100f64eec0598095031e1974079926507e6325c099c5a51ebd02c600680ab069e0c3c1a593210cd2199409981cf012a4bbc0fb871f06e2064c0eb818304664a9c0588037022e3a3478e8e731e6e3cec01d815104aa0f1498c42339d560a6c75441f78cc6073c04a818f01e600341a7830306960d4401b811700e21994932840b245a4bdc64b82a704b609547af897712820fcc21f82cb0a8625d44be930912f1073e006834b006e045c1d58ec30536096c12a8ec524ca0fcc0e785d9277a0b2c3f741cf9da63af475086150cca187c21f8ed7094a150c99e8ece82670034055834b00de018c33486630cca02b404a818f25de03cc0c4837103ae031420f81330172023c048825e826700341a7830300c61b343db86df039e4c6c09941cf806e28b20c4c663012a063c079800d25de0d3c187830306960d44990806f00c64994205922d192e02fc20f808f24c202e4743803b24b102d63d1925a8167034c068800d006e38c475e40ad806e3b22055c00d006e188430a834f10ca0c62006c0370cc600347658095031e00c4055840d1ec9)) (q (ReplayFast.packedGroup 6 0x185418e81cf031e00bc13680ab1e8a0254331818f005e09b4075819302fe045c3d180a900f602cc01b407b8f4602a4168807b263a3d3c0c58f5e8167198c04a818f01e6008c0bf81170f460fcc062841f087e02dc0598f271d6a3e2c73e8f911ef6023c12a40b381661002054c0a91d5d073e0e78f448313062420040379e9e100428783f5006e0c1478385a51e35073e334866506d600943d186210c2a0c747a784010f4605fc08b818987ea3abc054803681670fd401b40a9860a3c3201bc0a9168100967648f45006e070401293210cd2198c33286670166062418f80ad047e0a447a781cf235e180498381f70cca199c33191af0c02185430e85831ebe3d4c61b942883ef0d147a0941f0bc230ca0e7c31f0cc63ccc7ad84e1144e09c477c4189a7320092059c025048202b2058c033074902b60068e4a806f3d143328669015a0db40129321001a199c01b8e551e723ba479383ab06a60c7c5e98bcd07e202c47c985b90bf22f3a058c04d264219a4333843f080a110411f8290806f009405686650cd20db405880370166062496a80e9264224c433392b3039e024c11f92ac839f0c7c0db93212522187430a823f0b060b340e786690cce0a547a08eef1de64da20c4c1b70cca19a41b6932112624a443338f1d1e5e3b7421680d706a608fc2fc85e3111a4cca059c037004a02b4332866906da02c4990866725aa08fc1488189046602ca0c4c421085a3e6a059c025264202b4332866906da00dc059831f0cc60624429886307ea21220c4c669004a4c84056866506da02c411f860d0c2a196c01b80b3063e06dc4989291031207dc11c83f90bce3d4a0c4c61d0c1a199c2b68189039f07dc2d28c348167199433385fd0cc63c747978edd1e520d4c2f284dd190500de01280ad0cca19a41b680b1036e4c8449892910cce00dc22184390bb217742ef80b3039e0c7c96a8239047e100414882cd068611040fbc1f708923b7c0668e6a8893035c0658e72888303a4945434388520fdca0d42cd80d23d2a0fbc0b90d921f1c35e81f71dea39cc0218275013907de77991c0839f3c7476e93011e4a035c0349362816710e42ec85dd08861994334836d2642073c04d8239080213849cf93591dda0c7c1a14037804a02b4332866906da199c202843f248a08e401b40b1a64200343318e451c8e0b3471f40ad804a00342208025001a02cc056802504824c8400686631cc639142d2831f26e502b6012800d08820094058843f0bba15d42ec85df07e64c849488663036e02b47938f8b03ee3dec152806908460f0c05c86c90d9a1f1c3db876b0eb6113c9a483b2815b06dc01280b1087e17742ba83f326424a44120800d1c8a02b472c8e53054a1084034837907864b2a058c025001a02c4220c2411c9902ce1208e54816300940588241016502c6012932107e609040068e45063e02c2012c0251d91103e21c85d88817014c8d542698bce4702012cf451e9e009426e8268815302a419c8b7887f30d149918a828463019c11843f18cc62f145e986651f2214042a08bc687573c9c79c86690cce4eda166c31f06a62f341668bc486870d4c5e682cd87ea2efa160c6cf017109fe210928c84d319a431086150cca0c541b4840084c709bc12fc04d0467037494541cf8cd2069a0c4c6650cce17dc7cd8e83082a477a059c00d0cd2398c8d98e611f2a391499481a6816319942a1800d0cc646cc7308e591c7e14bc60740a98cc62cec0c48b32806f02c420040259d9200dc12880a9163209fc77d80431e1e019c05986d71ebe3d94046935b012e09b40f38f6306f215f40128eb101f206d400a86970f921b2c3ac80b92556033c06586d31ed5009630a800d1c9a00dc04b826d005e009499486690c42098a0c5c233176a17042db8bb8815306dc04680b3006e025c13680250cc6188430e86150b1a062c18e80a9045e073c7898eb51f262a3c1828b9709ea2dc20e7d329012e09a4137826d0c2a18742c692b503ce09440e7825f1e1a0c1475b8e671d6610545f7857d0682356212fd32904a208cc1608e6f04be3c52119c66304662e5a160c57d1efe39ec12fc41516e617045bc4233975a0fd45b841cf811a3aec7cd940926863e2407c82328153188430a808d036e062c18e80b30c3a16340548f131d6a3e4c54783431f2102a601b809704d202cc04681b70c2a062c310831d039e02a412f41cf8c2a18742c68663039e3c6c7888f1909c215dc5cb41cf8c3e1854252866309ba2e5c5c6857927463e220c5c61501664acc95a8037012e09b4017802504d209bc994827f0cd218840e7822f0316098e18a814302da06a2117c0ef2575073e01b8097039e09b2059c037012e09b499486210c2a187c1f9822f087e02cc76b8ecf1d963b447608ed31cd2073c20a831d1d421294182849116d102ce01b822f087e0fcc04b826d04a2198c30a861f01663d947b38b191ed63d8c0e7841509c23ac425284911a4108be04b826d004a0b342ec40b3811a02cc1f98037012e09b4994825127ba4c040e7822f1e263ad47bd8f8b1cfa3e44154830501f2095624880cf255108be9ee86150c420c7495a808d26520fcc04b826d03ce09a4137827f045e03e412a84e104bf0b0c20042559f323e1c7818e8104670de40218415019e028400a93910d8108be33193951d6e399c20a8be71a76) (q (ReplayFast.packedGroup 6 0x992722d1d9013d1d0e02487429c871a6c08c46ed89da1aca039c0730dda1aca720c05f006938fe3238e3d8d0e47ba71dc5590c9a18a271cc4310aee0eba71bc41504ee0284718d2a3057537be081814a9bdb0b8c19882fa85130a246f0c0e12515376e8f487489b6f095c2dc91169b630d0490d4dab86e208bc2a24d2182460bea64ec21905f1325e3249204990b11cc2004c838b7219f2640c6850ced0e9e2d68600873b0e7400f83a6986f0dec1cf4c35a3de185c2204c338cbe0bc2192c339064930b611282fe9837193c2524c198c9e0c5a60bc68d05a217e260ac32904420c02609c68f0a79304607587b0981f1a2c33b4c05810a05f25f7c68b08ae15125f3c2db06760c225e7c62308820fc402f837d073d2f361948676978b0b8c17e4bb586520bea5cdc4fd242d2e5e0ea853e971b13f42004b238b7216aa590c1db06d5127e327813f093d2c6633a866f0bed2a5e04283ec952b1a341688370952715bc3b64a8f8f76195a541c5570aaa00d253cc8d50a8529ce32b8a39983e0d5a46ac1d9018922fe45f84fb11a928b611082f894570b741934a2783e209aa4c4c7bd0cad25e621b845d018925de048842d0d2d25d604980df018925068ec875892630de41e5892f875e241e352807691fb03b495d48eb807e034c1eb8076911b00fc1df83af0d4a01d2432c51708e60fca431c0bf0bb11df604e877d0395215631481f5006a1554115485388e614441f9484982fa050a3e7c0cf008a106c05047cb80b24a2a3e4c35f03c91f1e04782a526491efe19882f8815702ac8a047b780b20d96389839e86c70d941b186768f6b0a2494547b1a39a14f23d7c2e305f11ea621286968f4f015494547a58a6e07923d1c03907a2106c3d0c0750f374c5c04f479980da03123c9c5f50be619da3c6c2a725a11e2e19985af052d1c0e0f582610e0608323c4c53308951e1e1ba83ac8eff03ec0a5477da3b21bd23bbc71307451dce1188013075d1d9616e83208ec72e648fc83208ec3106c04f475b85e21c9c3a383548eaf14cc0e5428b851a0a2c33b4755826a4a0436a47518d2e498a3a7c697277d1d3608f821100691d0e24181188ddf04d437781868dd7034c13986ea8e8307d41154735a58601da397c56304191c7e1ba83ae8527010404e428f852619d4147471d8ed6112a38dc0df25151c66017810505f608aa389c37f06fa18a2388c1b90d2d1c2e39487248e0f1a148df47038d3e1c4a380c0ed08c11bfe18d81448df3016c09446eda3b2027218dc64f06290c4e189861b06351bae01c809c8dcf06e492b418f80c6063a0c1c08b03051b86033923a8dbf032c97046db809e04a236cc1b524f51b5e03492988da7109495246d188564aaa367c08b26311b3604593da80ef018c03b407380c601ca03cc06300f101d60318074830b02340c240a181160282130c08f04c1061e0468186876301a41d843af80d20eba04ec08b01390ff604883fc875b01a41d643b580d20ed21d9c069076508d60338234826b019409a413780ca04da1fdc09107f50ffe04883fe813f022c04f40a38116028a132c08f04c902e631580b88d971efc3da46c98f7e1cd235fc7bf0dcd1ad63e5871889df1edc27746a38f6e1df234fc7b70e011a6e3db86d88d2f1f1c9b544eb8f8e13aa34ac7c70ec51a4e3a7874c8cc31d3c3a0465f8e9e1cba32ec78d0eed196e3d787a08cb31ebc3c9456b8f9e15aa30ac7cf0f3518363a187988c131d0c3c545fd8e861dca2e7c7430ea917263c487a88afb1e9c3c345738f4e1dfa2b8c7a70df113b63e484ec8adf1f243a8456d8f921bfa2b5c7b10c11005635180148a1f1a7c00a44ef8d360052276c697002913ae349801489d318ac33044e78c56470a224c62b23891106316856c85fb18bc17e42ff8c5e0bfa204c0990811103604c840c847701bc11d426d812e09b2133c09704cd09ae04b826a8803198c27443f98cc613aa1fbc66309d90fce33184e6829301b40a4414b80da052a043c06b010d051e0368146828b01b40a243f18c5a15aa1d5c62d0ae50dbe316856e86cf18b42b842fb8c5e0bea180c62f06010be631782f8868b18ac32f43438cc613ba054c3ef01510b36322920484ff01bc8cb4255801a3972119c00d1ca907de0068e52839f01b40b59254831f14cc1ed9406831703ec0a1c06d028506263d7871a822f01b40b781428173191c32c40b78a6e471a05ac51d0a3e11cc27640b386de19bc1b340aba1ca0c1483a40a9804a188430a80b5015a00949328669034e039c9239279004900de3e386ea804b3d3c7a280ab004a06440c9809102fe188430a87a3062e045c33280370cd20da4054840107ee0fd4059932112623abc03281bb016e08fc7798ef91d2239dc02380cd030502de01b8f3281573d140128037015a02440bf86210c2a1e8c18b81170cca19a41b4840107ee02cc990823f126202ac4988f331dc606ec03280d706a64a0c91940ab81221e8c94980aa816700940bf86210c2a1e8c18b81170cca00dc3348369031102ae3d18ea31d563a940d880d706a648cc137827105c23aa2054c0910322064c3d1800d0cc6391c71d92e51c6e38e414f806503760104054809d0d7e1f24365827f0172396421591af1cc102a6006826f04e60b847224037801a00dc1208e4a80f702541174037804a1e8c04a86630c42) (ReplayFast.packedGroup 6 0xa8c05747e787be02e229ac0c3017a3c9c23140b980d602e48ed423380d6476a05ccf29046601b403585350a6e40047da90051fa605ec7848f3501721f9c26087e09ebf0e7c8064f5b8b5e19da7a9c32b05310e8e01380170c5a0e8a119c06b20360f1c81140a9818601bc0358027287202a41194f299ea63ca4789891700d623342608f5b1e7e0ef48084f5b87963d4e7948f13122e01ac79f88cd098240641eb917c9e9f1eec39391f69e970f741ef91849e8312a43f04f3f876e3cf60138017073d3cee2728ee49e6b055c24787e49e53148c7944f2b8d1a4692794cf351e263ca479583b700d63c0c8104f398aa6110279bc6230c2e128236fc08d0dbd3cd679483b707960f7c78191848b171c9c17a45878b16185c2c34f3387be0f2c8a64f2f876e3c0a794c3dd1e513cb6319867a9e533c4c7948f2b898e12ec46f4f29878601ac80c4f27804e005c2d683a09e4b4ec41fd4f238672485a790c37907f524be01192208027004c002892e9e3f16b41f84f1d86560b2c1b84f1b8d6249a41d649419282027a78cc5b10ced1d6e16d875a911b0dd44464f17a40a119278ac5d90b153c4e789806d093a01bc8ad914f20f243ac24783450c8a15ec4744f13818601b428f851d0c8e11cc2504f099e1201b40358f11a00a055c7da4f0f829e3ed2784c06b1fa53c1e783815502b64162783d05b02a241a2782c32d03c93c0e06180bd08c13bfe19d91ff1dfb0d5477dc6930fad3be639382f29deb01bc03682e306313bce0378ef18aa6162236bc6d704611cc60da81b70e613bbe1ba83bb07590aae0f482ab04613bb622587358e6a1dba775c04d01ba021a774c5a510cd3b9e05f85dc9dcb0deca1b44e389c64882771c4750bff0e0c314416b82d6051211ac2a3046917ee2fd866d0bfd1bbe0da80f9029e1bba76fc4fb17e13b7629e8e3723453b6e21e838308113b6676c84f509e6346a76ccd7b09f634da76bc4fb1a553b560bf83ef07f13b4e0bf83229da312e4098902d211210548434ecf8c9e18a2766c64923dd1e9e33a81a70f4e0692765c55307e130de22083f100be30da764c64f09353b162db854d0b4d3b0e1cc839b00693b0604281788267006c0994ebf86760d5a75ed0cf21ca16948764c338c8a481a3cbcc330f2d3aee04980970b62089414b4eb98126025c1618219051d20e610c830088d311a441c8e9310b13ade83890d9060a44aa41cc4f7109911a6749846910722a2e48c84f711c120e641c8e6b1d6e2a2c4674eb7907239ac27b84f1119520e641c88e509ee232241cc83909fa23e448dc099012a0fe2484c909205610448134909882a105c83f483990720cb4244868903fa03041a7851f06d6074c04b8095213e451c1a0831f0fd604c483748f9923623e42818908923713fc282891a90733a4c41c4eb183c20dc2234c4691d613ad6042817a9d670d046db4eb19d26233c45cc4fb11712a2e27988f88fc716b433b44699516026404a8e7709ee13c43f188cb234e39ac1fc83f70f72232427e846b0ef211a273bc093012a39da757c4c51d57045490946598cb21caa754c21d051d3a9e1958093012e0b2c7464ea5812602540d44e93865a024c04a8e929d47192c250483990722a2e27b88348ba317442e48a8a9d4313e44084e9f84ea09c48214e9b8f761c9c5cc4e99a06209cc8614e9781320d3c0124e9383b6069a45cc8b909ee22ba321c64323e53a362d782949d17095c19385a91d13196c39f4e879d0e211419c882a9d0f0cdc742c34111253a0e01c8931885224c273ec6391cf93a068f587d28d5b1ab41844e7d861239ee32b86ad8d5a1f1273cc24306e12f363178bcc9ce316e48524e6b81320254734c47307ed1d2601c8075262e1b320fec1fd0052050c0a5812b012602547358e711cf21d243378e689cf300a40a18093012a0d1c73bc32d03a6069a739c63905be0bcc38583088e931d2419681d306d539c604980950cea39a673481a68e93026401287490c5e48323a4c099004a39c43a4833310f639cc7a1867690f7024c04a81d5034d1d2673880991cee1d2443d84bd110a214c43f84f510ed1d2631c82df0126025c04a83371cde4424823830903821ccc36481a30e4e1d24086835505e609cc3f64e77813220d425e883910a620dc27a88309ce739cc25e887b066e20d2739c885066e20e2738c097012a4274885831f228939be31c82df066e1cc2735c02903fa052c735866f06660cb41a380970172210c4488807066e4424736c257126d39ae0498095249239a60e781a883fb00a40a58093012a39a40e781fd10d602e433781a683fb39a40e78093012a069c01481431cd2048c40588290c720b6c086812b065a0bcc42387250e5207f41844e698052050c4268093012a068c0ea84f710b1399e32392069ccb211c0fe88289cc7140442b41fd867621ba0fdc1fb03fa18a2730c3330489397607784649cb30244215869685030384140928a9cab18ec33e460586ae1d1c3a487270f7a1812729c051010d39362cf859b19f9392e2ca85990b2233d23e6c7cd0f7133762798cdc9c8f13ec6b14e3780da127269cc54b0ac928e627d8d3892ef28e48cc490788460f1448383b28e1f00e420a809e87ff13841fd42658542435a0c0c0431c6d002e21685a5054e033c20a809f0d7a1c3c34a83fd07fe002c00989770302)))) (q (q (ReplayFast.packedGroup 6 0x2b828fec4fb15d147e616883688cb3196417a51f388e63b228f5c55323b7193485b51d7840e41c68389198a39b0b6c9088656990f13dc64344858cae1eec3c887271a72121417a51c785a603128e2c2af0bf5470e10391b985b60bc22ffc3810bfd46ce79c91ab8b0e08f42fd51a7895612f46dc5197840e0bd28afc54d0b82169a8aac4570bed44d624082f4a21b10f406250f7858e0a4284fc2db213d430e21a853ca16f08e42c4455d8706157284fc579060d421e0bf8c84a10710d4204508188ae408a83fc64b0b0541e61f1805307d541d610e829091430124450507185b648423bfc77f093941be12982f305b62cda2c6c64b0b19162e2c58656a0cf166c2cf8ad0a0cb0b1c2fd4dad8a0636b2682c59b0b3a34124c4c6331311418e0c8854092ef0cdc4bb48a78092229a439c04910e5416e19d8976a05b00c400f8128a05711d401a5027a63e195a811c68b0a79400609f849c9fff18fc19d867c9faf08e42c34fd58c96126a7d7d1f90ec93eb632e87949f430e0c1bd83f09f3f12f42608cea9f37188c30b849a9f3310f42ec4f958aa63e4a7b4c2c31ed13e4e32285829f2316e42e08cfc9f1716e42e08d989f1312c42638cb88b17162c3dd4f8788ee18a26ddc5051b75306e23b814118353e0e28090f09eff14148a34c818c5632027bdc68b0a8508d611a817a85930b2414c4a2b945647e45cc47cd8f9a195a7a7cf4f23313de632d87d50cf93dde82f90650cf2418a7bac5bb1ca93dc62cc8df49edb0ce4939480d809220327b5c4bb097a33da7b4c21d0531226e024889a9ecf02140ba4f65897612f42538cd69ec712c44dc4b27963617045934f61897612f45694eed81aa3bb26d8c63f1b611df6065877c8e9b087c3a647c7836e1f1a0c7c0d5031d1c6607d871891df035c4774e999d3e3a6224fc473093d2f660688bd89ebf10dc28f490781aa241a793c0931e4d1f2607587c88143010c0504f0987963c22726c5911c991d8606787609bcf1a2c6f347a3819e1e8a369c0d90da51b4603486d08d9f00e43674a9388422a4a690c3311a411d5602087549e3b1a3478e4f5b867647fa3dac0e30f691b3606486cc9d770cbc75d4f4b824637b27a0c05704553cfe046808f14551dfe76481ce8daf18942c4423582921dfc0be401380261b5a0f6c1ed04693cd62cd85951845190632086370c7a38b2797c59d0b2e168470a4f299e5234042db8d069e5316ec2dc8cfa8fcf1f9c8ed4cff9b360e3c6ab4cf18b1e16742cd8cfe89c733dc7258cf080e700e403941098212138a793c06b01ba472a789c6290e263c0e2ad803495270ddc20883fa8fcb075446a8515028901ce0648072872b012c1e7856307291f7e21d84e50a391abe199868b1eb517b600f8ee305c604a22b7c1ef047512ce1e6841b008a033c211837509663bbc3ac92c90ade1dbc1c984bf089512ce1e6841b008a033c25684b307262a4c22540a9895a12cc25c8d88809302a4024806d0bda0f241df8f3f210117b6036806b076e3f041dd8f3d1f71030e357867a815302a41e58048815302a41e38048815302a408683b700da01ac2f680c302ea3cf43f0901107121f7a061c06b0092030c81083b91e7e4042061c3b7018602f402485ed08c201ac29b8e37204612440ea87e48bdb01ac02480a9076e02f40a6814f1fae3cfc80883b920423c0c0f285371c6e408c24885ec9e07076c781492fa2be45542d2910c922f06f4248813480933cfc02448f189b6061a477c27701390126784804891d313ec3ef48b1833e19da024c06b015222c402490188eab032c04f4049876e0124013801700d6120c7af404980d601b47dd8153021a23c43aa8fa700923f340c988e880930edc035806d1f76054c07a81b5026a1b749268119009223ba474c1750fc11d56035806d1f7603d44978fcd036a1d5447448f180da231c24e84fd0a223c4c46684c711bd22c603583b71162405c80c83cd11df3cf480648e980820462458c0a900d601b47dd88b111d23f540a7810d11d201ac036901902ea3d02474c06b00da3eec29b901b091a4062458c06b00da3eec80c848d095e12d478989168bdb231c1c488b0814309dc05045358a12182437243a38eea121a119c25722f102e631b8656815308cc1d183cb074601bc05483df21ed02a61d1806d01520f7c84140a981520e8c05c83df226902e605c83a31e5e003427e83b70bda05640aa90671f0242dc7948535236d17b614e83a301a602e40de8f2f09fa49449fc830307be00341db90671f0245a479485ed0cee14d629a8f088bdb1a3c1a643a39e5e02e403583a3203201b47e0849100de3f9472d825509fa3c9c7948e37076e0ef42bd901111d214d42c386770bda1a1c47843a3817213f47938f291c6e0edc79a8535078e0edc79a83a300da01ac0fb8fbb0cee1234343868b11dd3cd60358f33878e0f4c8064f298cde06742a04f2780d63ca2054c06b01523c9c794cfad078e3eba793c0a907960f7c83340a9817202a4119866f09fa0edc06180bd033a150423040a9815202e427e8e37076e030c05e806d00d608cc79990011f6a401472483bb0f263ffc2338535236e05ec79a8fd291e302e427e8e3700da01ac1e38fc1092223be47785a111e13c261eb83df22f908ce11987e787963d2a05cc0b907961f9a370c1ed0dc11f9e3f3914c815f) (q (ReplayFast.packedGroup 6 0x130425e8c42a5e334346d484bb1c1d2ec626084bd19dd18ee31d8bb098eb451489683532169276e19b8980939b4bc44ed85051399277e4ef84ff13b10ea663a83a8a6cb4504270909aa6c72f041a08b42967b0cec19c8b3c8d030ce4190926d0d0138f63198e3ca29f02fc0f241d183a203127d7d22103453dd65cc83391f5d322608284a098ff0ce47ba43a9988631fc6448c770a0a0ea48a7536180da4d5e1a58312937711ec20049878c6a373a261c21d052d12de9a489ba895312dc9ab84c30952276225bcd73139212dc6644985930a4d8426184a9130d26166318c3d096e261263dcc7b18e1274e4e98cd31acb07545f749cb9aca12ac6b284c5130d26a625584b909ea26a24ddc9bb095613144e55361930612b461f535799b212b44d35355874a0fa275ac1d5027e3ad24e9c9c3095613144e95353897227126b2cc63097226124ddc9bb097235924d0c9a126ad4c969aa9353098612b466b4dd19b4a28042568dd098f731ec256899094c7130426689b8928f00a49924945928a12ac2628946928b298c25c8944938735b425c89c294834d8426084ab14814d8653184b5147d334e9b084c10956334a9b0ccc3096a35b29aecc3d096a318a9acd359098212ac66553599aca12d465d49a1a6b2274c25489a0a6b737bc0ba5359898612b466953579ada270c25b8cc2a6ab35c44e384b7198d4d4e4d284a913ad4d465368a75095a252a9a4c14309414d1e31986371ba52ee6319863917714d162c8859b16354d0e0d5934181c61f2a99fc6871d9929ee27a8a7aa67b07542a24ad3964a1674569533b8a96169a99bc24d1ca6091a99ac5931c514cce22b83ea96d741c427984fb16d54cc60989076a4530704914447f8c6e11fa997cd7b09ea346a996d30905f14ca619d8354a6470e3c9914af389f62bca992c01902523a926bfc33b2649357e27d8d5e9a7734ec6bf53258b720ad477e4e3d8c7a18fc5c94d7d9df619f2689c6451c7928e651c84f31a2528e651c8d7ca6470e3465a531f82560c2a5bfc4cb137d2db65bf84fb16d94c7634682d506e14c6e27b84f916cd4c6632586291e07156478152bd8ab64af298ac20708fd47e6042824a9e27192c78947cd8c661f325d0c68d23f126265d089890fa54c3e25884bd14c54c2e26592428f2f1e5c69c53098422087c01a53078c9a08e4982c5590b11347e27b84f91a3d38ee23a8e3aa5fb4bf46c04a8f89ee345235ec08507d1196634a86bc890b18e4547447f890a11fc2408658a6070b4c22d85faa603131425589cca5fb13ec69e457d858215f428452fb840e2bea97bc2db022a0bca97ac17f034936ce28085031b654bce7ad91fb23714bc62808503139531d62808c74a27716e415a913a9ef33de4977c54b0b513d967b283f6a5db376c1794d1589f23452974cb81137e04c46b452e78b6619da972c491120d46868d086568993132466352e384420dba970c4750c514b7e9268758a5bb049c11482fea5b71c6c96bc05903514b5676183f0a59f16e47ff52cd87360dba6c5c61907ed351e6a38d8a9a8713ec6a14ad789ee13e456b4add95da13ec56e52cb9a8a13dc27c8d1c9a8b362427d8d44a58f10ec2044d0f89f2343a68cc4f91a314b162a9907ea57b08dc2c452b98b124ade11f83e8a56b154c1b752b38c9a1622958c5ad1e714abe2d683aa8e37069438d81a8a55b29342cc8a909a630074019839e9a2334c468852ab994a13e465e52a989fa48b2953c22307554a8e9518f88a54b12f426084c513354a8e25f84c319d94a7e6c584c719914a765d184bb16c54a6e16d8639060d3d8694d8c66961f3d845698b0f09762bda7b0d29d1ec2131c564529d959a1304576529b898e30f294ccb7f09822d6a7c4c9e7134a12ec4e34f658876147a257d2991eca3e242575299a53a4a6c94c529d9ace362425a8cbca53712ac2608ccca53333b42548dc0895f35c42578cc6a52f18cc31c863517654a562ab821306cd4a4e21d927ea52317642c1528f89f22b92946c5a1159d464628085c107ea4642944d28b03552b6e27c84f115b5146621f8518a49302ec0f29248a50f02fc28c5285834a06a406f81e4a507088c1b7524f8232493c0e5527f86f6102293ec63324253cb62dc8f2ca4f7490420452798cda47ba93bc1d706d931d62818c749dfb3bf433e52759ffe0cec77e440d86f61032679d2750b36168467952759c32167c681527182861292933c4f9196136b62808daca4c70cec5d052618482161a92ec5050a02370292dc2db242549661ec83d3078e45ea6dcc5051b71495e2ab8213088149562d68ecaa4a3192c31446598cb234e2923c2370ab607fa922c435087a17ea921c33b2332416c3dc8529233a47fa920c5ad1f4148f62e0915f247a3952917c5ad245d48ee27a8c4e9af335e427a8d169aff35fc27a8d1e9aef35dc27a8d14a46f0cec3ad4d758bf6161c12083ea9a2713d468e4d119a2213d42788d129a23344427c8d74a46b13d456b5233a2be48f491645c98b921d7a69ac4f309f634d2918c4f314a548ae279922a9a7713cc27d8d3aa45f3e84206460583821812916c5c10c7619ea547c2db0f662a3a915c4fb15b52c1627984f7160934c627984fb09ee34c26a3c4fb1a8d29de50f8a7702622532913c60b0c1e160a90fc4570bf5486e281867aa42313ec56f520d89f6) (ReplayFast.packedGroup 6 0xd9679e85ef23ca0b4416985570f9625744ad86691bbe256c16982d10d1616b4316807b06961f9422086250c2e0d9400c87b08fcb4794111823d073e0c4c01681450fca4a724adc2d305a247944ad46a783460254353495b9496257c1cf802d12b5257e0ea801900ba068c353922092bb1a2c2d6862d0cee187461b8c7a8aaf0b4c3e585ef0d1647942d6855704460e7c016802712b6377c03d87b191aa11543d8407b8a8a150403d81a292b71a2c0ea854512f215024a6c1a31e0e05fc4ad895f130227fc4a68a2b12b9257e90187bb0f8a2a743498355265222ae19c895e8aaf16b43168f390882187431286170aae0d9411d805304951a9e06284550a263dea2f7d1e50b5a2f3c35391eb0bde4e7c3378a75017e3b9c2fd93410e0222ac37c81a7244240fc5e8864f027e128253ac5ad0d4e47ac2f7862d1d062f3c3e588ab0402084c1368a75095e0ea253acec92546283665185fa87532f44862903f22b64ab453a8a0d075122ae2d691eb273e199431684410c4a185c1b28053049d17be35391eb05a61f2c92582d305a216b45e785ef0ace090c11e8c37002612bc764864f09424b8409f866f03ca1be2009d14d2216412c802915321d210a41e5857b01920a8c00945ef85a60b448f285ad179e18b4220861d0c4a185c1b28019002e014c02e85ef029a323409f834b183117be45585ef0bba3b6c97083f31f5d22ae0628faf229e490486446a7a3ca16b45e7862d11563a0c1a493130402088c2b3821311420e7c61b82ed005a009431486310d4e44b47898bd1207e3442353cb0f18962ec435392f30e1613f40959394a25b16b445593130ace30dc5e7862d1d060d2401291e504260bb4314865104d6177c688903f093244b48a9914d2216451483b809100d210a415281bb22ae031c77391c10bf6038c8625157a25a1f2c95190c52096455c06791c0a62718b42d68f390882187431286170aae0d94029823b04913a0e196868d26e618040eb80e3262522ae8f285ad0c5a0abc16882d30f964da410082230ace084c121823d11560e7c61b82ed015a00b438993ad0aea161c2f8904b22a645348029157019e3a0a9d6c8a10ca234449d5c86501894da616985ad179e18b479c84410c3a189430b836500a64da476d85ef25c20fcc68853699a2243242fa92ab8fce32ae95584f709f632aa864d2e10bee0fcc21a8460991b12bc8259369221609d486448ab961e312c5d892370d4d22864068873114e0124455882d11420cec97982db20e214b417846a78d4e323292ec557042a110237cc1ab034e03f437c51a1a29e1c048d04fafa29e3eba6efc05d025136d692e8db51bbd4ea6735938900694b8695185f7194710fc2ee4bbb9776328a4c3c68b03aa4c4a320c64f25c108a63208986842f08a410b5245866206ac0d3811f24890c9612b8324a74f01740cc839f06fa0fda13cc25704f14e96288923b032a15029aed35d0956130461f523b8a223212787c4f324753c1e7838fd31e1e3eaa9d1c3f5247928a655884fb155d283e1388354941b480c3dc919d0f761c9c51483391732485c5078501141928a651284f914514e6e1388764a48b025401a52418cde06aa882c5ad088101860908060a18b442c896827320953a6677385fa9a8f3a64880903b04ee42ea68fcd1f1a8d42fe04c939aa08b48bc92092c7207f16b45e783f3248a49ea819d033220a411413a90c4a06740cc1388277207d40ce8198273217d284e19d833914252ca619c8322955739a47af83f8953b1cec3938aab261a2e6454e4aab955641c45944c4f89ee13e462753a18c3216224ddc18d13753b3e2398ecea6274c4c33b539fa6e63b9c2fc4761808a1d829cec1030285256e4bf89fd12b6252c515c25714554c4e98981a6a7370dec01a539981ea04d294cd43900490e061c0943696b7051418c46a7a532131c5ad42f18d4e0bc231dc67f23fe18ea9bdc62307ed137e39d87b309be0c8a10bc331042d2a669bd8a98987318fc5f34bbb98720cdc5dd5395893a12ba9c9c33906ad4e467a582e30dfd4e3e1718ece8dff1bfc1894b47968e14045a4538b877a40629c4c47b031a4e1c96383f6a70f0fcc2008409031a473a385d1b90e162f9a5adcb5916b612f45b153738c024dcc2fc46ad8c661ab49014b5384ae3dd210bc21726e24e1a59ecb3d16a54e1e08f82fa96570ce45955385807601d29c1c6150b51327e5e98257193d2ede19b8257176d21264248172a70331c419c8c00a6ff0c649bec1070c514dee719825718713e1e3278f86a6ef110431282f8a55b4ab454c5375888218942aa855705fe29fe08f803494eb29d42818a7ea6e30b941738034a6c30ba49b84a4b80de4d8225dca4b14fe12ec5364175827605d29b9c43908c14dc61758034a54710dc23051a18bba17ea4cdc99b132e132c65e499b898a12f44cd4f898c6646825e8c51f087e10dc2fd40c38c66030a5a9cbd106822d4a6dac5031b69362627e83f289934a8c7c484c91b114bc61a5831498f70d2c0124b4f969e17045a649cb939631ea599c67d166619ea94fd22103512ec69788bb1253d2cce7ff8339166a1404599536f8c9e48629b6cc0317322be29b5c13f06254da6802807320954d9e0918300a53b3b243278f618c4e0c52598c33906762cc2646d29d1711312e7b08c4b18e212ec6464f619ec2))) (q (ReplayFast.packedGroup 6 0x36242c2822d145228926c4c5b51ffe29820b4ca17149e151c3118d891f5e46643dd87c30dd2401452884a107d20f8c0958071010a115c4a18a55038e05a2802c63908da1ecc16f8a249b1340143128a4f1f5e3622802d005149d40fe3258a5114c2498c7ad8a5509fa4202802c6391f5e46643dc87291b12186c5128a29045a16226c4cd8900ba0bf26c4c3a506f60df46c44faf897a131452a8d65128536268cc87b9233a13cc5298a611b123d6a7c3c7f50ff208842a9836f2562110452e86750b4228f41cd839926e20be279ec13d094128b679e8a5f0c9247bc33787af2416016c9028a5d05c61fd43fc8a2d14ae163c52c930704724c2438c83189e7b0b8c7c38f3d14b13e1e17187f50ff2193411c831506323da49838f87043e4c2419887189f0f478c1a54f698442154c17c867508813cf63fa87f90b2216642ca8a57147a297411085ad05fa11041d592571d8603f45278ef324613c3e22b83ec9e0f13c452a4ef38c4610041fb8383258d3b164a293508f0714240c3926f0f051f563e887d50f3a1aa47628edb882617a2769c3290f5d3a661948e8384421eba39bc2d10d1a4ac439b4e8184fe091a102c20517311da602f90be8e2b18fc385442d8c7e3a048ff426191fa126a09cc42900d202440da932723b2028a005c0db027100162d282a1085a10540058273000e00141fe82610e2a1da2669c063271932762178eee991b108c2478eee98f703a403592ba98cb10a41bc83ac8f430f5420b87a098a714b40d98bd886bb0d841ae867696332c643a34c37a1d20c148a24c1984560922607c63724292f468fd8252971f45342bd90e896d70b7c7694b198e762a7616e832294eb03440e492d300e922b645b84f709f222b2525c06f00da189430b83188ad70b742b54a2b8dda01da514c2df066e0c1a466c5af0d1a0b2c2fc48b7916e13ec46649ff83f609b24d4c32b1ed123be02088ee93430cc49b3498786522a524c2c5ad254d260619892dc81430334050429381960a4a4afc5b124b905ae07d816a8e6306b439846e7811a1b9a4aec3d1007e01d24adc051240125361399046925f013c04348b5865e3272453c3f124ae3b0a1cfc05d073d228607692fe90e74bb49c948558bba17da416c2eb05d219347798553260e3b0c941936085934184802815120ed029605282c8901b016402e81a2802716b4009833104424dda3f2c5c122b91ede04a809907ed1ec6784938b20211be60a083188aaf4d847c344db812a026405a891a896f04ec18c40138b5a18b40098333043a0b1c1d584410532187431286170f6d12a619681db15290ea67878c5309f631921b2c2570ec9065627984fb116906161d584410aaa0e7a085c6250c2e0c5a03dc8c509ea2412009c5ad06ca4954009810b0b5a0d94953925500260ea43168bcf252a0eac1f88555030a187403d939f0cde12a40ca84af027e3cda254d1a10df10ea694582451d3106562d6836524aa004c9cf866f0c5a2f3c94a92a707560fc42aa81850c3a01ec82286170c4a08041358a4b032a046c8e78035012a024c0d380b50efe0ea20caca4b0cde3a9442a813b06960c5a0c2c61d00f608042ab810b8d1617e430084550bb901ee196868d181e4e7a009c5ad06ca0fc430b862507560b4411e92f111420b4415785ad06ca0fc42aa861d0756080492a92a7252a2f3c31685570d16303c009807b021a04a407d819d2712150427e8f3713424c944c284a9252e4d6477f87e5135217045c7407b802616b41b283f10c3a18b45e79295254e49541d582010aaa0abc1688557181e1a2c45082d32516185c312826b00f607040ca81850292268499289850952042c1ad91cf0e8e49ec2ee83f70f62148425b84db125d06160c28537093506163458b19129a14f203dc2af0346150403d817f273a13f44068873114e01244168f371dfe256a009c5ad06ca0fc430e862d179e4a5495383ab0402155415782d10aae303c45082d3251608f4121826b030a04a49c4922f0025253628a85dc830b0d244a6819522964014885904b228a418484e80c900720f5c03b831f01ee06dc0c2926f0d6525360d1939d129922862d68365075608f416883f10c2e189497885ad06ca4a9c1d5824305a20fc42aa8201252a49545e785570d1607542f7811b239e17742fb817b0a8201b40fe822e8bdf07540be4557914234449c493872752473c28f43658b5a17bc34583650bf2180422a855723d617724adccd31482256c5158c0292b713042558cd88f631cec393935d19a629041928a29226a2ff42cc8bd68aaf17bc34585ad06ca18049a084550bf241148f28bcf0c5a155c6ef840b0cd20d24012824d049e07bc2b382ed0bba16062c086288cd30cb40ed81aa8aaf17bc34585ad06ca18049a0845d08aa17e42da904523ca2f3c316898703aa19a42ab854109fa1ec4086805d274e0e7c019855505da110431482010c6234ec3f2864b0cf61f4439382f5147248ac578859915911f9633d87d10e4e0bd451c922b246a4d623d8c1d51e7a068c04a80c48aaf18b42d685ef0d160d943009341130e07542fc85b5208a155c9d38d3b0a8213f40618a388d4f13f42a045578b5a17bc34583650c024d0422e84550bf23cf40ea81a302fe18b42d68987065a16d42ee86a71e72080469d8a3924063e243dd8a9d06760ce45148b6b165d) (q (ReplayFast.packedGroup 6 0x19cc75281d10ce63a940d589e90189343e3158d0f090235c2687c4810c5a35a42cd859f1ade32e446488c71822343c6b34c118cd619c460845f7a06e17da608c4571bce30445f7522f898a273a907c62b0c5e27dc08a8b1c93d3038c06e83ea93bf19ac22c81df0a8927364e689df13d1473616e832784ae0c9a8d8c5b1044a3ce28d0d30113793d4e10e85b11ea543d610e90db8b6211022abc557006940de21f943a870311cc1c048b18c5a22c42d887ca800b43d487c90db000a40da8c1c03919a53eee0318fbaa2b70a9c151829b21b93eee03280691f75455e29781cca2a7018c069829b0581453e33a81a6a29b03d40d7924ea2970d0416f8320a26b10fc2ec40fd81fa0404200512d812e228287dd13f0af6437a6e6cdcd13ee12b46cd4f618c323d825e5cc9b17960d045a650f3819201da864c1b101b24e5a3a2d179066e1d12862c239048d430e77d8ebea13b4274879857721f542762bd8579230529065208806a103248c40382071049412e1948370a07f00f403a4f119e2205840aa90769f5f49bc0c34f3b81f204d278fc0f9030d3be619681a683f707ec1354ecb88763cea6c4d01b09c24052530c43b1dc90ae6139829b0571294e1bc8429075d294601c8074949f041c0a54a33886a49fa512c3ef07e50c8e16f8322930b173c36349438c920d123abc0d90ead20b608181448ff303940f24789825a1e0a2e6c3c10f1117262e485cc8fef16b460b47f580ca019c18547f386560b0c1b4866d05211aae33a86008c0b03ec0a34471822a3be21adc51321860fca0b4c13f02f502b63fa87f9207e297c1ad8a5d0b3616842ca8a57147a29643168553015a3b2c1b786670426088c0b48a1704721934983882d26fe00d20b4d03f14be0d6c52e859b14ae165452c80ad0aa60dbc1008d8902d241c450440ada07e297c1ad8a5d0b36295c2ca8a590aa6168451e8d89015a294431b816914120e1c1cd8a4f08e2285c3558943010a13dc52a81d505b641c49098201021a110433a935b0e3511c681f8a5f06b629742cd8a570b2a47ac52c435b9b1240fc52f80ad14a218dc0b48a0906b628f42cf859914ae294c52c435ba07e297c0568a510c0a250c2388a3323361f143498f8714aa1fcc157835b03822fba3f9cf8714aa115c238903f14be28cc6c485fb0b6a29847c48339144911c60b48a09207e297c7d78d89015a29442388a570b5a0eac10080b90f761c9c4c2447185a205a4504903f14be18144a180ad14a2164452c919b0f761c9c2388a1704723c7c1234471a07e297c2c881691412412c10482030ac202b4528813102d2282416d903f14be362431b87f70fe6466c73e87b90e520c2c15482310e0a1214237847109d9412e0b48a091b1240fc8388a5e8c0b362481f8a5f02d228243fa87f9010a181451982d1049a093c100904b14ae164452c823920e2285a302cd89015a294481f8a5f1f5e02147878a550172181450b87b9233a498c53046059b1205a450480ad14a240fc52f8faf010a02e43dd87270c6e1fd43fc860514ae164452c823904963c7e100898597322892302c0850b5a3c7c4c292570756189430b8555006a080409d858b062e043419a860502e5412e2d682d10d1a1804229920e9f5f40fc52f8a4f070e36240568a5102d22824355894309ee359452a46ab88da045424386ab01713cf623684850ac241c2783c1d3065a2a526c4c0ad14a240fc6c48a5e815b40fc52f80ad0c9629642cc8595147a29745278faf207e297c056864b14b2164452b86170b2a29742d684410402193c50b863102d2473450440ada07e297c0568a3d1e0e13045274f07815a05a4504903f14be28f42d08a5d0b3e295c2cc8a5914c218cc529d2b1040247348f58a16815b40fc52f8a5314ba165452c859b14ae154c2c480ad256e0dba056c0ad0cce40fc52f8a5314ba165452c859b14ae154c95e862d0fea1fe47618477191102b681f8a5f14a629742ca8a590b36295c2a985890c5a1fd43fc88a7088211dc11f80ad191332243144b8f88421132529d03f14be294c52c859114ae16b492b87f50ff23c1c4a18a4f207e297c262903f14be164452b85ad09ee2e3c52a4f07810a0fa476184771e792e3e22b8de707d609045c74a538fea1fe452985d3018a296e22d808307d5294e52d862309364c0c3fa87f9018a145428b8f0714a5296e8258a57207e297c0b48a090b0616242da822d0472298452d8a170c66152c16d8a4f1f5e030c32b848509fa1ee423584a50e524c7a830c05f0455412e81f8a5f02d228242a992b10b12080411c8a4f142e3ebc83850458ba6161281fd1bf0d0e3e1c52a4f138c8e0d120b4c16914be28b452b8f130d0a29742c784e714b13e1e27b8a4e9e2705a48df8a5e945b088451682f90cea19bc61a4a2d8c3618948f7866d088105a63fa87f902d229642c885990b2a295c51e8a5d0b5a46c492b839b07323b0c52784f32712294a0b4ca2d142e3e1c52b859b0b3e297451e8169200a28cc530821f207e18bc3fa87f9067641144a18085015a4ccc52a898914a241fc1f48f370c46189409e8f12931312c44c45045a616295422b91aaa07f16d4530833b1f123ebc527416982d228cc802c3290f7b0d3c5d04169942e05a43258a51207e1f4c3de91991b1312ac5274169942e18e40b48a4f1f5e46643dc919d0e52) (ReplayFast.packedGroup 6 0xca44c387af2416070411f810d02e21fa446281f7125a19342c383190b6a04ac97781630d7e1e7a1d0c099012e44742bd90d483ef248c0168019012e23841d2838f223215ec86841ed8ebe07b40608099012e07dc496893310c248241a588890672402464b85db0742249a0fbc75f03da07dc2bb87670b26163c47c88a9127639969998a8a91f3482464b834b0182176c49e888f10d20ce480547678182248c492885f24120d2c44383392016325c2ed475f83da07dc386857b124e0d3c182470d805608ec04b80951fb23f141a78fdd08d20ed618f8e64860b07f4015823b0182025c2ee830507420ed42bd883f12660d0443043b59fb216947f443a19fda16948054305805608ec04c90091f7a3f8c84e8305107d07b647c81ed0c9a0d3a0f6c1ed07420ebe0608f1483db0ebc1da81ed025623e40fb870d0c4612941a78c970132025448288f30922407c26e8fd08e1b16241d0c3a111f10ebe47c8099012a0fdc30c86230b120e8611c834e83db15d40fb8099012600b400c81ed07423e8c7de83b509ae0ebc1d28fb8875f0de421483bd082e3c941d743a191f20e8473583b59dd2238449181f7005a00641d288c507d20e3c45483c720210e860608099005202540a58521061e4dec95941ed91f2026404b809503da3f1c7f88fb31fea13841d041ed9e2e07b404c900283db23e41d081f7018200a40f683f5076a052c326830f0b0e17649028936876b1d7c1d0c34f0182026404a864d061e161c95985d90c460d0c902890483db07dc1bc842911f215d401483a10e1a0fec3b392c925d60ed41d78489077a052c181830f03da3f7a386c379085215d401480950ebe052c7df870d26560ebc1de8fcb09c2404a3afc379085215d404a84890ebe0ed21d0c1f706f210a447c8575012a3ec41d083b7075e1d7e3af923f1f7e0d3a1d0c02d00320e827dfc303061e07b47e284e11fcd3ec61bc842900520fec3b392c925d60ed41d78489078e052c181830f03da3f9278bc57503ee026404a8fb11f863ef4270842f06f23c5c1fd876725920ed42458fc09e2f3f0c04c8fbd012a3ec427080931f4610547df8f171236241278bc645018202ec6898f1691f323e480a4fafa6564322774c0c10a3a38fc29048f9a03623e2368c1b501f213843688faf0eb123e632280c1005a4a6404c8093012e02548f792070cda19bc34386850bb202d47c9858707f207f431184a5203a08f414a88f91fda402c7fc85e3100923e691888f910de224c5dbcbb7101123e604c809526ee23e480f8fd1204a0c7c7745377966221f2918c0971fd5407605d8093012e093c14b82d6a037191448c5015927e40543268918a02b210c7d3846911213e9e19d8ffc923308e42c4862506292016402893504ae21a20fbcfa703ee02547e680971fde24644359015200f0c7c80350159d260d2a0fbc0951f9a025c7f78099202a07dc060864520393e9e9bb938701263e9c04c90151b12403420b88c49b1300b49184919927e07dc0608099012a246405a80951f9a026480d8d890a062414479847306854e1e04a8fcd012e3fbc04c901503ee03049c3901da3de1a1c34285d9016a0fe480e8d890b4a24029c3c0c1005619242ee823b1fc340742bc8fe0a6ef03044968933068a13a432389110a3e23b4281901aa6e7025c7f78099202a40742d289371f2a249a9b4c03300620bb29b3c219134132062d78c80a6bb2abc5f9907116594d6e1978219052135f619c8d7d2725394e0728e52a16f183c30590b6a6b319ac3388600a6a318b431792bba68a2c442ca8b12826f03d409b407980f21a963528c6481c7038c21a84629dbb4aec0ec8edca617076c2a04edd8cd63b7406252dd87924d42927d1bb18c925060678c65082a250291ac1bb2731257606a895ca41f12042684d0f882a3bb2587c62d073912ee317862b161e18b425d82071b263dac6fd49e993d24b746878cab0c5a13042cf84c71b01343e91a8d0f13d2483c927860b0c22128424d813f03fa25e49ac52359a1e27a496e920f021a182c3398611246a4c2c4cd93590942126c2888537247206929acd24f0cd619c429e85450c021454a1d530b8c5a130498552dd8c5a4b749aac3c707a64d42727c39d1c9d4d461ce8f6ea5bb18ac2408cc6a41f4b74240862d0c56483a96ec62d09024b742cf85a11b214c9e26289a30b362672985c4cd0b3e26fa96ec62d256f32fc2cd8cc4a41f364c6d2859d198d27a6687924f0c5a18ac31789e9256e48d45bf930b263e4b74907531f8c5a18ac970530ba49e4adc91a8b7f0c5630449654edd8a2a3b7295dd24f0cd6468c2a24b7f8c5a2dfc262930b18224aec4f593138b2a27b2985c4c5097a278c2c889e096ff18b493d8c11260216445bf8d80a603360c26589c0a5bb4b7458a858f1649278e25e84c513c54aee93d859b0b224aea976c4bd098a2792970cd931b4a163c6cd52dd8c5a18ac90781151402163c4f752bb898a27d295bd24f0c5a183c30586110b061624250849b047210fc0a181fd003600c4062808326a94ab627c8d16a52b074c0be4d159a2a360293dc62d24f64a0e2ca859b1b1949ee31692639b2216446cc525d8c16184424d843707d527a64f48d0ea46b043491a49e9810a493c086860b0c22126c1f5843713d1493e305861100da128291ac6731d4948c600c83a493d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c4270883684b7218441f83390eb509660b1834b128621bc03180990126022404b81fd108a0cdc8a0913f20e6442482383cb08520de40da80f9019200e4515825919a507b631f825303021c940aa872917cd060616e887282c7482423440ab8c8a48141d74005852a096c05581630182026404a830524123b343d68c970d0e02d41fc86bf0686025404c83f900ce030405d8465069600142eb8093012e07b4368831f0aee0ab47f7911f220640f488e823f0bc2033c0c090bc863f02640498089012e02548839097208244848919125053e06dc066806908520f0c2f384150e9d07b604a809907f22014033831f0b7607b218fc86f04ae24e20f6c093012a09a40f6902f04e64262134c85704ae24020f6c34b013207b4423886710de2164280913a83db0c7c26e916e80cf1ffc27887fc800b025404c83f90182175c05d80930112025c23286bf213a0b048ad800503da019c034857b0852424c81c90ff21fa033413981b904d1019e0498089012a43e485390552316461c03380cd04e606e42158268800b025c1608099213a024c04a85790aee001484842c1858215e42bb90d2860b058c14a834304b6030449b892d100e0c14261c86b04ae177426146d1812e3fb411f870a898721ac4488097127e0d2c2e08339222d0c160b182950686201c49b809710d6095c7f58163052a0d0c403893710d6095c12d892d0182024c04b8305047e130c2eb893b0b6e441c82082772181130e2d68736860b058c14a8343100e24dc435825704b6030418283f58bba1fda182c25b125a24dc06080970bae24ec2db82c18582448214ac25b0156030404b829524120b441618937125a21ac2eb893b100e095c2db8ff722420904160c57b21ad0a56182816301560b0412d82cd058e201c4968937012e08f412183a105290c160b180ab0582096c16682c7100e24dc2d6892d0882188c3db8905118a0fd418283a184ae21aa182c099012e3fc412083a0859b02ec049809705ae16c410e8333052d0b0605d8093012e3b3464b866d0cde130c16b425b815647ac0b140ab82c60304055825b0582090c12092b105990b0623482c0859b17642c342c1868e0b3442188911f4e24fa14acfef0af63f6212dc34f02c602ac12d80c10bba0a54182937284b7024c04b82c10b6226a487a821d0c2e0a5c33791ef04b50b0612180bb08d20b5c2d684410c2e481412dc347005608ec421889110d624b419b90fa827318941b740ab869e058c04c80930112025c04a846901561c343ec8843126e22440fe886b0da20cdc7e48fed1f4a40247fc8fb704b6095c0668429036a03e409c82c107ea1bc40c3470d82c602ac234870d059a0a54444470d82c602ac06082cd0bba0a5438686850b5a17e214ac0c10bba00ac11d82951fc11c3606085dd125624cc41f89270b720cec80542cd81823e5416685d8860b0c1414a89268da3025c04a8fef200e3f3214ac57b0e1902ae3c587f111e60a540fe8099012e02543b3833911822104516870b047e1b448f780ab10421d7c12b881709ba4252368c2010da23db2385c093012e351a368c63f06720264100823f25e61c2c89f914121f61b42420c0971082095c88448c18fe223cc14a876706720d0c460875f23dd230604c80951dd21ff49b291468ecf21143b3834310111d9e19b89390126025c12b91792076440439e827723d242ec8dc8221104d0a5674b80c10132024c04b802b012a19b433786870d0a0a5405a85d907f23e5411d8767108a24f44048939066e0ad4460476786721d9c47c87ff10023e0c3fe4767812e20144958767126923e619c8097056a36dc89889130a022402479c7f11d2e030404c8093012e025443388f30cda19bc3438685052a02d442c886f0bb221a43f783f91cc644ea479c7f1105200ac8f7886f0c8a0cec11d90fb10c11fc6234884708d2222c41583430fe2095c43b8e850132024c04b903b11c31064889478b926e210c04b802b08d222441a188070f1608ec11f92b112760ad443583371183095c880478b8686201c2348891126e210c04b88c1125a154c2c3858903fa21ac2da864b05be0cdc12b893f11e6444483684910d010d0e04980971d5107b686e857b226d058e01581ed02c60d0c421878b125a08ec1a784691183224487d833710d51e2e1a1878b124522ee15a912a8f170d3c04b8843012611a4448893f06761e2c120823f051e351c403478b8c7e0cec49b854b0b0e16d44358fff05be1f4439d879d0f660c8c99d84dd08d61edc48246d78c361b5a1a1c70706851d7e04c80951b150d0e04c8095068a18641a183f71dd10d0e1a280990c3202541a1864509d217543af41f7816a0fe43af416382c6325c32480c10132025476686650d0e176405a83f903ee1d7e35f875f1176163c460475f81321d7c49e8915126a4644481475f8b1e243c27888fa8d7f244427888fe82c7248c0b1893b0b1e24b432681f784720eba0b1c1ed127e030404b893702c607dc43583390d7e0b8c45a880704ae1d7c11c892d0bba1d9e2e091168ebf00a49c846bf812e21ac049801900561afc11582430b5e0ccc14a46bf8126025c3c58097100e420412b90ba83ef0d441a54163926e24fc0608019012e00ac44882d11d4e21ac403825702c6420411590c5125a17742e090c082c722444358ea7100e095c0f6892305c6) (ReplayFast.packedGroup 6 0x40ca0f6c093012a069c19980050ca6195415289d317de29040f6859f098223420f6c80f11464c5444f40ab8032024c04a809907ee188c2358e69229e04340168387074a0e7c220820101562fbc15240ab81120bd4396865d090e232431b858a8113204c27d8810801b008400283f10112197c05580851e1e0a94006825303ee13e442c40ab800a02ac451859912390226002825d0c6e1f5c0f680890cfd096e12d8295852a22e446784f9115d0a9615284ab097a2392152c8c90962233a14ac1d5004109e646b8f2d11c509a6255881484bb0014473859111d9096e0498095034507f68cc91f122f1022600280890b22217c19c88868113218419c88888043022404980950042068a0fbc84b181e22ca0f6c005126616444924089811206560ca88cb09ea22ba055c0050b3e16444524089800a019c0ed891b0a6e13f473581c1011202ac449886f108a1fac47b81311cdd02ae01481450132024c05580b510fa1f747688876816b430c7ad40ab906213ec41a408980ce076c1a5809501320fdc3138619005239ac0a2831680430084049802d005200640159245025101ee0108093005a0064015924480cf198c06084da801b3a8440c400580f602240338005001a02ac545807b000a0034033808901560b8c05a816384421efa05ac067125a001403889230b1e164c12d893a8157030404c8095145a3b3464b86870bb607da044c067005608ec23483470112211c430886f060a43ea044c07b08d2019c00280710112224405588888113019c03d800500e20d4404480ab00f60d44033802b0476001403880bb04960934110821912460b5c2c98e65115102ae1a3802b0476030405d8099012e0254125824d1d0e086415282d70d0a47bc323875f0a42177484e82c121e2138413487fc811301ec1a8834700ce00ac11d800500e220fc19b824b03da08644008257124d019e03d8005001a01c40608099012a15d404481630c8a02ac8f78239069a19b433786870d0a07f405a901d0bb24a441fc8219047a188c252806710ce24e4445880311f224d2033c067108e2144437885910d21fbc281913a80cf0d3474381ed04ae019a0f6c093012e0972044c57500f600140388093012e21ac044884303da096445a8469100e0d3c4488337126e095c12ed03b0072032404c8097222624c488842598c3618942c141ed800a01c403d8089108621ac2ba82ef0132024c04b81ed04de3ae410c8ebb11220d1c1478923066e0b1c49d8937118a167413c825904ba238213cc923012640c46c48563209d0966064803921e61acc2b6820b219624c486641ed908621ac2348807112216d449b893f04ae452c9368ffe811321ac1718239116a161c959824d0496201c2da8547055e080449b827904ae4e0c38b407b800a01c4060808903da01ec4488295059a08e412c934f0b0d0b360028089052a01ec44880710182006401582cd05a2093c1fa822a859b0014044892d052a201c04b886b01820264049893b126e175c2db82572246410420c88c4852b07b4002808900f62244038809305863a9c7a9824d1276248c11c858f125901ee03d82cd058e0ccc14a42cd83da00140448825100e0b3432682391de224dc840893f16a621aa166c0050112201c0028089125a24dc1a880c1098501ee1a881ed000a022403880c10176025c49d807b100e0b5c15a8259125a24dc2eb85b70742441a12cc0190056193411c8ef1183101ee002808912760d440f682591246163c49682392566188c3db807a84b30b341a141ed800a022412c8891108621ac19b8347063e24ec0f6814d104a030405d809306ca0ebc15a85e7100e01cc828833310f611921d7c093012e44043ad90431d3e01ca1b2c0bb05ae0ccc43d92ca863f0014044825911220c7c4358843058e201c73682af0e890c7e0028089063e0964421889110d60d1c1998337104a201c3858201237224dc39282571f1a45e218fc005011209644488843104a0a54403886b068e0cdc385820123721c9449b8f8d06c90a5604980971d19096e99988a884b339dc0f6c0050112210c3f48029028611a444881ed10d60d1c19b90b302aa41ca0f6c891104a210c3f4802902860d1c0f6819d10d60cdc839815182a2417a0f6cea510d604340f6893e81130a5412c8163012a0d340448847112620ac1a0909a8113139c0b18295069a096403880c1012e00ac04a823b049a092c157820104b6022416385dd05820a941828bb710dd0c1619c833b10510a96850857b211d022614a816300e200ac11d824d055e092c100825b069a096406085db011221a449e8f6d1045096e40f825b12650a5612c8163001a01c40608099012a19247668c9706962464336866f0d0e176480e80b507f20a54152808910c224cc49383391ce10a9604a890310d224f448a85010672428a044c58f0b2e0224413886f1272249416e854d0b6e08747458808811302640498089012e02542dd9097214a429c81790a9054a0cfc21480c923050a5604a8893111e2224442887f0b761404856425982c609644a18893108e0d2c060882b068a0d04323875f0a4221f47bf887e84b3058c1a580c104b20a544058339068a191c3af8521102a3dfc40b429584b201c44a181630696030404c809700560d1432286470ebe08ec2ee8521049a092c157820104b60b0484e83b50eb6)) (q (ReplayFast.packedGroup 6 0x10443af473787ba1cda497c68f26151e1e2118786906f192c41b471f81321c7a496d27b263d24ae0648a50924f00e487947f982de1fe2492c64b2609248e2458c9c8453194c11445ed8c9e17b248ec06b12b5245619893748c77485c31d491385d64dfa488c5d30811243e00d9388920b19bc9d2490381a624c20c7c161031d1c6600d8718920318bc9c748ff8cc63b3a114c6330451229e453932491f7332c671850319b514d629a939887eb0fd4126405b80b6480247cc0cb039523de0da8f3a91e70f849a0821d073923b60668e3101390c7e1de831e8ba306fc33c85d08d7f114c2d685d323650f461e886bf07920f041dd900e87a30f4447683d5079a405a476d17b07b640321e8c3d122f922569c98c1f1129239e19b88dc91cb04c484448af919a22bc16547e38c5a1f8a471c333190123862a991350b05237616f864291af1a3c1968daa91a3043497a48cf8c5a3c62465c4b92661232660f939291832bcc57143d187a246122ddc5bb1c52170471745bb8b7216ec71248b99c5a38d42db8e328dff1bfc0a148b38ab609b2457c43906562a5407680c4915735cc26289d891531a3c5e648a7914e12d453148a7914e12e42628cb8914f265c25589988bef17dc30048a581d60792451c4a101f64d2244dc22d23cd224e857906b02aa3f6a43dc123180907760ee887a872701141c98985013d14a619c92030f9a1f142948892912b132c90148938d264e4a377c42d0fa21f5c393873b0d26094c9c986ef1651224674d9202862b0c542c2488f85aa1a341b6488b997e13144ce48898b3a166c686487f9a9a13ec6c8487b859e0dc243bc87706960cb443f887b012a10fc98e8862910f369427b8e0a910b383427b8da690ff01bc21f834f14964acc2ee487d835e072a43dd1cb012a21de77c834a90e7242483e486f866e0d04626486b886a50da434c3d518a64b4c3d643ff88560ffa433c7eb08463c6a430c1a700aa069242fc05b00ae06a2080c10120550d9e2d48e8906410896541822506cd21663258239243204fc31384a090af2cc45a24851887a3b92426cdb51c1d138e2718f2f109a167c2cc8e12909b3cbc70f855f1e5e4cd2425ca8306dd211e453925715063b0c9534845a37247ec7ff42cb8d1a16bc1658600827304e491248438aa64b32420c3291da6016c905412585c6049417e483f8666069241bc5590b0520d622086750f5d20c6171936e90570cbc10c87ae905313ec654481f89f632ea054c0a9103e13142658d66904f0264037910c904b278c9804823813210ec06248218cda19d41b4481f8152370405484bf1ae1206627f8dd2902f36bc2818dd8902b37746d98df09027204c4f389c7094e275a164c2c9102a41640af8fb4902b05640a98faa9027468425e8f6290231a3c1968b2087a31afc1e890188e1b022c14d827323810a8e151870c876b3c441da480f865e0b9c08f8c2c86cf16c41b3480b81ae4702404c309091a47fa403cf65080120161a082df026212e43564803a61a0d040bf8b8d0f99200612b914a8fff480c19d87c51f121a4c2da87fda38a0d523fdc54b0909185e16d84710f76466a18ac6250c2e0c523fbc5b1043a3ce23f8c425037e1a5a3b9c0d70ee50a5614a84a506760d044b8436d865a0db23d4c0d90f511fbe194920a89c7138c7268cf11a111436297850c8fdb12c425e8c628e6b00fc1e8873486cb00fc1e883648fd70f1439a477385424b423a7c29d08460f0c2bd872d0ede4b2497587728e3f10f43a743b988460ee438f47e9879638e23eec1b31cb11f6607792fe8b0310ec2729436868f0d7c1a3457f8afe1602251c1b309451ede21382ad25a11eb6068816100e91e1e1dc87868dcb1b9499583b28f1712441d9476781aa334a3afc42106ee0ff23adc10526f9128e21284a28e9f01ac07380c48e931c4c7204737807a1cd606a80768e5b036c2f3844e8e2f10f42ee470d811e1b82385c33304d51b4614393408d7f1afc80883c522fd1afe1dc83bf20411326264868793364a9426684c71379192626284cb1b0117c62d782c726b515be634833917f515b65e58c31066e2eca28ecbab192a0cdc61544dd89ba2d2c1a08bc889bb0cec19c8b3689b72f2c19d83391671130e2618a1514420d0451d44c39426287c19b8a2e894b0a544ed899287eb15bc1274295852a25ba1dad0b51fa6056483443af967a2eea1d0c341178d0d9606a873501610d0e4d6811515bd0c7e1ba8e38862f33fc70a4305884614cc1e0844e85eb017c1d242ef81921d22058c411171d0076316801d01610b3606a83db089e4de403a42c1a43a1132152c01107590a56455896084f30ce419d8b3484d3147403380c484bb03a4497425b86762caa0fbcb8b18060cdc63941ed981a2e5419b8c7c832b13ec5ab40ab9992025e27d8cb681130f3c8c240498092226c27d889480430b44127401984720932002c00500420cc4006c1231d49001604c809504b6043414a8195123613f4734800d000a00640448097109a12ac428409784a61c948ce809704f2237204bc4ab09f622ca044c2691025006600c8089000a303c0fb84fb1191006642684fb1095003600c8095013239a4049914f07ee188c00281a7066602ac1f881ed005608ac086891b09fa3be400686190cde160c03380970fda1fec60787ee812f024c04b85450be2) (q (ReplayFast.packedGroup 6 0x23d40ca83410fc2266c725859b060e2d742558f9f03aa3354482923b0a22214c0bf892f172e49cc62480e30356081c086829c860f0d0416f86330cae484c35687bb0f72045439d87291e7a25bc94d427d8a2224ba052c0a5015f288c66340a5903e222446392b70c660d040578b5d098a048c0c4834911ae02942cd8f9e8313120482f40af9112231c05784e2814b02941a0833119ea29144ce81d3024626840d581a50402026c0bf930d0e7e19840c487d704fa178c33e42a386820b7c31989e7233225dc3dd87b90f8a36c40d9873b0e521a4c219914b060e4c4406b82a2814b4d9c1978219058622b4093824f0cda029404340af8c7e0d0416f85750cae39f46d887bb0f721cec394832306420c1c07c80af0e0a49bc47848d783b63a4c46b892e96bb4c9c95b458d8b6a1632463c8c716b9222667c88891a152cfe0ea81a5247205da437ccc9198a30f451f8731856a4ca212dc25b167e096c4378bbc84b71cc419b825b16c930d612b92ee858b0b140624c2da0e63ff48a3914320be44fc01d92e4983f035449844f199d613c46704c1999ce13c466f4179829605e2608c24b048e014c07380868aaf0b3c0624017802e155a517c017145d242600b890880b7005c02d49d9802e27624d4c0171351276e00b89da91af005c46b45f7802e17da457c017115d303600b91c69097005c4254225802e0892411c0171045040600b810094f3005c53c4c05802e3c0a5f3c0172631223e00b888e97c3005c9504749802e1d223b4c0170ed11f6600b87d89507005c5414269802e09a25ebc0171db92f4600b912c9797005c6084b7f802e2dfa450c0171141098600b8260978f005c81b4847802e211a0e8c01703a12eee00b93aa922b005c48a4bb7802e42fa10bc017042d2e5600b9370971f005c9b04b8d802e4c2259ec0171d852cd600b8e7e9657005ca1d4975802e25d246ac01711a925e600b897891fb005c47e474d802e1d32590c017239508be00b822e85ab005c16a4b19802e46a2062c01701892c0e00b91a2806b005c01a48e99a1232d416488e919d920a6279882894ff13ec61d4a738dda3312511c4fb1969283e65f88f589f632b2474c44722fd237e7b58ce4915b0ca416182191159231e5b0859b16c522b6197824f23aa0dc240fcbd509f62f5a3f0c7e1195213cc65247e189ea207a3adcb6523ae2932376c4fb19650b26663932319ed02f60f386ec80df005c996406d8666288a035c017024e29fa024c68b22a9009e07d814480471d6c0a24017804e005c02483a5002e01b401180bd025201bc0358221049502f6164832d118e0b0c05e801725120b240ed88ac80931f8402441e186521a3c0f0836a874f1a341d348c780de01ac12646a18d1e0cb435048c3822a485245bc4fd125d04be09781bf1cf921e634587e290eb108c1d6486d866e283c8bc47e180d60fa2164c2c910da1f84036c06d115921b616488e909ee01b445b484f8366072a036c06d00d620be0ea817a859320bc1644833986e41da164c14d00da01ac011801702520b22417c06d00d60ed443c882f11be13ec461482f906620bc18181c110ea0d344368131118e23d442784c5119120ce05e814d009201ac419482f817a0534024806b105e20ce71b87a507d520be0e0887500de01b441783131dea0cd43188a73098a12e4463482f906613ec417486d80da39bc839833b10d92bce24790e890f313a4456487590f213ec43a4ae380ba4b5a569c5ad0d0a30d2538d30f14e212ac5324a8b8062008c6f6874d0f5d1b3620a86cc94c737dc12b8c1c94a34c841484a4b99e6386c6828e2e81130ef404446e58dca04d238ec52f0e39187e21883b28aaf193c2508f370c3e189c2ab493d8c6e24f2320c5af1bcd155e3208556902702a44094a41948212442469168948345ac2479174945f198c314890988f6242241fc1d5107d242623c803490e7242443990290836421241cc4270bca113a1afc0eb06be0b5a0efc45707c503c60ef80f082a305447fe432f865e20e2515c4ab26a5288621e84088b1b47242c64711811a1c423eec48d11ed1c7621080d90fba1c7250fccaf1a2e0e346a44a139b7237f24ffc50109fe33624f3d199233e3ffa4f1c0530749259e58184ab15f125964b289e312da12ac4b349e3895a13145c9496592ca2dec25c8b88917319b499e45bb8b7622e23afc75f276231924d4c5b113c6257c7614739866e1ce44d4473184b62f82371cb1906ad0a7631c833705be39cc17987250e4e1ca47c6874725360c8c1ab8355053a1cc407c815701ae04d44b786e30b2a4afa355c66f0d55278e1f88a83044e0eaa4edc95f25a910ae04684e1085615f24ecc20f043600d24ebc1c10d4d274e5ff859517f926f6791926d127d26a619b83229337419c56949999c1612fc6d248c99192480a377c33705be1bbc7ad498597a23c8a28ec3390f99137626e851c92e348ec2889062927f0ce454e46138c36184c49f496f86460c8447b9253015d2586082814a92b7186c49fc6210c4e27fa49ec6390c662e5247ccdb51be522560d688f8838f071c44a4139844204e2434c03f10d11e2e217878a860b0364182493b8c7a486a15cc0cd057124e61969276926f023c8a9493581a64d2a005c427001523c60dc88f0921f00bc48740a5865a0292499c62327411d7e2148f208823) (ReplayFast.packedGroup 6 0xcc46f687bf15163d5c3a685ed09e6214c6f4456b80de156c2b54637800a02140b4900111fa47d22b5c5910b36380432984f923c1158627b8e008ab721fc0e144ef9b0e13e468d41c38ca6070c037859b0b22366426fc4fb23bd0ade25c82028387070c46b82b683870adc037859b0b3e070c66a878913aa137c2628d6e89bf166c4ea873f15fe4d1c6b7842d822a0e8e32b858b24261eec2b186070745070e21681c300de1cfc2cd847f95ea0c5627d8ae48387070c03741138972044c46441c38b3628ac2cd81c3131e31bc101c46d022a18dc05c87bb0eea11fa0e1c59b09be070c5ff88c91b4d070e2cd84df11b623644e28da717fe044e0e180b90f8a1a4c3dc919d0f761c9c31b921517323c8c19c9311062a044c08782030a0e19f43b9846f09dd137e05c87bb0eea1c9c3dc86370b3611b418a847f022a25f223fc8c30b1510b615b878900de167c2164315973215842b542b780de16442cd82b70e66380215bc06f0b36167c15b8ceb0b36167c26f42b780de156c3a082b70b3600143268239260e1a9c319847f062a2c346c389e50d5a308223fcd6f15fe27543568c0a856f1d042ad873f00de166c44c806f0b360adc037859b113a480c3dd8775110a36fc6c389e508da045423f88c38ac6121a442c885138a071c5ff489d913a36fc25c89e4913b132c25889d491334a3c5864885910a13dc586488589ee36fc61089e50c6e1ab223fc4f71b7e11fc703455b8ab620be326834b1231156e3268239067e0014983808504962e342ad474180de166c44242b798de13dc645406f856e1e0c329889909c620bc70980051c423ad44f68d91098a18d4327889d16260b8c1988ded023e1d04037489d8d5a309a417c78311ae22642ca8783056e194c41789eb191e165470b8f35109213146c64899856e21fe8ed8fd7226a3e6a42cc51123e520be09f885909c6021441747e1800a2c0c8fa44b7897212ac4df4471962e36544f886ad18550cfe17584b6867b2e646ed9310856f0adc32984e30f0621fc2ca8dc31c2e235c2ca8c8f067a27ac25c88491e690cf62ca8f4b03aa0214588817d1b1a04342558c0f1e690ade43f878311ae0adc6348783056e168419e89bf067e35a45fd84b910910cfe15b8d94867b32fc46b8788856f1e0c3f088d7056e0c7627d8c56856f1cfc11c864d103e131442492030f8a1a4c3e186e90f721de43dd87750c66168442e8ab718120454238846d0e020adc2c5848705b20cd419e833f00960c74095849302ce141c669484986721c0240fc4fb1aa11f862d08783000a1f8435082cf103e26745818c1316423f5a40fc7830d42001416780c50e7e08e42d0855b19ba24cc28983f31826100c84147e18b421e0c3f08c450f12262a3f0c7e113e2273c2558701067225ea3f0c5a10f06194c3c48889199e12ac380833917b51e260ea82390c9a0014983808502fa04845c792f08f072a3c97e474188ea18d4317865709e61ee46f1919d0cc63b8c70c92a907e51cfe3268f4b06620b8c0028ded15161ebc11c874d063224940a2473989f2353218ac64d1312140c2da83350629156e11c864d065a074c042801904960b0c8ed86230c3a183c2ad87411e8204840d547338ca613e48ef471589ee3632380d2030f8a1a4c7c485e306a91b666028a2e8d4f0b8c3f7857d01f60c6233fc91316b5049610f81248b1b33942d08df88a07140c25880c28afb2e3476944df89ee3312216c59b196613ec95b432382024942183c47517cd0bc69338ce8825f0b9c09741c5812e02ba0cac2d10e0217ea0c4c3291741025e04b8caa815713ec5634097815612a404b412f83aa06ac357825f109104b647d85010a0a3332055c1950c72096c1a480970156207c09782f1025a312c6218db10cae262427e85010f7630fc620873b16d63212096c12d197a071c4c481c51972062405ac5310169062627e852d0a021ce48438cba825b04b425e84c9095e062456683230fa22e6c18343238e4e1cec8e18b992296290c10082510b5e0ccc87b4189825a048c0c4430785be18e439987d114520c242c8867d045a04ac2c68ce6825b0b7c8cc8db113ce232473e81c50f7610cc0d981c7100a04b439d84f30f062ca2178ccbf188a339446f81c7038904be40f80970692096c0ca80ab141e04bc53f8c3c841314441d4412f825e1a2c29182df060e2b24178814d03aa150427e842d1dfe02d44c292f301ae08248a642f19592265c7a18f450d5e28fc10391d70e2a055c17843078d160b7c31c873f029a07540e284ab0a8213f433f842d0b221f443e9873b0d9225bc51441c585be46646d889e7119239f43dd87c508661cec349914b16524c4414d8306825f1a2c29182df0d4e07144c18c3d098a20148cc8db11f1239f409787bb086604b4279873b0f060c8a0e2c52305be1cfc44e88991986265c2a581c509be10b40ab80b489bf2014345852305be18e427e8541038232946be8e6f0e7213d421986d90f11071640282df0c7246646d889e7119204bc3dd84330b8e071426f857c8d4f0cc4353473f8e7e131427d89948e7f1a2c6d889d711911a9e0ea8123034a05fc98686610fae1a9c90b46e7836610cc2e381c509e615f2356c4c5118506560ca8b58865f095c7bc430781ae1b9a14ec68f03b60db204bc097015d02963478eb0812f4adc40f80a5012e)))) (q (q (ReplayFast.packedGroup 6 0x356408a8633240649f42c587bb0c0e08043ba8487070e0eac1b7866d0c4615541ad8d32802f014445082690b2a005c4b789c084d3077400b842d04d2145c2774269885a0144450801703ba127c31a84d9043a080413486570b161eec08a87271732274a134ca0304d22524037897c89b307740288017085a228424f84ef09b2145e2628d1b09ea21646bd44d98c6a195c3dd87b90f3a467428b8da71b3e457c91683ef09b20c3a28bc6570f761dd408a84fb09e6484c3038487070e0eac1b7866d0c461554278c35b1a6d13be4e284cb89f626ca24fcd991c5627d408a8633098a4854617430f90a635ea134c8d7131d077602888a1027e07662ca816990420c3a09fc42d021713bc27b8d4280fb4bb46c384cb1389005e09f80510c5a001403e82230426005a03ec637027e0144316800502163cdc1b78d3102d201f400b410b80a204fc21688a103b2042c19a81dd11ea09a467e8d0b19c2340c9d18cb283bb076409f810b117a127c28b81dd06950766028842d08be22842ea836f1a62076427885950b423ca46738caf088e4562278c26909e10766028862d027e001424f851703b2005a47ac5950b423062134c5990ac1077633a866d03ba09a20ecc00500fa076245ec13f00a23cdc22048a18c9e08e4778489189fa28921adc85306b610220b4c1d502d11fb62d889da8ac315846cc442d80a216b43f6842d1bce115c024800511422156345889110a9228616986bf0189224621f853c8fdb014421685ad0f1300144238031121e344236fc4bd0956348a2d4cab506722b021f8c005167a2a0c1f8456f97ee12c45fc4507897a12ac6038afb16a636f20bac11b02e912de3f68c770956319a216c05103c7194c00941139e3a001446688a1059501be90187c50d261eec39d833911224e6c988405180de244447a81131aca1454192878900de244432081e300a210b46c68d8f0b8215bc7c4442d80a2480c3dd879d09f6352452b8d4b0b8215342d4825717d50c9625b922f1ad1044e037891111ea115c320868b00a216446b2851512a6044c17187bf04020c946ce839189f63562192c8d3064a2ff446492290a390c9690184fb0f761f1445e8d2714b2354c5f687910d6a1cec3498d3911921474988832504ae0e4428382b10dbe09ea089c0510b2223d403789111aca145446989530452044c6ce89f9085a2c7a089c59111a6044c45748d3924a35ac25c89c08227164445f897311a635ac4e0811317f925ce2c8842d12df13ec4d7495380a216440f18c6b09f6316228ac4570d16001429e85150385249626284ab13a123d649289530b3232fc2cc88f492a7014449289399b1a24ce27d8d48925f323c2cc8c44924b167c02885911982246627d8cae9223244497e891100a2164418749138b3e3dc2488ca8f00a2164441048af95c213ec578482189ee4ab238ac9e1097a26fa355c4f717f511567d68564861f34fc27d8d82856f01741d241e380de1a340288005056e0b441878a9503c6031422a85fb194614f2187c2d1000a19d43558c1708721172115c4570a7a145411542b780de014438a82b70fde261c0c885dd087e10f41fc8d10856f01bc0288715104224441878005115e0b4419a85b512261aac2ee8ee7087e10f415b907907c60fac9458133074a0df436d83f3253d0ade329881304520adc7c48470861f001445782d112261aac2ee8ee7087e10f460d8bbb24420c3c1f6871b03524b6c02683e6861f4cdc187849c92270014168868d11420cb41b8491180de23c61968ba090433c1c037471580de1a3460b82d10cea0dc42fd80ed17c21c543f781911556344238ac06f10420b442fd80050d0e1a3460b867506e223f4076805111e24cdc187849d056e1c542cc8caa8e2b1c546fa42b78b22167c567899f19820adc66848f180de0b443468c170cea074c1b848df9426375a410c06f05a21a3441085f885ab1a342da85d31f120b5406283351271231e33e831887db377c36d83ec91570014062489d8ba60312414d13f120e3ff2343c45308b60312202c5fb080a4d642bf467d85c6051407d82fa84571a2c0028979018a50042fd41d983a204840b94051847201442c3407f898220a2028c06f00a21a2c00285d300fe25e406281d90a8901fe11582390c9a227424d40518cfa01fc037822b00a21a1a442cc3d0b3e31a233ecfd700de19f41158239124a16d42e988ab018613f434580051109230e4b9859f12f522ae48888531a7519f611c8587045608e42da867d0186227427e8ec8913b188c959467d80fe19f427b856a80ff01bc11c807f00de001452d80c480a308e49b5805106952266556859f156d221653c845d88ba031243fc87f12a212e4575487f895613144a9482fa3fa2be23fec6930ff91e2640f8d948c830b1c3204773915612ac25c89c8838723545f7407f8ba6161a028c2d10032431402882390c9a001419f807f03851d06566859f16111cfe565859f15f91cce564859f15dd1a9e56a859f162d19f66fe859f19dd15ae664859f1b29156e4f8859f134d08ae11c864d00de00142ad882f05a222bc862801900a215ac39f822a8ad700bc1748b5a8ab708e4326806f000a0cfc41782d1003201fc03e81c3818a3014822406f8ca601bc0e1855b09c615ac2c8859b1b32166c2c880051d6a27d471584c50c6610b49a2935105c6) (ReplayFast.packedGroup 6 0x1f1434987b90e5246743dd872704de122418e8f5b25ee0aea22ec0170c662a9c4b48b810d5a2cda0a7d1f71872053c82d43a3800a0b5446641898256194c00281890ad61a9c1d18bb1098222242d782c708b90e8e40f80170b3e341c5b2854b0c720e8c23e8484831304ac00b865303120dbc24a81c50b4213046c8449586de16bc1638a0f000a1304263845d1b0102d629280b488bb1a2c2fc86010ba611720c4c14d025609bc24480170ca60dbc0c483ab24061eec3dc87c50e4e46743948693092a07142d084b9192512561b7812b0756480c3e286930f721ca48ce87bb0e4e053413784890bbe125425ccf5b0577279c219905b265206cc06b82a105761c8465084b9103a206c8e044b9a3ee4e6461c449582560dbc0c4831d18d10eae00b8b8106db005c27d8b6e83130ccc00b86530586044c05281c50b1a168439c412b831204ac2b5855b098a0dbc5448e1d1856095c925910a825706240ca8189025612241b78575002e1254802801709ba12e41d5836d03c2148c28182a30639140e5e488c310ba216c4f3905b0dce1f3225ccb4b12d220f441d8b81174e2cdc28e81c711921b9c7c44495802e194c04b85a114962ea45428c27233247c44004189802e194c04b859f0b4206245d58e1d1b2a2a246158e210982095c1a788f103fa32520c4c0170ca6025c2cf818907a613045c08bfb069e0d041ce913c8313005c095834f002e194c04b859f031210b626e91448757005c32980970b3e2fec151888486db32441518c2483c3321c15192431839062600b8653012e16842cf818903c208a66c884f71bf104ae095856b0d4e08a432a84c119f2341c98a8a4c84531a9c40f80170b3e1d6a095c229025606561b7836d111504ae114819506de04ac90887328257005c1b792030f721ca419a87cd09fa3e242da864b07564a6c16d822d1cfa161409591c88833284440088988453065400b865304520dbc04b80170b4213046c88f07069108a60ca80170ca6106411481c48833005c1a442298b420dbc1148f07162508a62d0836f029a0cd43198489002e194c7838a4b1752364416d822886df005c329859f012d065600b8653032a0712155c653012d06561b784890aea005c2cf836d240606543dc919d05561ccc4aa88c1154e207440d8ac313ce416c7ad92430dcd0aae00b8489075618cc16d921324061ee439487bb0e4e005c26e8f890f9a39f41558699022a416c442436d899a13044df4195802e167c2d08633032a0d6e5898ba91b220d6c4f641958d1a0b44002829d06da0b542fd8195086a219468843aba4061eec393839b92d22e0408a906e86df005c329836f038a005c2cf85a109820f4c5c08d9111e222141ce833b22790dbe00b8653038a12242cf814d0aea005c90187bb0f721c9c39d8729072223c426e8f890f9a01bc155836f11310aae838929b05b641bc1558e7d0e1206f48e8939880df2cdc5a58aa700de286a1c8c5a10b3e005c3298a4b17522a144008c2686df0a8c561435b85b63aaa114d2131cfa3e243e681bd09ee13cc2e2853483bb2b0427c8abc83b330bc2cc8bde82fb16642ca8a4882eb097c0d54163947e1664534412583b2042a090c1210b2a4a32090cad10b322c6a028c17f2399005e00b805102ea16540908163024904860288163002e05d42ca81dd163e0484262817d158a212455c417d82ea165400b81dd0242131427b8b0b0756001435082cf018a2c0c9158513182505d600b842d00a205d457a82e31ed20d6a0bac05102c60dba092d1eb15e1048600b842d00a2077409281750b2a2bc409089c082eb2bd409089c4824b0774028801702ea1654092816312ad04960288121002e07740ba859524190486092812082eb10b42778051085a005c0ee817d0b3205d4114842d00a2005c1cd831502430014110812084530144114836f802e10b418a4229800a08840928bc5023a212a0bac00515a205d44d1417d800a2c6c4fa817584420494090cbc5106a0474541401782ea05340908595002e10b40ee822911a6195c3dc919d02fa365c6ce8d6b0b72320c28183351b06274c2ca8849102231aa122c257239a3b542d5417d84521ab427d8bec82f72c0c1f5417582ea04842ca81dd138216846608d1709f21f846c14175824216540ee8391024216540ee842d0baa005c0ba84ab09f6354c2dc915c82eb165427d8d26824305d421681dd0242005c6d38d9f1f1635bc28184b91b0e3e2419a881118de0ce45ff41758242005c2169347027f1ab476f4121885a07742ea801700a2001409f817b1b32369c6cf89c51f16166466280851a3607540ba817d108e048433685b11172150412284fd209a1064919417b885a17549a3836f1ba6280c71584ab08da16646858085017245743dc85770ef2075424a812b02f50dbe216836f09b312ac76b449f8cea211a1b7c36f085a175427d87e51ab50dbe21684fb1aa909a634791a483bb47ac0284017802e014445081dd04d216541b7401780a2077400b88592456058e1718162875716842ca80511a022b3c74c8c4710922f72134c051085a005c450826906b7175457a8da71b3e3e2c4158a6b24962ffc12b910e84d310b40ee84fb09e6216469b401780a22284134859503ba005c1ad84c506dd0d6e00b82690b2a077402888a106b60dbe42c8d7886b7014445084fb09e6)) (q (ReplayFast.packedGroup 6 0x4860028120857702fc0eb834f111d078e0f18a34853325348844269886617420f1cbc1100231b20eccbbf1002316a0beca15040e2d2a090c6870bf5025e3258ef080df01bc04b8121068624642ca86ec824301bc04b85a10b32355427d8d98812f048404b800502fa16b41108915220a18944c0417d80de16642cf893882c717c410c82c71d0104ae6a98b7114b231640fe8bec812f01bc00b8653012e05f40ec81c506b608740b182af058604ac2ca8d031892342c7c89274825701bc1ad863919fa33ec0958c4682c70ccc2d8816283b304840bec09704de01bc00b859f0b42166445f817d1c262ebc6cc8e23125218b42d890f5098218742b0826919320aec715417d812e01bc329817d002616642cf806f126505f619985af0b32167c6c682c7043a058e14c80a7030904ae1b68d0081570e2450f409783c604ac04b816301562b220b1c65500de04841ad81d90686131446b81630b2a05f468182051891058e67d8a47040a311a090c0170ca60dba04bc12b002e194c04b806f02c623040908acf140e2a7c55682570a9a07f42d682df1576305c2da836706822b520b1c12b03c601bc1c8834300de0d6c31c81d90736058c92d847d0b2a12142a68d02873701bc1ad863903b60cb41cd859502fa0144681439b99f601445234391802e194c095836f8026025a0ecc1d90b2a2f721adc01716be16545b0416399f6291c5ee81fd188d04ae03780170b421664095865509821334578816317fa2e0c6cc8d97138208147838c6a825704ac2cc806f115d04ae2cc85a103c601bc1ad8639025607645468e2303fa32640ed832d00a104ae1ad86530256004c2cc859f00de2a047088c2303fa24ba1adc59900de005c184cb8309f62dc2102c25705b645e419b87450e7a1cec15991e90d921d1c129820506120d5c24085312299078e0f18caa868733042ca8cc483c701bc1a185990b4201bc0f18560868716642cf8d8d09ee244a19ace7b2535014690a8657021a1eec0d2873b00a10a7611089a084fb379427f8dc8838f28dc6488801179106265a58b9d175625a40e38b3682570b44052c6390cae1ee4394829d066a4a6c116907124b60804086824904be19a203fc6ab183901be03787f700fe04ac00b8b59014a331431c8cc3068630f4664886f06760d6a095c06f00fe02942d081890442005c5c38d9f14d626844e284cd025609f4637418980fe02942d08d9f14d6005c5c388db11b22bd40c48c6f0216148c1b78201237241c439384cd0e8e369c91b92f3108a3afc15982b1036617143a8436f80de029403f85a1002e2e1c6cf818918de042c79c866d06de12d42668d6f138a192c0ea88e10a810dbe535827d83fa2ffa0c4c0a50b4204ae46b810a80ff01bc13e8221031204ac0378017195601fc27d8c3b147a32c45ab81fd17a90d0e46b8caa84fb029400b812b031209f432a83431182281c55d8a9f15a20ad456a836d86764ca41adcefb19050d0e13e8655014a04ac0c4801709f612043768b5705b60bcc392919d187632c465b833b190501fe27d84c509564ad479c866d00fe329c4ca8971065719d40ea9343117109f60c480ab0256062427d827d0c7241c432b87bb0f8a1cec3498a3d187621b45ea427d802e2d5a0c4c4c1031104ae09584ab098213ec655807f04fa329a18ec4fb16e904ae0528189002e04ac27d8cb1196e2d5c2dc8f8906822f520c4c0a50b42005c095cbb90cae13ec3dd8b751ac229746ad873b10022fc2052c1e300df04ac00b865300de0714525859f0b4206247108dc71b222ea4490891f063a09bc0528c9305770cec4f382bb0f9902965d4832b058613dc6fc868f115a2c4c30b80a513d90c7600b865300de07140958189127a005c32981c50b42167c71086570f761cec1c8406f802e04ac03782ab0313167c25a84c11ad101be1b7806f0b5e04ac00b811303122e042b58d69110a0b1c19d89e7131216d418e8d8083130dbc40f812b00de0dbc089836d0b5e09bc2ef8017127a0b1c32b87b9233a13dc27d8c5713ce3d6c2da85f90d1637dc486890b0575053e23687fa80df0dbc0378017029d04be3178d210662048c310812e80df01bc00b9004829f0d24216406f86de053c00b806f03120a8e64a8e1d151230ac0fec25703f9062600b812b127a053c32b87b90e521eec39d836f00de13747c485b5031210644604189a53608b42c3406f80de2eaa0a7c36f02563c1c0c4801724061eec39382a306b6053c27d834286b726fc6b4880517f50a8e1cd8aa68313005c6e4856b0d4e156c30b8baa829f005c49e84710cae1eec393906f0e7e2a9c44c880512a904ae0958333029e0a8c00b865306de07142d084c10312364215dc5c705750a8e0a7812b0666005c32982a30312025c2cf85a11c410a8e00b86530546071218ec68b0bf10a8e0958333029e0dbc3178575002e168418e8ba90432309c17c895b0546324c1a787f2863b04ac1998189029d0aee8cc87c50d26279c219905b265206cc40541898c5e08642f8895b05f1053e0c4814f0ad61a9c2ad82bb002e06545d542bb802e167c5b281958c720b6c757414f8312065431981890256005c329836f029e07142d0835a829f117415d92030f761c9c3dc8729137e2bbc1d1814f11090aee22e82c70b5e177c1d182bb1586279c2da85f90d16490c3a042bba406) (q (ReplayFast.packedGroup 6 0xb941738b3d25c504e660a92250272049c19a4391850e37821acc48709f611b46954357970e13144b543438aa6001411192e31ed20cd61cc8b948597154c316800507d6192c04b83e3257a08fc59e8f3908ee199c64442a38d1e3822148c1e318e5088e111884284930b6c2dc836d1ffe211415787d304020924364889a84ff11cc2888fd484f328ac6b784c513a9005600a85cf072d087620792c4841316e470b41e18c32188c94841d1a0e605647fe417d802e2e1c2cd8b8082c707440be8049002e058a0e8c04900de074422985d320c90746024817d066616bc0378005058e08640e88083018905f6024833300de005c0f08a5b02f9078616385af0fee087413c417d809201bc32082c7066616bc00b8209059617ec2da829104f208040be81e104fe2c7c2c88b1682fb47d40be429180920b1c10485fb000a227213fc017066a09fc32f87c50cae18e431a8ba484ff2e648dc8b3684f3091c13f8290841301bc22988aa83fb0a548a241e187363e220e8ca510491062626d856c827b230455f8ab3141608cc55240b58236074409e8f6680ff00140f0404980fe16b405a806f0312115c42a804883c3088448a41c7902e14046dd418980fe16b43c4806e80ff02d4037807f03120a8c6b28390831302d403f806f085a06241a1801704f216445488e27193607f4618418988ae304c1688a0c80ff02d4037845b00fe115c345818903c214f45f781c109fa005c329839b0c761f443eb873b0d2608241ab85911d7e071a1abcebf06b508264b283570411078603f806f08ae062434580b5002e0e6c0f092031f121f343dd87c50b6a13f439d86930bf6150c15781c106b2078c0e38591025713ec09541e1816a005c9018f890f8a16d43fe8b4e83131a2c8f6407f88b6005c05a929702fa01fc1cd818924063e243dd87b90e761ca41d181c703c215e42e08a29184907860f08d8c874702d419ac59102d1062600b8189066a16445a68529167101fe05a845b02fa005c802807e866b005c19a417d904a16440be407f88e20e8c1a0807e88e3005c116407f82d2164403f445b80de3594216c0b502d216443c143ed94660fa21d1c017252e480c7c487b9045a05a40908729213d0e6e00b84dd0b22136a1c8c36f0b22365426289f086df367426289f886b731ac262898c8687005c5d5859117650cd65cf859117390aee773930285470a8c2c88d95097a37f2151cd9d097a381213cc2a3175505f63248714816b01bc00280b50d7e070c05a806f24aa0e642d680051a22243c42341798b5a18b4795412195ae2b7205ac06f000a02d422b84c6816b048403780170ca602d425a849510260214690812305ce05e205ac06f024205f432a80171a3e344411680b50c9611cc11591f507c604cc9a440b58ca612dc05480b514e108ae229845b115505f600b800505760d0a05ac0b502fa15bc6c2820515d905f625591a725f6141a090c06f002e04846b2817d127a12a411586570f761ee439d872904e30b541388279066a13ec5378da30466300a19ac9b71a5e239c5fa42d596f213ec5c5427996aa31f45e988dd132509c60fb84fb16f2318419b8bf48457005c0378121045612a422b817d127a1a2c00286570f761cec13887cd09fa130453c4271898609c43ff8339165a13ec5974271a6c613ec1cd8b40845701bc090817d1aca12e41158017127a195c3e286930f761c9c329834908e2492c13c910905aa0d540a4907314ee1334138825706b64d7216acc9f147509e600b81f703da129427d820315d108ae037812108ae12e4002822b0d1616d42e980c309fa29e2115c017069201bc6b2845702fa24f432b87c50d2615d42fd82af04561f341aa84fd075226ec2c3814304820fb4616422b802e0d2422b817d127a359414a84dd04560ea43ff8b3106722cbc1018a9a8457115c2fd82af0d163594002822b0a263032115c0170a8626ec0e0902707da4d8c7bb84fb022a2af20bec68b000a2fbc11585d311a9048668f817d002e04841a4806f1a22480c3dd87b90e76467416a827922890b5600b80050c960dbc2da8687018647d427e8502845b4c6c5b641dd8832087c108839082fb005c090834900de001468f863324061eec3dc87c50e76467434982d504f23e242da8587045a1a1c2fd82af047a0d5486381dd066a05f213ccd1f09860e8c33c842d263609e45a442d59a3e005c090806f000a1a1c16a44cd9182081c8388b9916750b568fa864b24061ee48ce82d50b6a3e2406184c309ba13f4266850388e626ec93844cd8c662ccc9b18b4723ae2c1216ac489069215d42fd907f23564984311854707ce0e1c16a9143218e3ff401e882885ab480c3dd873b0f22130c26e8565040e16a427b8adb1546200c558412180de001468f82d50241131e0e185d31ae910b690b8f5b085913062e9825923561efa25cc1db17dd1256002864b06de4af42e9848103a2125225ac0170ca612d443d8812896b001432592bd090221ec24ac495006211d49a44495843e00141c844818662268422e82ff024e0404451445d8c4e0b9c9a4442d83c60e6c261441986621efc180812717290dbe32592bd06dd0e8e1d18b31127609e21d1d36307362d1449d8b48873713ec0ec4391866201ac5ca82fa86df0cc4002883704b201ac17d412185a204821adc4fb26d90d0e1688005113a) (ReplayFast.packedGroup 6 0x21446b80b515de363c09ecc690492365205ac59b09f6352c46b859b01690296087807f00ee166c037813d1b1e0c3c052413d80ee166c03f84fb135a13ec03b807f0b36065456f412ba57636340ca89ea821f043c03f80770b3634542cd84fb09ee34f2087c09700de043c0b2807f0c7201dc2cd8163002e0014192864b029e04746c78d95257a076c2408c6904320db415a8a66823b13cc26289dc821f01dc03f859b021e363c27d8d4a821f166c002816303b6043c052cc69014a3652087c59b000a058c0ed80b589f6315c6a880a58b72279a04bc07f00ee16542cd8d8d059601fe03780a502c601fc31c8017000a194c3fb810f1a22048408e812b029a021404b8a71027a15bc09f84b7040a02d209fc1d3046904f627d86de8257204c32588e10a050476087806f014a01fc09087f7044618e432b8f4f20e21eec08682010e763ce433a871b02fe047427b84fb1a8229548e68be8823b0474092cd191b09047608e84f9015a47345f1411d94ca47345fc40b59ada12c46c24097a3ea025c9628439046e02d435e410f80de02943fb855300fe0014329811d04420cd49718f3923c619d417f810d0186204c11240c3866a088479c867505fe199c11185530c5a025c11b8322814b058c092807f80de058c03f810f04f61fdc03b8017000a02940ea88d702fa043408d88470cda22e42a0845908a213f43d3817f0a42135c061813d02561c948ce8f8d027e059c7ad81e282cf368c6018c73046629ba09fc4fb095634bc62886ef17c904f646089671e5a1f4439d813d261a12ac55840c38c723d3c32b88c10f724674796882e814b01bc0b1810f04f61fdc31c8077000a194c06180a5128a1dcc0b389cb056a0db44e140a580de043c0b1827b018604fc11187f720e2080479c80a50c7201dc32b87b90e521eec39d801704e102967a7810d0cd20a2405240c3827e01bc087816304f61fdc31c807709f6065405689ab136212ac4db86570b721eec4f380c30e7622dc0ec413f80de01fc087816304f6088c3fb8639000a230443f86570f761ee439d8779027e2bac4a88af9100a2ac209fc4fb245628244a78ad9026211b424984fd1376211c09486750e362abc0bf82df064d043e037807f0c7201dc2ca810f11ae0214457813f027235e41d48d3b049234d209fc0770b2a01fc03788af05b60754002817d021a046c1798f4f108e1c94336919d0a8213f409f8d971e5a367209fc4fb0956349a087c07f00ee165400b88af027e365c6bc810f247614449ce849c821f270416d88bf0c72234c8388f4f0cae011c3dd87b90e521fd46b5810f0262190c18581e9055208c438284ed0a9e11bc3d9413f89f606544d7412b85b6154c17991b9021a080495a8f3921b60caa03fc06f0442001419a833105fe047c4c0884b167a2a0c03f866d021a04fc912811d00ee194c0958237012e07fc11289cb128a0ad43b98eff09fa150429e8bd10b0d089631c8077002e195c3dd87b90e761dd4394822504e30a44138833b0e0108961c3863900ee13ec24380ad08da31446948d7f1a5d04ae31c80770b2a04ac1ad836f044a365c6bf8a68844b13144b7412b8c7201dc2ca80170cae1f14349812b18d629a43988d9c827f257c4078b3d044902d605a8b3c80ef04fc0b1801700ee2e1c00b816300ee0c7210ec13303c24a447518c052472203209cc8530a220fb45cb407780ee04e40378163010a47d41f688531db1069610e864b11c22e5a0b2c1d510f504e603b806f002e058c09c8bb908fe0b6c0be810d1e9e0bcc392919d0e5213640b2417d810a17ba0b2cd6f1b4e20241a08bfe827301bc03b80170246075419881a51bde3b0208ec221066a0bf417c811d093d01de09f807702c6005c09c8d910b2236640b2864b029e4cba0b2c163027235bc03b89c502ca05f2187c00502cd04e609c807702c6005c32984f309f6477c69b82038c96053e2888502827301dc0b1801704f20c3c09c896b13f627b44ea814f12b104e6187816300ee04e413c801715522ea41018b9082730c3c0b18138861f00140b1807704f2076c18a830f09950c560b1801706390c3e0b1865323321ee439484fb1a56317447391dc8597058c32984de83b70cc40ed86a103ba0b0c1678031003e16cc94588a92446069a03bc16300ee042a09fc163021501de0b1806f00ee04fc13dd2c5081e0b2a03bc017000a01bc0b185d502ce01dc5c38d9f18de369c19d8f8b0692452203bc07702c613bc0b185d5002e13148ae827b032a0c7213dcb271181059e3478b0323d904fe0b18077002e2ee409f8b87138a35bc0b2cda7100a2ffa09fc1630996058c00b8139027e2aa209cc195062901de00b81631772157c03783b7000a0cc4110833513020bfc086811f10962a0c1c38b3d21ea04e42ba82370b46025c0ff860d04f2094435d86570f761f0c35a87750dd20d645c389c51ade29ac098816702ca03444938077007a09ea09cc00500de0cd44c0807f0cda088419882ff023e212c1cc8387021a04e40b18017072e0e6c1ab83a3098a367c68d8c6f1b32369c19d923d09ea0fbc18743a382c613ba1cdc163002e2ee432b87bb0f721dd48ce839b170e367c6378d991b4e0cec7c58e54873713cc24384fb08d613c21cbc01702c62ee413c86570f761ee43ba872906b22e1c4e28c6f1ade239c5ff43358c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x10e472e401f803e188433280c10652478c17d824323aa412a00fc0c1025a0ca4087801f1da61fbc4208243047e475416a8831010e3a0c05d807f09c5007e0608329003e074c091936702e9007e23481dd003e0304194814b010e0b3c15c410f930e030419491d5029605c418040c191ae043c7a580c12412075a060c10f024e030464b80128183043c096864f05c62104317877702e602ec060846107a206aa0b9c10f05c604b4327862f024e1fbc0ee898708ea3b8c0c883f71a21049e0878e9902e6049a0d5c89709f6227a0b9c0bb0182119c9554127821e04b4769807f2412138a087c8d7025a043c3108d211cce075a087c127025a043c0e981e92449043e15c8469024e043c00f8329025a2c640b98123035626820b9c12d02e6088415541738062192c9a441278652049c0b9868d069e0da20b9c12702e6074c15cc34f016505ce0968e67099205ca093c2d108d20ae419482fb024e047c096862f03ba0c1c73384e285730ae415f415182a241ca165cb9d183a37dc53e8eb31bf90ae617b82e7025a0ca410f82b903a606ae1c881aa857f1efc194812d13420c0408f82b98c36189c9a442aba3c6092c172823a8553073c250427b882e1d7a132c9270d721c8c15f82b904c9075e264825482ef1ec47848f3282e7117c1ce82a9055504b6224812c8297394c165412d82e604b419487ef06020bec12182e703ae0dc4920814b02ee3baa0ebc1d31ca505ce0968123024e47540438987059e02cc0b98221069e091427141739da60d3a096c44902e60e74110817323ca0bc4453812d1da6051c46b827b008e117c0eb4173865205cc74182f1114e04b446b80c308be0aa402381d7934a335c5b181d711c905ce0b9868f095e0c62178c12325290aae15582f0864720cc5c484f7174505ce46b8173114e0c66096845f05520bc400b82aa85e3117c47442a985520f3c1eb902083af342465a844719d904b62248013073a235c34681730892229c12a8bcd065218bc010926b0026177c3d881c50fde0bc44c382d1048a09340eb8191033605ac2fd88271f76177420f843f06320fe40969181231a0d948c942f191ae1a343c985eb06e2075c0c892a317c22aac178812d231a46542d2912682e7074c0918172863b100c06242df85be3f6a18ccfcf1fe63ea47fd8fc1062b06d4066424584720912187ca010b3a27ba185c3710336184c147430984821b5a17fc61907090566874815920d50bf63b38cd301924122179c2f30af215ec8a842f3a1c615dc87642dfa1c60f1487342d586521a241b842cba3aa0c02154d17f07ba40420b8c68d0652090c0b8836924160d3a0b9c32902e60daa14bc0cb24bd09d685c903504ea433a148cda10712357213dc45f0fcd091619482e30c9a231a096c12d11f627fc677417385f606940b94237846e0912138c625070909865fd825714cd092612b8a6c848b36fc7068505102908de6d98819102903b60768464826327cc5d681311b9508d66c784a71b8908c611884a70b1e372a118c58f1b2d07fe2dd81fe82e305c473c42259c0e13dc6cf4223a2be2244916421d88ae2a5a10bc4fb14a9081627c8be28407313c63384fb18a9049609284fb09ee35020b1c37502c507fe2ea915c83d3186c22e416581920592097cf4b025d078e06d8838828310940a0412b81b204aa08ec0d90239076e07687a483b300c448741a5861a25820cac5b70fa905f601885ec819b03343864167818209820b2c0450f41058e1e28866829f06cc3d441418366143209fc8d31b9904f606f88b0827300145bf412b8846173208ec1b322ad043e10b8418818718140a382e7176902e61368296816b1c4c15b40a5a5d213ec5b78d25026226b204bc6631cd611cc5f3407f85c6193411c83190c5e050471d8b8c80ef0b8c326823906320cc433e406fa5b20f8a028d13524e1011e00b80770b2a011c184806f02c6025c052807f034a005c1a181d5008e00143fb88d702fa046c423866d0cea22e42a0845909fa1e9c0bf893d05aa02d427d8b6916e62a8450b8b2d0956014205acaa3165e26f45a140a580ee16540238017061202d400b806f00fe0294023816304f602e427d8aa112c62da408a8c0f165902e603b804700fe01bc0b18017014a02d413d87f716f62e145518b67143202e427a87bb0f722df439d879d233a0b542dc8f2d09fa091459740b580de011c03f8163002e194c13d8964814b005c02380770b2a0c24002801700de01dc023807f014a46c42a98221066a030c9718f39244a0e1c1cc867505fe0434035823703fe24f416a82510cae1eec3e087750f3a1aa405a84fb090e11b45b440b5970a2d9c50c8b430b722c8c15a8eda814b194c0618964812f005c023822c80ff011c03b859b0755011e03f80770b361e0c087807f0c7201dc2cd806f012e2bbc6c78047010a235c09e404780fe01dc2cd80970b2a36340238017064a192c0a78d76812f011c087807f0c7201dc2ca859b02c601bc25580b5012e021446b80a51b8a2bf463c82491b9102d600b83250256080c08e40a5810a0754002864b23ea0fa422881390439011e087807f00ee166c0528d150c7213cc27b8b09121624346fb90711e9e195c023847d02221eec242873b0aa2153c28784eb0de21bf41068c1d14c647343b281b7030d0296087807f0c7201dc2cd806f014a) (ReplayFast.packedGroup 6 0x77a044c39d038a229c1304049801a009417c861b240a011c31380491471009600f8047001a13a41d78349004a030a028c39104be0fd2012c309003e00346898047075e02243df88b5144e156401682fb004a3da469082550692025c0288587046e08fc0e84051818216d4028823f02f501461d783490b1218c408080510246272c76288bb1ba1048e291824520f620cc29b8a41172501461a4817500a104064fe897f13de2814197894a818308f42c3886305ad025e1a481c5114e0c1c060825d03a1022612c8f990c4e44d41f98083801a344c037c047147101461a48c7503fa0d248a283af09ba052c2cd88cb16a1009631780250f7e348417d8211043e047c04b805103ba473c9108093034e192c0f082a880a300b402840258c9600343138049004a07a2024c511093500960918b3e801b007c006802505e2007c1a4804905aa481432291491a3e05a42e0812480d7317c5bb8a5f04663572024c01f03d900ce6d082491801009616a8025063222d2012c02505e2012403582d51e2600c4019802d167a0df41c3806f003e0d2413583450c361efc69082fb0402051c08680890202020c1f08243026208a41658235041245cc2f39132826304c43c7919d0c2a347c0b4812504463442098c5651a72152411282311bfd020e04183ea820345dc83d810122d215dc098408983ee052c14a84ad031101ae024837f008e0bc47c992ca809301bc04487bf003e22d41788049044200cc135834900d6096e08581738b1e05a2041c2b907e901262ac82ff0b05009600f834900de009402382f100920dfc0b9825b145a0a741d785bb0105096e1ce804882e7007c3178f9304b23da434888b525cd012603782f1003e02243df822104e2117c1a4804902e632aa024c04904b509c62ac8f9305c902263138270810713248bb406f85e20e0c1bd82d51f260224191808306f601bc1f1840308c901ae035822886470f9c21a8e5d07e902261bd845f011232aa0b9c17322c20f3c8b3400d83ba00349244307a2d20f0c8b842f185e20b5418392050c32191c68883f3087e147a0c4c4dd03ee06240a5846d0a921154243431da39e177218cc61b06890c5601e8c1e861f103c1f34307860e0b52185c0bf0bb50c2600281dc85cb117c1ce82e4815b0d24056912f20a609cc88a40ad8692130c8b6917120a61054056430789ce1752178c43d05aa1c1c27385da83db07dc68f822d09ee0cec1d0414b829607b2172c3e30112071216ac0472595052e42b834116622f0a03fc14b00fd0afe2cc859f1b19022692c808922fe0f0c8be42b981de0b5a155c2ab0572364a15dd2631b4907de0fb936306720cec59742918476092a130d165222a0a44155826105730e241c68d4e85570e2c1c68d1c84ab1c640a34245a25e43bc8b8874f22d1030e2ea80c283a307448a2423793fa25fc500894b1b6e28120ebc58f140105d6859815720e505ce1e183bd22c50306060830e824f095c3404101a2da44542d29176818716ec8a440c18b42167c4f640498312164c26e4021818208da00fc021003e074c43d402191ae0ca402487ef0f7a01243f7834f00921fbc08080c3003e0ca417d861b240e00841088127102608ec419822c824f189430d82590dae4a4421c823f07d50406194804905f61fbc0f4406b951e0b2a024c02104320844194801f024e482408085df05a22a540cd826b032205d408f806b1026051400280490d0e03142fd841f087a10fc1fc812d224e422c85590572272019418a406b80d639ac688406b8042049c00f810105a205d4108817300d505d604180190575040609392090202204c00b8245241207fa080c11f003e049c904802105ee087c108862f0c9e075c00280170afa040476482550e2605d463d83e284cf005c96542558b7628720ebd1db0472161c2ac91cf0bb105d6108801f0c5e1d241f4412786521ef4093802108d208440ba821f1a22242413341278042087c10c84690422040400f811f04aa08846888143008e11249a4849d0c6213f444385d50b7609ac09381d70b1e37ec4f784bf1b25049e26b8489076e46248948a990cf61f443ce8127231e1d7c27c8d44824f0fbc6a2812709f24cec6a74127824e3572104c5b7041109f6041824c84ab008410f821108d2047c3a6805102ea095423c8267900e064415c4255803e30cc3178021043e084417b8469023e1d340288813018630140ba851b008e221c0968f9d227209542f18619232a15fc1a7832284ab1c4c95c40518202192c028883683af27dc6cd84bf1c05071e4cc8a008357391c6d44175804208f41218221043218bc0ba80c30892204c12a81ab076a0d3c419896d12d6166c4b441ab8b660d8a0bac46900421d3416781739a220c745dd41719abe3692060c0c10296163c6d6827c8297071c6f584ff1b9d030603f858f11bd01fe0e38e0480430ca476987bd00fe0ca418091e30042091c0608a50825b36d442688f909fe3752060c66d0615008603f91e305ca3b4c2348021003e020c12380c10476189c12c80c5104e10fc1f940c180fe478c30d92070182204c123826706520c048f1861b1da6481c1a780470166066c8198a7b0159049e27d8da080ff478c010861b0612481c0608813008e07fa010c021049e007c8f18ed300fe0aaa087c9b509f6271a060ced303d2478a03fc25907d6)) (q (ReplayFast.packedGroup 6 0x436407590af0366039c7ed80ef21ce109409380c7017e16f42df81c321c207843c2850b09ae3b920f0c12725924b0c30f878b12561224835814d02b601820eecfdb007242bc04580ef21ce049c0a786b102f106f6045806901de439c2128127018e02fc7858f0d054217940f180ab0ede1db43b590af2586476434b87f10e22039405681bd21be42347ed812f20d600e449590e50206027c0a6841b028620b48708311070207d43b441d9891643a20e8c0e101ba0932056cfdb015a42e20c6cc5321d105e63d690e882e7049c077872d21cd05a624690e8825f3f6c01c80ef21ce1094687812781de0496873812187b243a2085c06520d504261ef90e881df03a4077824c80cf05848744061804e417200fc109045a0034090801f00c2080c085878323861c947c687270e8e1ca48ce826f024e0b6c68f8067067648dc8ff884523ce4e4c7ba8f3f05620acc0d984330af21b82085c2d5003e01841018109045a04bc09282b502162b4c00f806104060424116812f024a0ad408585ad055e1a142fc85b5001a048410088451a3d04be0308203066e019a092c06104060424116801f06aa1d1c39d81250466019a084c017025d018602380608173095c053406183ba019c03092cb05ba34443318179003e1a240858d1f024a095c05383411d9a08b2030c0610f05029e2dc832106ce198430187d7190501869659209045a0b6c03380610682347a030c125003e081c12b8762803f018400f8d110cc60b54471810b065a1a244678783186605ca030c2d500c2007a044c7d10382047a030cd1104220182033c1d101122fa2030c10b00c2076403380a7195626a410a40a780c2165c0b440618c8a018499088b30b1101864a1800d00c226ec053862726d20bb41f981f903c1029e4a180611376019c322862b0212029c10d86d8814f04244a1806100ce1fdc322800d0cc618ac0928783021608b40908d1f0a9618fc16d85b9017218a4517846b014e1ecc365828f0f561f443cf82af0bd24b3c33d933b0a4e104c62a40b99376191419980b91809018610b80610213083c923406180ce1914199862b00c21564779818d006a276405cc0a724f202e2030c3330cc618a45178109014e086c57192c110c20a3c03088a4842f003410b81d905d9085e32292bc842b096c3c14211803e238c3318d1084132e3c18d42058916081208dc0590126102c1f0934102360e7454190f4840b0eec491875d0ae6134a0ffc377082e0ffc32c809e8203040458a408f811e1e320fecf2710ed07ee1bc87e883ef170c1fe41ed8bd2104c2d341e994c2101c29e41e1881210f42c341df844e085401a412d808e04b20eec00d0241074627b8204838b081c16e879680af015c730869d051a46d20e1c41b23760ee20d5c03b1261069e06d8263238106569409269092210bc1528916831300fc03a895d01a242c2012c28b004905ee18581e482eb0454580415191ae482413341238c32048a0a5d0e3085e43aa0a3c64f05d61be2091c6230c4e19fa080cb250b1e2c7200cc085001a1934091801902020b4495e8fd720c20c3a09fca4d040e2b52098cd63071e36a2097c9432595049e0908207003d048e3268239067e4c1c4ec8100823f1c9c39d825311a22a7200fc01f042e2992080c23923f103c617081fa818706e421540c1855a09a2055c0d90945025e7d783ac8103116404080f080c3029c030407795061102035c5ad1bcd009642f871a803f13e47c3400d801a01ac01282e3003e192c11c92f080d700347a5802500ee0032012c00d1286003404b80252596216451c4025812e4b2c317801f012e003441582e306623a0c7a58ded021a1ebc1008211144e0094035845717de05ac1f5823f26ad01ae087806b00a207fc7628dd1027e12b415a8c011a3a36846d4819518fd00960128a3901564b2a012c39d0186229c88d8033004a03043ca865d090e11b402840c385560b22012c0251c3503062b28d390a923892056c03d0fd502ae47f855d10a5029617187be812f005c006408989f62fe2041cd9b09f6355a03dcd9309f6353a035cc7109f6317a028cd2d09f635c2024c2791ba100b615582bf0b3202aa012cc2904ae2a1a006c3310092088410c800d004a04bc04b8255144e087c00f8349008e1a2c04484e908ae0ebc03d8051005a0bec38d82e72442043c0a8823f048614f427280ad12ca3b1414c8eb6805b00940448049043e086403d8051012e003427486510442007c3178047075e115c0978255042208041a4811f05ee4ccc11f82431bce17ec33385b5063a00b438981ab1c7a28e42ff8479145e0fcc2a384fd0d061f443c8873b00d621cc052856521f60c5a035c06b17e501ee00f800d004a011c04484e9075e115c0248221043204bc04b825506921a2c03d82fb1d4a0b6412c86d70b6a174c11f8a7902a213f44bf89fd13222814093894a80f7009400680890092087c10882f7010601ec0c880c10a2600140e140c192362424200407b88ae087c108807b1ef624242898c0d018a101413e4089801a00940248221043204bc04b8a27003e1c1c1a48047075e022204bc00d004a145400f800d1c7e012411081c5008e0ebc1a4839d055644f2024c01f069200343178025008e04bc345830105f2189c310861b0d5e1f8c90281fb075e0124044830900de2fbc0c883f706f6) (q (ReplayFast.packedGroup 6 0x53407d800d0db5001e00681288003016c00590eb000e42bc07790e70a5e109409380c701160504225876d0ed61dc48ec8571023a027c00080430072053c85c8fdb0486436415880a2800f001c05f897501d640d486c81d101021b0405f8975206a03947ed802301de439c3e786cd21c23b9487240818102417405f8975206a03947ed8127258624ac04bc15f21d1020600590eb032242340dc8007017e25d481a808b01ca3f6c01c80eb21b203bc873800b21d6109409382fd0536184c867402389ae03bc873800b21d604bc04090af01ca008c81a800b015643aa040c0ef21ce002c8758425000e031c29781b3012e437c040906b0142142430486fb0396055c87440a1801605a48754097801643ac07790e7012e04741a990d901ce06347ed4097801643ac0d980ef21ce14bc21281270de61bec3c085fd0a161b4c33c85df10c643b2011c0ef21ce002c8758425000e031c06e80e101be3f6c86c90af00c614bc011808121be02cc1a9829f023a1bcc3f8853f1105020608281b3034a0c3424481430a12053430486fb0395008e07790e7001643ac06f90af0a5e0374063906b112621f437b92c3012d002e05090e1000e02040c790af01fe049c07790e7018e008c07380dd21b240d420d87610d861b1c2b885fd001643b40fe90df06a6073429990e88047008c84680a121c2001c040818f215e03fc09380ef21ce031c7ed81bd031200fc3d186b10d6e29d481a80370ae203840e590d90a460d4c94390df09ae06940c380ad81f241aa011c0a121c203bc87380231fb606f43d1805a8047028487080070102063c85780ff0c4a186c09380ef21ce031c7858f0d01ce037486c9035008a106c3b080ad0d861b1436385710e4617f400590ed03fa437c1a9829f039a072415e814d088a008c0858182814343a40bc80a11fb6037481a80070102063c85780ff01de439c3ab86fb0bfa06c405d837b21c6439420a812a836303bc8738179031e42bc003808101fe14cc0508fdb01ba40d407390d903ba1df207fc1b1035e437c0d2906a8177037481a80070c36189c05d8f0b1e1a010c02090b920ba03fc48e4179831e42bc04080070c4a186c7858f0d029a055c011906a8143063c85780ef21ce01c40de817920d606bc05090e882f3001c04081a521be063c0bc90ae831f020400386250c363c2c78680e51fb6063c05d80bf165643644ba903501ca3f6c09386cf03bb001c0e8c26f04ee09cc85c90cf03e609aa0decfdb0102001c312861b1e163c340c7c14d00460562056c0070c36189c785826f04e602b20b1c191215d02060b1808121c5062e874815720d5020604090e101ba40d402280ef21ce106c24487870eb247640de41638912020487080ef21ce3f6c871803f02c5020607790e7010203c621190e2815b03c486740a18a6602b404bcfdb024e4d32040c081000e186c31384a1000e0c341a740818912049c07790e7017e02ec86f80a1206a020485780e516563f6c86c829f21d2025c0db908d21c6062c49586b124d221d463283730b0243920c5c15f0322417204bcfdb0072022c09380c719a5020686f81c102f23f6c0738053016643a40bc8fdb01ce43641a9829f0362028481a808b0912001c09380ef21ce02ec2998081029a05740ab905d20d6062c8718b8f00d20dcc04b408181160a5c440887101021f6a0bcc1b1014240d409380ef21ce00e4874853302c31eb4056c6b70ae22f62050c0ef21ce037407080df1fb6436485783530362063c8744007800e016e0e89034800f43a407790e700b6438400384b321c5001e0a080bb017e02b48578b2b21b2001c7ed81270141016e0a080bb017e02b48578b2b21b2001c7ed812700b60286177806184de09dc13990b9144e433a02dc141017602fc03080ad215e2cac0038fdb21d203bc8738f0b1e1a05340ac815f20ba009c07d8499092e1c4c02d80a121c50506077841d21cd02b60038fdb007243a4030812701de439c29987ad02c21acc35b91d90ae2225484680ad21c205e420a8140815b001c7ed90e90072049c3d686b323b203bc3b090e6800f438c06e903521d2018407790e7015a4384003841525264392003c0ef21ce108c07290af01ba40d4874812702561dbc3b692c923b21d5482e81bd000e0eb40e1c489091e41ac0b68026837b037481a8179818e027a056c0e5215e037481a80ef21ce031c20d8045025639143b640a1a1b242e40569317014105ce84681419d964392030c0ef21ce43ac030812f8a5643a2030d0eb21c6074481a8061215e0394055c0ab025e4392055c0e51fb600e407790e7084a049c77680ef21ce02fc20d927f21c10186045806901de439c2128127018e06cc03080ab25a205047ed80e70bce4362030c06101de439c212812702f23f6c07390d90536433c0b9876f0eda4b249af91d9037a43941bc841518ca0ffc1fd8491211a135c91c906a837b03bc87380c7037a028485c8a2704de028a0dec41b14420dec870417981de439c2128127018e05043b7841d0895050601c8127258605e2030c06901de439c2128127018e43b40de90d901d6039c8578fdb00c243941bc841508961c743b7876d03c24d7c0fb4061a1da06f486c80e71fb603ac8578069024e03bc87381dd03861b4c3b7876b258607843c0892b0b9605040a6889302b6122403041c3837a) (ReplayFast.packedGroup 6 0xeb463285750862439438b90ec814b24ac064879a812f49a494083ad002204d2027c0d9001624ac35986b723b215c4387889502e5001e07d804f02da001a03fc707237901f629990ae80d701ac98989ee80d716440eb40638016146c4e690ea809b0014014c001018900960b6840a802b0f24352892a801700040a6800b215e00947ed90e902b2057c82e81cf009a00540f2920909910056006800b215e00a487380251fb60564874815f20ba05ac0a680fb032248ec29b90eb211a005481a8039019240b46ef90e103fe21ac872404d801642bc0128fdb21d2057c82e819100d6436400590af004a3f6c0ac802921ce01342288001166a433c14d853721d6148c874815f20ba05ac24481cf002a40d40648063029a3c2c786908d2476030c872817d10d501367868f0b0002053400590af0052439c00a9035004a3f6c0ac90e902be417403590d900fa05ac0e7864f009a002c85780251fb643a40af905d000205340ac8191211a07940b581cf0c9e03ec00a90350072032401490e71e163c34186835d17c22aac87291af21d607fc8708ddf016a15a4052407d876e03242ef845708a6079478283510d1a19dc2f58b3504c901ae00590af0052439c0a680011e163c3403584570be617d48d281e480d7002c857802921ce0534035845100fa2cac1af800d0666251a03ec02921ce002c8578537004a3f6c0ac90e902be41740b5929d039d01ae00590af004a3f6c0ac90e902be41740b581cf0c9e00a4873814d0f9201367b0816701d9010e0a88148804b00a4873802521d2053420590e10002010c82e815320d60134043801b028a050c71f90e90906438c1dd8017198d0136874802921ce053420590e1008641742418025001642bc29b90eb0a460edc871848b12461d742b9806a808700a4873800b215e009429b90eb21d2053420590e10322003484690e30372248c3ac86db205a49bc07980fd10d602cc0c340258052439c0a6800b215e009482e800d000a1b6c07d804311fa26ea021c02921ce46b4874800b215e0534875849d015246fc224868509ce01fc0bd82f2804b00a4873814d0816043400590af21d2054c83580011e0a1fe48708015206a06a4081939d105a4824244929f0992135c23983b71d92438c3ef827b21c9005600590af0336417404b8025001642bc0c9908d011a066c82e80f7033e00a4873814d00023bac026840b04be0edc87090e921c6120c0348375002a4a1486c811308ca01f421c85e321d9009600590af033641740cf81930052439c7858f0d0a7646dc874802502be3f6c0268289048d00a6014800b215e066c82e8043012d02ee21e90e4808700a400590af0336417405d804320d6054c87440bb8052013400590af1e163c34033808185120d8a033d0af21c6108c03490d903264234046819f0336179c033836121be06dc14f81a680cf091c7858f0d0049010e014814d1dd6002c85787f909d2148c00683b7033641740c9908d21c6108c049844321d2010c244923b07c6019c3ae92c90ae61dbc39690d9010204542628b0701764984179808281772f1c38f90eb0167138487240818a4601ae02384ce80cf438c63283b321ca21441794043829a002c85787f9029205140188029029a002c8578eeb03363c3487484e9001a4174871844307c6005c017853921d6122c0ba8d70805f04f44f14029805241ac0359035001642bc01790e902b2054c7ed905d23aa0edc021834721bd010e871848f000a019c03280cf011606ec02190eb178e43b417987b72592187a021d0e3019e022c29580430e3e439420a924e808743b417985e1018100be00590af24ca0c4a014c06b001642bc014816b20ba025c0a6800b215e05140178149105a05ac12190e9128606a4199870b04ea3b12014d035001642bc0a6804300d6050c0148067019e438c034800b215e05349ce908d028603cc017834721be1f1c13690ce80871224035804321c240d400590af029a193c0a3808120ba0104002801701762cac3e48e3f21c602cc1e192bd1282020c872843d05e502ee81a804321c2020482e8041028e12240a686ff05d202ce002800121c60f0c4a090e5176e014c7ed890705e602ae21e8798812f025c7ed40a19fb600e4244844306f6439487182df1281020602190e1028e01ac00590af029a3c34002808106fa0dfc4808dde81030174932820880d74364126824700d641ac00590af00864384874815320ba438c2118069029a179c0069035032242340da80cd219e40b44f1856721ea289a03ec1e500fa11240e3406b808643841268001029a4cdc871842321b2179c123800b215e43a40298081001a40d422180a120ba010405585690ace084c87a83f10206028c20a90e500d6079422483a700fa071a035c4e900d61c6c024866f120a07a2055c14d00864384006824d014202ac0998144815740d402190e10102438c82e8041048e12244a090e506f60bd2051c0cf0582027a050c05301f604a2040c14d00020edc99b405b87b643a2021c3cf206a016c7ed873500861aca02dc05b206a090c85c841b01021d4c1ca837521c50206360876080cf109c21290ed178e43aa02dd0350836033c86c85e701e211343b68043a3b21d82005c00b0315005612182812172433c025856303d60052011c41b0725002e005905d02ba43a2005c0671fb6)))) (q (q (ReplayFast.packedGroup 6 0x139477290e100064174005804320d603d43a186d524d2323487140438052010c87540298072439c020903521d2002c2958193215e06cc06c81cb0dee1a8c1ec80288087139491c404180720022014c52b0006417400590e30916483a011c92321c5004600890b904ee436404d80090006000401180290be6092c0298185073900a6137866905ad008e01480088023003c04d8011004500a61f0824a8047000c82e8041001e42e4876802321b2010c1638029054e492c86740438012002c3678fdb07c2117a014c00900161b3c7ed800d07c242e4001905d00820b44163924b219e00a42af870314663af2014ca311e163c34522813f0f2601b419c834b21bd008e13b82a10bc623b2007c00320ba01040078fdb0486436401190ed0542178c03088ec8047001400484390051003e0028009001601c449586b124d24be486c87d921da28cc87281fb21c5002602e824d00ba3f6c873805b00ba015c1378fdb0046003c02f800320ba011407b908d012a03d4835800901e6010c87380cf0082002c00080a51256105496190e506f62edc2c081f121d6433c212804b215e02ac1af90ed21be06fc047405d801e000c82e804501ea41ac07b908d01e6010c873800b048643642f3805d024229ca02ec085105a050c78980171401003e04d800f002309bc9258274801f092c85c800320ba011407b908d01ea41ac00780110046010c87380cf0082002c04e86c125921a7c351820b041a044402e8c1121d20f64539859b02de01f426a405d876e0214871882d091221d202bcfdb001601ca022d0e7083a439c871842321d201141ec80cf000641740208001013e1b1c2fe844b0a56208c8754045a1d2439c067800320ba010400590e5082a027c360869b02320f64001905d0082439c87490e5082a033c04f86c70bfa108422584a71282438a011d0e721c20f3c87390e10016000c82e90e90ec21b0434d80cf09061d0c00880228087439c067800320ba010400590e9008643841e684830ec2008c36080111c85010e87485df21ce033c001905d0082438c1e0842301461054872837b008a42bc02b92c721ce438c21190e90782177c00590eb0a560b342278fdb0ed6065483590230085015e87385df21d2438c211800320ba01041e080a3082a43940678056808b108c001905d00820f04051841521ca033c0058533060a1dc42b881cb112a06cc0224057a1ce43a487183c1084612242ef800b009a43ac295844f0ede1a8c02ac04709a5013621d804c809f000402c837b074a02643e59293081a16c44dd81df00ed012e297804e808b42342c090ea808705bc02187f8807300045f0402592464b7c3a14015878e43a2001d0e9003e000c81a800b002a438401290e7033642bc0cb908d035a148c06c81cb0dee4b0c4ae8fdb2592438c0e18786804b00548708003206a066c8578197211a06b400f8523001600947ed80d103961bdc9619338804b438c00a90e106ea43a40348003206a066c8578197211a06b404681a100aa007c0008f0b1e1a4a2c01287b5050e0a048da90b9219e43ac02581eb12461d64276800701590096137852300163c2c78690d901ae072c37b92c90d3e248c8758057236a42e4142804b219e07ac3974015800640d40cd90af032e42340d6801f002a009408d8fda804b438c291800b01a2072c37b85712586009485c903f079243a2012d3411e163c34368828300ae4364867814b126d00560019035033642bc0cb908d035a007c291800b21ce03640e586f7258600547ed82df2699005687390e30846000c81a819b215e007c291800b01b243a41e080248007007c291804521c2000c7ed8015215e00e4873805b009f0324005892b009e1adc8758571109d00e601c908d002a42bc0018fdb21d20254005800121c60f2449586b30d6e47642b88c5321d610dc59a822f219e1bac86c4039802a42bc0018fdb003e148c00588950dee4b0c084892a802b000c7ed8039008a438402e801f001607540c8819d211a019483580fb02d6122491d801521ce028416f80a5082a439404c8a610efe04a458c82b6802b002c20390e921ca00548714065801606d4032853721d643a43ee86dd24de3c7c26b84e1080e4392032cfdb0a46439c0da80390192002c1ee80a51256105435886bb21ca00dc2fe8f1f09ae3b94428841f21da17842274003803e002c874800321ce0194857819123aa42341db90e3000a108c003906b091e06d407c91d30dca250417980bb11a9019600190e7003e011487080a921d2148c00590e30782108c012c025000e41aa012c1af10fa123c04b86f28007438c02290e1004a41ac005801f0a4602a41f091d5215e21f437b8ca10de606bc032800111ae43a40458f0d091e04d447b8003211a1df40cc826f073e0e741bd887921ca118c21484390d2e0b5c87682a121b102a606780cb21ce42bc0ea840a808b007c291800b008a033c06590e7215e14dc87490eb21c6011c1024045a1d202a483580450166423400f852300160f543d181651256439c87286b7086a15c444a90af0a6e073c0b5864f0702126a022c0a920d603ec0c890af21c60eec022841721ca001c7ed886921d613949104045808a002c05280b3800e3f6a054c0a9091e438a054c0b30eba02a487140b3803e148c00591d10ae223dc43e8163211902a61ba83bb0762) (q (ReplayFast.packedGroup 6 0x467a38f490796000479880d30c5a19cc33586710c5e0bd41bd8f4d0356294c011932b205a1aec0a68934801f003c0008f311c923d7447586b124d20c7c7a4400f8002093421c800f002e00442eb4017870e0fa4071400f83de3e64007823b002315d40008f311c923d247a6803f1205003e316862b047239d47a6841723bd000e1e58f7c8003004400080310c5a183c305862b00063dbc1eb8e51048216240074011800200c41e383bd1ee6000e5878001800a18ac00c80010056004400b8003048200e200bc0190c56004e023810e8023000431580191dc20edc01580431c92000c068810f2696005c35b81490ae23ab4009887c80073b84339866b0ce2392401d815b004e008a000c60f0c1603ac06280010aea3d242c49227047a090421c843d1dee39247a883151e99000607580190c56011c062841f076e020c0108001047a090477b8e4900060b4434381e51ea2148c39b80d526f20072001c02b0c5a19cc335862b0ce2000c4968023033606440b58e751d8e3ab449386b1006e13cc00840218af63d2200ec44f0896177c27d892c8033021400c801f08a20faa00cc01f1796277c00c82c505ad00662ab801916060a8a00cc2d1010a18b4315801d0032005c0418f490aee17547ae401d859e0b0c168802b0c5a184401e801d17c208bc1f980211eb100761f3801d0c5a18bc8308290807b00ac307860b0c2215d42c49227047a1f6421f882707e600f472f8f851e023e5c18a8f8e807b18ac096403b80763ab2015c02b00820114025823d1dee392401e85750912183c7a4907f120e103c7a8404b8056183c3058588808b00ac021c60f0c1609042c4404185a2010c020834c808701047a1862b008e0eba020d0b7005500ee72481551dc100ae002802b0c5a18ac2718bd7003d00ae015862b00733d24000857b006b011c041402b848208f416382d3005608ec7aa8e49006a00141ef8bcb006100ae0158c0d24ba00c46988176806b3bdc0028017097649740624031804a011c057402f84a241d2016c04718e100a664180891af90096274801e80473a3c74886768037235c00f400380360034001811505764a0c970401b80d627d44f580158b36020a009c523003d00460da8f1e801f0edc016400b803e0026005868b00121512005c5ad0d16002c29b80050bed002e345853d0013115c274801280074aec0804001801e42bc01290e50006417400590e3085200540088001001205bc20590e121d2120c77789b90eb23c4c92689c70e86005c079811680133f6c084800320ba00ec008802521ca438c005807880030094872801121c60494632875d0ae60004291800b00aa43a2000c00f215e002481a8193033e439c00a8f0b1e1a000406a80db1fb6436496080810ff1000601290e50022438c632932b0d76003c8578009206a067c0c990e7002a000c82e800b00024e147ed92c10ff24a2c16180668023008c7ed8489001e42bc00a90e321d20f2424590eb0052006c0a281d521c600c47af903521ce016400890e08053438c874848b21d6008c7ed8489001e42bc00a8029005e07540a4933f114d00be87190e9079200bc00a81070006417401d800f215e009487290e306f201a4048800b006240d404981931ebe423487380f701aa004403a90e10d620df427581e7006900be874800f215e0004257807f0a3600244038193206900a687190e9091643ac0118489001e42bc00a8f0b1e1a00a401781d3029220b4091880700c500be244802321c643a424590eb00520054012802f149e37bc1fb90e9091643ac244851a805f003c85780150002122401190e321d2122c875802903ca3f6c1e4800320ba00ec01290e506f201a4048800b027600bc01890350126064c84680f71ebe439c1f280d506fa01d405e8034805f438c874848b21d61224017903500633d7c004402f801e42bc87190e9091643ac0118489004a064c1fb80b707d500a600790af002a3c340ea85370a72051400483e5006240d409e83a48047122400790af002a438c0008f0d02de05240a2801b0062021c0a887f921d2122c875853903b60f8c004802f20690056871906b15e641ac01290e521c6008c00a8c648047000c82e800b0eba474409b923506060d3c86f4011804a4394214800b12ba035435886bb111a1a542fe8411152602c42db84d70a3243b2007c011001e439c8718023078243a2011c02521ca0de4964800f21ce00e443a4011801e00a4873852f01b206cc00586f70395003e87480230ef6000c82e8029001e4384241852d001600441e984d08047003c870802924d2008a01cc1d90051003e87190e9078e003a008c48b21c5003e87480290366000c82e800b0a5a00e47ed805307c2003c0e580cb002240d2007c6f523b2003c001905d005206cc29680391fb60f84029801191e6024c01282470fb20a0475e926105e633ea007c1c1000640d40d18095001e000c82e82932172004447787d921b100e601d81608053009487280290852438a014d0eb000200a421b8b35219e43a401290e521c60de400283c7164208bc8768ebd22b60bcc86c8e390bc61722014d0e921ce00048758009206a024c59090ed0242438c01290e506f2178471c92c90ede0c12012c04d21d643a4871800320ba00a484680f7008240d40058025009e4382014c03921ce43a401490eb0876) (ReplayFast.packedGroup 4 0x13ec01d4055801a0132002c3f70009014e23d800480a3198c002404b98fe012a027c027009b13ec01c402d805613ec0164031840e00ea012c02509f600c2025c7f70069011e02381708093011c03d4045808e04c2019c0470065010e02380508083011c9c0403f808e231201ec0471a3900ee0238a5e8073011c5734037808e34b2018c0471ab900ae0238c5e804f011c57b4025808e3682011c04714d900860238d62803b011c6d44019808e2fca00bc047180100462008004801f09fc00240078b720d5477e87470e96180c3ce86a903d9000600086ae800b00940374003871a00c2000c6110c56182c00180051eaa00440429227000e00440018005000219c433585f9010a3d5431580491eba178c7984007891212844f480071d3a3a5409c800e802300c47aa862d26a9003e2bb8082800b007c0078005000619ac2a2853d01ca2c82007c00f000a2c0a007c439000603a4231862d0c56003c22b8031073a3d1c02382aa8007000c008822b0006003e00093588007003c00183eb0061000e31683b70006393c00780031cae0f3472d4003801e0f7400140158b1e0052007c00f0002093a008c62d0062004472d8f81077e0e747b94011806218b40088e510776393a008c0310c5a0f5496e400f801e39247a480110aea15dc7ae84390bad))) (q (ReplayFast.packedGroup 3 0xb4000804f00b60ce416e80b900490006023801f0002000c018802280070004006802700120124001800b002d0006006804d00060164004804909f60144000803b001707140124003805a003400180270062008c00e801704de002c024820700663dd2001c055000600c600f80510001000e018805700160124022801f071e000c0258013022a465c395865b00ba0abc19e801880bb487c01285b5186a0062018c38704024abc024838f0061012e1c38009043a0172015c02b0cc21f5c02540538b62188c02987ed179d004600292c70021013e006804e8043008427d801c80bb000c024405b802e016627d801880af) (q (ReplayFast.packedGroup 2 0x70408f87d118fe320c01a863d001e00da003c4fb000b001402480010b7200b40018027002e008c0208333003e005400780430c7a00a2002c02d000600040028027002e00f4011804105ba0ccc2d88007055e00bc0534005800200b400184fb0072006401f803b005624fc0bf85b100a600447d080048007) (ReplayFast.packedGroup 1 0xf84e9003600840068025005a000c0008005000e00e400c803b06720ccc00f80090dc606040bf810d022a20fc00940098672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36735 : (runProg 6 (evenMask 217) (s36735,get4 s36735 0) p36735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h79 h84 h87 h92 h93 h99 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4236,(R (R (R Z6841 u28 28) u92 92) u99 99),(R u1 Z3 1)⟩,⟨Z864,Z4901,Z864,Z864⟩,⟨Z1897,(R (R Z5549 u93 93) u106 106),Z1897,Z1897⟩,⟨(R Z2930 u116 116),Z5844,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z185,Z4441,(R Z7268 u108 108),Z185⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u46 Z2149 46),Z5627,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6092,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4636 u117 117),Z7634,(R u65 Z422 65)⟩,⟨(R Z1340 u92 92),Z5388,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2404,(R Z5701 u127 127),Z2404,Z2404⟩,⟨Z3491,Z6390,Z3491,Z3491⟩⟩,⟨⟨Z615,(R (R Z4825 u93 93) u127 127),(R Z7812 u108 108),Z615⟩,⟨(R u65 Z1703 65),(R Z5467 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z5768 u106 106),Z2657,Z2657⟩,⟨Z3750,(R (R Z6638 u99 99) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4300 u117 117),(R Z6874 u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z905 84),(R Z5222 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),(R Z5569 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R Z5861 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4486,(R Z7363 u99 99),Z270⟩,⟨(R u7 Z1139 7),(R Z5316 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5651 u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3326,Z6172,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z477 78),Z4683,(R Z7672 u99 99),(R u78 Z477 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5412 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5717 u102 102),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3547,Z6460,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z695 78),(R Z4845 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1761 u102 102),(R Z5490 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2683 52),(R (R Z5784 u106 106) u117 117),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3806,Z6708,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u117 117),Z6981,(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z5249,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2024 u99 99),Z5590,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3032 57),Z5976,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4544 u102 102),Z7511,(R u71 Z326 71)⟩,⟨(R Z1208 u20 20),Z5345,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2256,(R Z5667 u106 106),Z2256,Z2256⟩,⟨Z3375,Z6244,Z3375,Z3375⟩⟩,⟨⟨Z535,(R Z4770 u93 93),(R (R Z7735 u28 28) u92 92),Z535⟩,⟨Z1566,(R Z5432 u102 102),Z1566,Z1566⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5734 u102 102) u117 117),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3596,Z6532,Z3596,Z3596⟩⟩,⟨⟨Z758,(R Z4863 u106 106),Z758,Z758⟩,⟨Z1823,(R (R Z5511 u93 93) u106 106),Z1823,Z1823⟩,⟨Z2836,Z5800,Z2836,Z2836⟩,⟨Z3862,(R Z6760 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z87,(R Z4404 u93 93),(R (R (R Z7133 u28 28) u92 92) u108 108),Z87⟩,⟨Z1046,(R (R Z5267 u102 102) u127 127),Z1046,Z1046⟩,⟨(R Z2078 u102 102),(R (R Z5607 u102 102) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z6020,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4584 u106 106),(R (R Z7589 u28 28) u92 92),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),(R Z5368 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z5684,Z2310,Z2310⟩,⟨Z3427,(R (R Z6310 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z564,Z4800,(R Z7769 u99 99),Z564⟩,⟨Z1642,Z5451,Z1642,Z1642⟩,⟨(R u52 Z2564 52),(R (R Z5751 u102 102) u127 127),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3651,Z6572,Z3651,Z3651⟩⟩,⟨⟨Z803,Z4883,Z803,Z803⟩,⟨Z1857,(R (R Z5531 u93 93) u127 127),Z1857,Z1857⟩,⟨(R u52 Z2884 52),(R Z5822 u127 127),(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4010 u106 106),(R Z6811 u99 99),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4252 u127 127),Z6850,(R u1 Z9 1)⟩,⟨Z884,(R Z5197 u102 102),Z884,Z884⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5553 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5849 u117 117) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z194,Z4452,(R Z7283 u108 108),Z194⟩,⟨Z1118,(R Z5302 u127 127),Z1118,Z1118⟩,⟨Z2189,Z5633,Z2189,Z2189⟩,⟨(R u126 Z3303 126),Z6120,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u127 127),(R (R Z7643 u28 28) u92 92),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z5397,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,Z5705,Z2423,Z2423⟩,⟨Z3503,Z6408,Z3503,Z3503⟩⟩,⟨⟨(R Z623 u14 14),Z4830,(R (R Z7829 u99 99) u108 108),(R Z623 u14 14)⟩,⟨Z1723,(R Z5471 u106 106),Z1723,Z1723⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5772 u106 106),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3756,(R Z6652 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4316 u93 93),Z6911,(R u65 Z28 65)⟩,⟨Z910,(R Z5228 u93 93),Z910,Z910⟩,⟨(R u7 Z1990 7),(R Z5575 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z5866,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4508,Z7387,(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),Z5324,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,(R Z5655 u102 102),Z2244,Z2244⟩,⟨Z3335,Z6188,Z3335,Z3335⟩⟩,⟨⟨(R Z490 u106 106),Z4697,(R Z7684 u108 108),(R Z490 u106 106)⟩,⟨(R u126 Z1539 126),(R Z5418 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2458 46),(R (R Z5721 u102 102) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3566,Z6476,Z3566,Z3566⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4849 u102 102) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1773,Z5496,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5788 u106 106) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,(R Z6727 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4377 u93 93) u102 102),(R (R Z6996 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5255,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2048,Z5595,Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R (R Z5990 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4556 u106 106),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u7 Z335 7)⟩,⟨Z1222,(R Z5353 u106 106),Z1222,Z1222⟩,⟨Z2260,(R (R Z5671 u106 106) u127 127),Z2260,Z2260⟩,⟨Z3382,(R (R Z6256 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z544 u79 79),Z4781,(R (R Z7740 u28 28) u92 92),(R Z544 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5436,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5738 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R (R (R Z6542 u28 28) u92 92) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4867 u106 106) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1827,(R Z5515 u93 93),Z1827,Z1827⟩,⟨Z2842,(R Z5806 u127 127),Z2842,Z2842⟩,⟨Z3868,Z6770,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4412 u93 93),(R (R Z7192 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5272 u106 106),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2082 u102 102),(R Z5611 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3199 126),Z6040,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4602,(R (R (R Z7593 u28 28) u92 92) u108 108),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R Z5372 u102 102) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),(R Z5689 u117 117),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3437,Z6328,Z3437,Z3437⟩⟩,⟨⟨(R Z571 u28 28),Z4807,(R (R Z7778 u99 99) u108 108),(R Z571 u28 28)⟩,⟨(R Z1654 u92 92),(R Z5455 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2605,(R Z5755 u106 106),Z2605,Z2605⟩,⟨Z3668,(R Z6588 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R Z4888 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R Z5535 u93 93) u102 102),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5829,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4044,Z6817,Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4272 u102 102),(R Z6859 u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z5202,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,(R Z5560 u93 93),Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z5853 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R Z7325 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5306 u127 127),Z1124,Z1124⟩,⟨Z2207,(R Z5639 u117 117),Z2207,Z2207⟩,⟨(R Z3315 u127 127),(R (R Z6132 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z450,Z4656,(R Z7653 u99 99),Z450⟩,⟨Z1386,Z5403,Z1386,Z1386⟩,⟨Z2428,(R (R Z5709 u102 102) u106 106),Z2428,Z2428⟩,⟨Z3519,(R Z6424 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z679 78),Z4836,Z7841,(R u78 Z679 78)⟩,⟨Z1732,Z5478,Z1732,Z1732⟩,⟨(R u52 Z2668 52),(R Z5776 u106 106),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3776,Z6664,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4328 u102 102),Z6950,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z5235,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R (R Z5870 u117 117) u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R Z4518 u102 102),Z7418,(R u7 Z309 7)⟩,⟨Z1184,(R (R Z5330 u93 93) u106 106),Z1184,Z1184⟩,⟨Z2248,(R (R Z5659 u102 102) u117 117),Z2248,Z2248⟩,⟨Z3351,Z6200,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4707 u127 127),Z7702,Z503⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5422 u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u46 Z2467 46),(R Z5725 u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3572,(R (R Z6494 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4855 u102 102) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5501,Z1789,Z1789⟩,⟨(R u126 Z2816 126),(R Z5792 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3833,Z6748,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4388 u93 93),Z7004,(R u65 Z64 65)⟩,⟨Z1023,(R Z5259 u102 102),Z1023,Z1023⟩,⟨Z2061,(R Z5599 u102 102),Z2061,Z2061⟩,⟨(R Z3069 u127 127),(R Z6002 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4568 u106 106),Z7570,(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),Z5360,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2264,Z5675,Z2264,Z2264⟩,⟨Z3388,Z6272,Z3388,Z3388⟩⟩,⟨⟨Z548,(R Z4789 u106 106),(R (R (R Z7753 u28 28) u92 92) u99 99),Z548⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R (R Z5742 u102 102) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3633,(R (R Z6550 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u78 Z795 78),Z4871,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1831,(R Z5519 u93 93),Z1831,Z1831⟩,⟨Z2850,Z5814,Z2850,Z2850⟩,⟨Z3882,Z6776,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,Z4421,(R (R Z7238 u28 28) u92 92),Z141⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨(R u57 Z2099 57),(R Z5615 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3204 126),Z6056,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z386,Z4614,Z7602,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5377 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5693,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z6352,Z3446,Z3446⟩⟩,⟨⟨Z583,(R Z4813 u93 93),(R Z7787 u108 108),Z583⟩,⟨(R Z1658 u92 92),(R Z5459 u102 102),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2611,(R Z5759 u106 106),Z2611,Z2611⟩,⟨Z3692,(R Z6604 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z843 65),(R Z4893 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R (R Z5539 u93 93) u102 102),Z1873,Z1873⟩,⟨Z2914,(R Z5836 u127 127),Z2914,Z2914⟩,⟨Z4204,Z6823,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4288,(R (R Z6865 u99 99) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z5212 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u46 Z1933 46),(R Z5564 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2956 121),(R Z5857 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4473 u106 106),Z7352,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5312 u127 127),Z1128,Z1128⟩,⟨Z2234,Z5644,Z2234,Z2234⟩,⟨Z3320,Z6148,Z3320,Z3320⟩⟩,⟨⟨(R Z462 u14 14),Z4668,(R Z7660 u99 99),(R Z462 u14 14)⟩,⟨(R Z1391 u92 92),(R Z5408 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2449 u79 79),(R (R (R Z5713 u102 102) u106 106) u117 117),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3528,Z6440,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z684 78),Z4840,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1741,(R Z5484 u117 117),Z1741,Z1741⟩,⟨(R u52 Z2674 52),(R Z5780 u106 106),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3800,Z6680,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4344,Z6970,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z5243 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2013 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z5960,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4528 u102 102),(R (R Z7491 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R Z5335 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2252,(R Z5663 u106 106),Z2252,Z2252⟩,⟨Z3357,Z6224,Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4720 u117 117) u127 127),(R Z7727 u108 108),Z519⟩,⟨Z1557,(R Z5426 u93 93),Z1557,Z1557⟩,⟨Z2490,(R Z5730 u102 102),Z2490,Z2490⟩,⟨Z3589,Z6512,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z4859 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z5507 u127 127),Z1819,Z1819⟩,⟨Z2827,Z5796,Z2827,Z2827⟩,⟨Z3858,Z6756,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4396 u93 93),(R (R Z7043 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z1034,(R Z5263 u102 102),Z1034,Z1034⟩,⟨Z2074,(R Z5603 u102 102),Z2074,Z2074⟩,⟨(R (R Z3118 u108 108) u116 116),Z6012,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4577 u106 106),(R (R Z7578 u28 28) u92 92),(R u7 Z343 7)⟩,⟨Z1235,(R Z5364 u102 102),Z1235,Z1235⟩,⟨(R u46 Z2297 46),(R Z5679 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3415,Z6292,Z3415,Z3415⟩⟩,⟨⟨Z555,Z4796,(R (R Z7762 u28 28) u92 92),Z555⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5444 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z5746 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R (R Z6558 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z799 78),(R Z4875 u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u52 Z1835 52),(R Z5524 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z5818,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z3966,Z6806,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4430 u106 106),(R (R Z7254 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5287,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z5619,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6068,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R Z7617 u99 99),(R u1 Z398 1)⟩,⟨(R Z1336 u92 92),(R (R Z5381 u106 106) u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5697 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3472,(R (R Z6364 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4819 u93 93),Z7795,(R (R Z596 u92 92) u108 108)⟩,⟨(R u1 Z1672 1),(R (R Z5463 u102 102) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2620 52),(R Z5763 u106 106),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3716,Z6628,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R Z4897 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,(R (R Z5544 u93 93) u106 106),Z1888,Z1888⟩,⟨(R Z2926 u116 116),Z5840,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4212 u102 102),Z6830,(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u117 117),(R (R Z6842 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z873,(R Z4902 u127 127),Z873,Z873⟩,⟨Z1908,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1908,Z1908⟩,⟨(R u57 Z2939 57),Z5845,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u84 Z186 84),Z4443,(R (R Z7274 u99 99) u108 108),(R u84 Z186 84)⟩,⟨Z1108,(R Z5299 u117 117),Z1108,Z1108⟩,⟨Z2151,Z5629,Z2151,Z2151⟩,⟨(R Z3237 u61 61),Z6100,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4640,(R Z7636 u99 99),(R u65 Z424 65)⟩,⟨Z1341,(R Z5389 u127 127),Z1341,Z1341⟩,⟨Z2407,(R Z5702 u117 117),Z2407,Z2407⟩,⟨Z3498,Z6392,Z3498,Z3498⟩⟩,⟨⟨Z618,Z4826,(R Z7822 u99 99),Z618⟩,⟨(R u65 Z1704 65),(R Z5468 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5769 u106 106),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3752,(R (R Z6640 u99 99) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4304,(R Z6878 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z5223 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1984 7),(R Z5572 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z5863 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4492,Z7367,(R Z271 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5317 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5652 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3327,Z6176,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z478 78),Z4688,Z7677,(R u78 Z478 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5414 u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,(R Z5718 u102 102),Z2454,Z2454⟩,⟨Z3550,Z6464,Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4846,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1762 u106 106),Z5492,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3818,Z6714,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,Z6983,(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5251,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,Z5591,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z5980,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4546 u102 102),Z7513,(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z5346,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2257,(R (R Z5668 u106 106) u117 117),Z2257,Z2257⟩,⟨Z3376,Z6248,Z3376,Z3376⟩⟩,⟨⟨(R Z540 u79 79),(R Z4773 u102 102),(R (R Z7736 u28 28) u92 92),(R Z540 u79 79)⟩,⟨Z1568,(R Z5433 u106 106),Z1568,Z1568⟩,⟨(R Z2504 u110 110),(R Z5735 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3613,(R (R Z6534 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z764,(R (R Z4864 u106 106) u117 117),Z764,Z764⟩,⟨(R u52 Z1824 52),(R Z5512 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2838,Z5802,Z2838,Z2838⟩,⟨Z3863,Z6761,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4405 u93 93) u117 117),(R (R Z7134 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5268 u106 106),Z1047,Z1047⟩,⟨(R Z2079 u102 102),(R Z5608 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6028,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4588 u106 106) u127 127),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R (R Z5369 u102 102) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,(R Z5686 u127 127),Z2334,Z2334⟩,⟨Z3428,(R (R Z6312 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R Z567 u28 28),(R Z4802 u102 102),Z7771,(R Z567 u28 28)⟩,⟨Z1646,Z5452,Z1646,Z1646⟩,⟨(R u52 Z2576 52),(R (R Z5752 u102 102) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3661,(R Z6576 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z804,Z4884,Z804,Z804⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z5532 u93 93) u102 102) u106 106),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u52 Z2885 52),Z5825,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4012 u106 106),Z6812,(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4260 u93 93),Z6855,(R u1 Z11 1)⟩,⟨(R Z885 u20 20),Z5199,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5556 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2949 121),Z5850,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4456 u117 117),(R Z7287 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5303 u117 117),Z1119,Z1119⟩,⟨Z2194,Z5635,Z2194,Z2194⟩,⟨(R u126 Z3304 126),Z6124,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z436,Z4649,(R (R (R Z7648 u28 28) u92 92) u108 108),Z436⟩,⟨(R Z1365 u28 28),Z5398,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2425,(R Z5706 u127 127),Z2425,Z2425⟩,⟨Z3505,(R (R Z6410 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z625,Z4832,(R Z7831 u99 99),Z625⟩,⟨Z1724,(R (R Z5472 u106 106) u127 127),Z1724,Z1724⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z5773 u106 106) u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3757,Z6656,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4320,Z6912,(R u65 Z29 65)⟩,⟨Z915,(R Z5230 u93 93),Z915,Z915⟩,⟨(R u7 Z1992 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5867 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4510 u127 127),(R Z7392 u108 108),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),(R Z5327 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,(R Z5656 u102 102),Z2245,Z2245⟩,⟨Z3337,Z6192,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4700,(R (R Z7688 u28 28) u92 92),Z493⟩,⟨(R u126 Z1541 126),(R Z5419 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,(R Z5722 u102 102),Z2459,Z2459⟩,⟨Z3568,(R Z6480 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4850 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1779,(R Z5498 u127 127),Z1779,Z1779⟩,⟨(R (R Z2743 u54 54) u61 61),Z5789,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3827,(R (R Z6738 u28 28) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4380 u93 93) u102 102),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5256,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2052,Z5596,Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R (R Z5992 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4560 u106 106),(R Z7532 u99 99),(R u7 Z336 7)⟩,⟨Z1223,Z5354,Z1223,Z1223⟩,⟨Z2261,Z5672,Z2261,Z2261⟩,⟨Z3384,Z6260,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u79 79),Z4782,(R (R (R Z7744 u28 28) u92 92) u108 108),(R Z545 u79 79)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5437,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z5739 u102 102) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3617,Z3617⟩⟩,⟨⟨(R Z780 u14 14),Z4868,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u52 Z1828 52),(R Z5516 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2843,(R Z5807 u117 117),Z2843,Z2843⟩,⟨Z3875,Z6771,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u93 93),(R (R Z7217 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5274 u106 106),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2083,(R Z5612 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z6044,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4603,(R (R Z7594 u28 28) u92 92),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5373 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),Z5690,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,Z6332,Z3441,Z3441⟩⟩,⟨⟨Z573,Z4810,(R Z7779 u99 99),Z573⟩,⟨(R Z1655 u92 92),(R Z5456 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2607 u116 116),(R Z5756 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3689,Z6592,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),Z4889,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R Z5536 u93 93) u102 102),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2907,(R Z5831 u127 127),Z2907,Z2907⟩,⟨(R Z4048 u127 127),(R (R Z6819 u28 28) u92 92),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4276 u106 106),Z6860,(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R Z5208 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u46 Z1926 46),(R Z5561 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2953 121),Z5854,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4468 u127 127),Z7331,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5307 u117 117),Z1125,Z1125⟩,⟨Z2212,Z5640,Z2212,Z2212⟩,⟨Z3317,Z6136,Z3317,Z3317⟩⟩,⟨⟨Z454,(R Z4660 u117 117),Z7654,Z454⟩,⟨(R Z1388 u92 92),Z5405,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2429,(R (R Z5710 u102 102) u106 106),Z2429,Z2429⟩,⟨Z3521,Z6428,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z680 78),(R Z4837 u127 127),(R Z7843 u108 108),(R u78 Z680 78)⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨(R u52 Z2669 52),(R Z5777 u106 106),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3780,Z6672,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4330 u106 106),(R Z6955 u108 108),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z5236 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4520 u102 102),(R (R Z7444 u28 28) u92 92),(R u7 Z314 7)⟩,⟨Z1196,(R Z5331 u93 93),Z1196,Z1196⟩,⟨Z2249,(R Z5660 u102 102),Z2249,Z2249⟩,⟨Z3352,(R Z6208 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z4708 u127 127),Z7704,Z514⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5423 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2472,(R Z5727 u102 102),Z2472,Z2472⟩,⟨Z3574,(R (R Z6496 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R Z4856 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z5502 u127 127),Z1790,Z1790⟩,⟨(R (R Z2821 u102 102) u117 117),Z5793,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3835,Z6752,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4389 u93 93),(R Z7005 u108 108),(R u65 Z65 65)⟩,⟨Z1025,(R Z5260 u102 102),Z1025,Z1025⟩,⟨Z2062,(R Z5600 u102 102),Z2062,Z2062⟩,⟨Z3071,(R Z6004 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4569 u106 106),(R Z7571 u99 99),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),Z5361,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2267,(R Z5676 u117 117),Z2267,Z2267⟩,⟨Z3390,Z6276,Z3390,Z3390⟩⟩,⟨⟨Z550,Z4790,(R (R (R Z7755 u28 28) u92 92) u108 108),Z550⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z5743 u102 102) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R (R Z6552 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u78 Z796 78),(R Z4872 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u52 Z1832 52),(R (R Z5520 u93 93) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2857,(R Z5815 u127 127),Z2857,Z2857⟩,⟨Z3883,(R (R Z6783 u28 28) u92 92),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4422,(R (R Z7248 u28 28) u92 92),(R Z162 u20 20)⟩,⟨Z1079,Z5280,Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R (R Z5616 u106 106) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),Z6060,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,Z4616,(R Z7612 u99 99),Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5378 u106 106) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5694 u117 117),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3469,Z6356,Z3469,Z3469⟩⟩,⟨⟨(R Z593 u92 92),(R Z4814 u93 93),Z7790,(R Z593 u92 92)⟩,⟨Z1659,(R (R Z5460 u102 102) u117 117),Z1659,Z1659⟩,⟨(R Z2612 u116 116),(R (R Z5760 u106 106) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3696,(R Z6614 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z845 65),(R Z4894 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,(R (R Z5540 u93 93) u102 102),Z1874,Z1874⟩,⟨Z2920,(R Z5837 u127 127),Z2920,Z2920⟩,⟨(R Z4209 u102 102),(R Z6825 u108 108),(R Z4209 u102 102),(R Z4209 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4289,(R Z6866 u99 99),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z5216,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R (R Z5565 u93 93) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z5858 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R Z4474 u106 106),(R (R Z7353 u28 28) u92 92),Z247⟩,⟨(R u7 Z1132 7),(R Z5313 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5646 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3321,Z6152,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z467 78),(R Z4672 u127 127),(R Z7663 u108 108),(R u78 Z467 78)⟩,⟨(R Z1392 u92 92),Z5409,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5714 u102 102) u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3531,Z6448,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z689 78),Z4842,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1754,(R Z5487 u127 127),Z1754,Z1754⟩,⟨(R u52 Z2677 52),(R Z5781 u106 106),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3801,Z6688,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4345,Z6973,(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R Z5246 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2018 71),(R Z5587 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z5964,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4532 u102 102),Z7503,(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z5340,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2253,(R Z5664 u106 106),Z2253,Z2253⟩,⟨Z3359,Z6232,Z3359,Z3359⟩⟩,⟨⟨Z522,Z4724,Z7731,Z522⟩,⟨Z1560,(R (R Z5427 u93 93) u117 117),Z1560,Z1560⟩,⟨Z2500,(R (R Z5731 u102 102) u127 127),Z2500,Z2500⟩,⟨Z3591,Z6516,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R Z4860 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z5508 u127 127),Z1820,Z1820⟩,⟨Z2830,Z5797,Z2830,Z2830⟩,⟨Z3859,(R Z6757 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4397 u93 93),(R (R Z7072 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z5264 u102 102) u117 117),Z1038,Z1038⟩,⟨Z2075,(R (R Z5604 u102 102) u117 117),Z2075,Z2075⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6014 u108 108),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4579 u106 106),(R Z7581 u99 99),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5365 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2299 46),Z5680,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3422,Z6300,Z3422,Z3422⟩⟩,⟨⟨Z557,Z4797,(R (R (R Z7763 u28 28) u92 92) u108 108),Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z5747 u102 102) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R (R Z6560 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z800 78),Z4876,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1836,(R Z5526 u93 93),Z1836,Z1836⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z5819 u117 117),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z3997,(R (R Z6808 u28 28) u92 92),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4432 u106 106),(R Z7261 u108 108),(R Z166 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5623,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6076 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4628,Z7622,(R u65 Z415 65)⟩,⟨(R Z1337 u92 92),Z5383,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5698 u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3475,Z6368,Z3475,Z3475⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4820 u93 93),(R Z7798 u99 99),(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z1692 65),(R Z5464 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2623 52),(R Z5765 u106 106),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3725,(R Z6632 u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z854 65),(R Z4898 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z5545 u93 93) u106 106),Z1893,Z1893⟩,⟨(R Z2927 u116 116),Z5841,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z4220,(R Z6835 u108 108),Z4220,Z4220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4244,(R (R (R Z6844 u28 28) u92 92) u108 108),(R u1 Z6 1)⟩,⟨Z881,(R Z4903 u127 127),Z881,Z881⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5551 u93 93),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u57 Z2941 57),(R Z5846 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u84 Z187 84),Z4444,Z7278,(R u84 Z187 84)⟩,⟨Z1112,Z5300,Z1112,Z1112⟩,⟨(R u46 Z2154 46),(R Z5631 u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3301 126),Z6104,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R Z7639 u108 108),(R u65 Z427 65)⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2413,(R Z5703 u117 117),Z2413,Z2413⟩,⟨Z3500,Z6400,Z3500,Z3500⟩⟩,⟨⟨(R Z620 u14 14),(R Z4828 u106 106),(R (R Z7823 u99 99) u108 108),(R Z620 u14 14)⟩,⟨(R Z1706 u99 99),(R (R Z5469 u106 106) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2661 u116 116),(R (R Z5770 u106 106) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3753,(R Z6642 u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4308,Z6882,(R u65 Z26 65)⟩,⟨Z908,(R (R Z5224 u93 93) u102 102),Z908,Z908⟩,⟨(R u7 Z1986 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z5864 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4496,Z7369,(R u78 Z287 78)⟩,⟨(R u7 Z1143 7),Z5318,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2241 u99 99),(R (R Z5653 u102 102) u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,Z6180,Z3328,Z3328⟩⟩,⟨⟨Z480,(R Z4692 u127 127),Z7681,Z480⟩,⟨(R (R Z1471 u30 30) u61 61),Z5415,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),(R Z5719 u102 102),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3563,(R Z6468 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4847,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5494,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2735,(R Z5786 u106 106),Z2735,Z2735⟩,⟨Z3821,Z6722,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4368 u127 127),(R Z6988 u108 108),(R u1 Z42 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5252,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2038,Z5592,Z2038,Z2038⟩,⟨(R u121 Z3046 121),Z5984,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4548 u102 102),(R Z7518 u108 108),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u84 Z1220 84),Z5347,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2258,(R Z5669 u106 106),Z2258,Z2258⟩,⟨Z3378,Z6252,Z3378,Z3378⟩⟩,⟨⟨(R Z541 u79 79),(R Z4774 u106 106),(R (R (R Z7737 u28 28) u92 92) u108 108),(R Z541 u79 79)⟩,⟨Z1569,Z5434,Z1569,Z1569⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5736 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3614,(R (R Z6536 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z775,(R Z4865 u106 106),Z775,Z775⟩,⟨Z1825,(R Z5513 u93 93),Z1825,Z1825⟩,⟨Z2839,(R Z5803 u117 117),Z2839,Z2839⟩,⟨Z3864,Z6766,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4406 u93 93) u117 117),(R (R Z7136 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5270 u106 106),Z1049,Z1049⟩,⟨(R Z2080 u102 102),(R Z5609 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3195 126),Z6032,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4596,(R (R Z7591 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z5370 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z5687,Z2336,Z2336⟩,⟨Z3430,Z6316,Z3430,Z3430⟩⟩,⟨⟨(R Z569 u28 28),(R Z4803 u106 106),(R Z7772 u108 108),(R Z569 u28 28)⟩,⟨Z1652,(R Z5453 u127 127),Z1652,Z1652⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5753 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z6580,Z3663,Z3663⟩⟩,⟨⟨(R Z809 u79 79),Z4886,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5533 u93 93) u102 102),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2888,(R Z5827 u127 127),Z2888,Z2888⟩,⟨Z4014,(R Z6814 u108 108),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4266,(R Z6856 u99 99),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z5200,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5558 u93 93) u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2950 121),(R Z5851 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4457,(R (R Z7322 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5304,Z1121,Z1121⟩,⟨Z2196,Z5636,Z2196,Z2196⟩,⟨(R u126 Z3305 126),Z6128,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,Z4651,(R (R Z7649 u28 28) u92 92),Z440⟩,⟨Z1379,Z5400,Z1379,Z1379⟩,⟨Z2426,(R Z5707 u127 127),Z2426,Z2426⟩,⟨Z3506,(R (R Z6412 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z632 78),Z4833,(R Z7837 u108 108),(R u78 Z632 78)⟩,⟨Z1726,Z5473,Z1726,Z1726⟩,⟨(R Z2665 u99 99),(R Z5774 u106 106),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3763,(R Z6660 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R Z6913 u108 108),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5231 u93 93) u117 117),Z917,Z917⟩,⟨(R u7 Z1993 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5868 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4514 u102 102) u106 106),Z7396,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5328 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,(R Z5657 u102 102),Z2246,Z2246⟩,⟨Z3339,(R (R Z6194 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z496,Z4704,(R (R (R Z7693 u28 28) u92 92) u108 108),Z496⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5420 u93 93) u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2461,(R Z5723 u102 102),Z2461,Z2461⟩,⟨Z3569,Z6484,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R Z4853 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5499 u117 117),Z1787,Z1787⟩,⟨(R u126 Z2809 126),Z5790,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3829,(R Z6741 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4384 u93 93) u106 106),(R (R Z7000 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5257 u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2053,(R Z5597 u127 127),Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z5996,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4562 u106 106),Z7533,(R u7 Z337 7)⟩,⟨Z1224,Z5356,Z1224,Z1224⟩,⟨Z2262,Z5673,Z2262,Z2262⟩,⟨Z3385,Z6264,Z3385,Z3385⟩⟩,⟨⟨Z546,(R Z4783 u127 127),(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z546⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5438,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5740 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R (R Z6546 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z782 u14 14),Z4869,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1829,(R (R Z5517 u93 93) u117 117),Z1829,Z1829⟩,⟨Z2848,Z5809,Z2848,Z2848⟩,⟨Z3880,(R Z6772 u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4418 u93 93) u127 127),Z7229,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5275 u106 106),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z5613 u106 106) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3201 126),Z6048,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4604,(R (R Z7596 u28 28) u92 92),(R u71 Z369 71)⟩,⟨(R Z1282 u93 93),(R Z5375 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),Z5691,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,Z6340,Z3443,Z3443⟩⟩,⟨⟨Z574,Z4811,(R Z7783 u108 108),Z574⟩,⟨Z1656,(R Z5457 u102 102),Z1656,Z1656⟩,⟨(R Z2608 u116 116),(R (R Z5757 u106 106) u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3690,Z6600,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),Z4891,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5537 u93 93) u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2912,(R Z5832 u117 117),Z2912,Z2912⟩,⟨Z4192,Z6820,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4280,(R Z6863 u99 99),(R u1 Z18 1)⟩,⟨Z897,Z5209,Z897,Z897⟩,⟨Z1928,(R (R Z5562 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z5855,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4470 u102 102),Z7334,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R Z5309 u117 117) u127 127),Z1126,Z1126⟩,⟨Z2213,(R Z5642 u127 127),Z2213,Z2213⟩,⟨Z3318,(R Z6142 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z456,Z4664,(R Z7656 u108 108),Z456⟩,⟨(R Z1389 u92 92),Z5406,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2432,(R (R Z5711 u102 102) u106 106),Z2432,Z2432⟩,⟨Z3524,Z6432,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z681 78),(R Z4838 u102 102),(R Z7850 u108 108),(R u78 Z681 78)⟩,⟨Z1735,(R Z5480 u127 127),Z1735,Z1735⟩,⟨(R u52 Z2671 52),(R (R Z5778 u106 106) u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3782,(R Z6676 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4332 u106 106),(R (R Z6961 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z943,(R Z5237 u106 106),Z943,Z943⟩,⟨(R u71 Z2007 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z5872 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4524 u102 102),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u7 Z315 7)⟩,⟨Z1197,(R Z5333 u93 93),Z1197,Z1197⟩,⟨Z2250,(R Z5661 u102 102),Z2250,Z2250⟩,⟨Z3353,Z6212,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4712 u117 117),(R (R Z7714 u99 99) u108 108),Z515⟩,⟨Z1553,(R Z5424 u93 93),Z1553,Z1553⟩,⟨Z2488,(R (R Z5728 u102 102) u117 117),Z2488,Z2488⟩,⟨Z3575,Z6500,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R Z4857 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z5503 u117 117),Z1791,Z1791⟩,⟨Z2825,Z5794,Z2825,Z2825⟩,⟨Z3837,(R (R Z6754 u28 28) u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4390 u93 93),(R Z7021 u99 99),(R u65 Z66 65)⟩,⟨Z1027,(R Z5261 u102 102),Z1027,Z1027⟩,⟨Z2064,(R Z5601 u102 102),Z2064,Z2064⟩,⟨(R u52 Z3079 52),Z6008,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4571 u106 106),Z7572,(R u7 Z341 7)⟩,⟨Z1228,(R Z5362 u127 127),Z1228,Z1228⟩,⟨Z2268,Z5677,Z2268,Z2268⟩,⟨Z3412,(R Z6280 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z551,Z4793,(R (R Z7756 u28 28) u92 92),Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5442 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z5744 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R (R (R Z6554 u28 28) u92 92) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u78 Z797 78),Z4873,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1833,(R (R Z5521 u93 93) u102 102),Z1833,Z1833⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z5816 u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3884,(R Z6786 u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z163,(R Z4426 u102 102),(R (R Z7251 u28 28) u92 92),Z163⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z5617,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3208 126),(R (R Z6062 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4618 u127 127),(R Z7613 u99 99),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5379 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5695,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3470,Z6360,Z3470,Z3470⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4815 u93 93) u102 102),(R Z7791 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1663 1),(R Z5461 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z5761 u106 106),Z2613,Z2613⟩,⟨Z3708,(R Z6616 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),Z4895,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1879,Z1879⟩,⟨Z2924,Z5838,Z2924,Z2924⟩,⟨(R Z4210 u102 102),Z6826,(R Z4210 u102 102),(R Z4210 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R Z6868 u99 99),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5218 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z1939 46),(R Z5566 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2958 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4475 u106 106),(R (R (R Z7358 u28 28) u92 92) u108 108),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),Z5314,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5647 u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3322,Z6166,Z3322,Z3322⟩⟩,⟨⟨Z469,Z4676,(R Z7667 u99 99),Z469⟩,⟨Z1393,Z5410,Z1393,Z1393⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5715 u102 102) u106 106),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3545,Z6452,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z690 78),Z4843,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5488,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u52 Z2678 52),(R (R Z5782 u106 106) u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3803,(R Z6692 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4347,(R Z6975 u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z5247 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),(R Z5588 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z5968,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4533 u102 102),(R Z7505 u99 99),(R u71 Z319 71)⟩,⟨Z1206,(R Z5341 u102 102),Z1206,Z1206⟩,⟨Z2254,(R Z5665 u106 106),Z2254,Z2254⟩,⟨Z3372,Z6236,Z3372,Z3372⟩⟩,⟨⟨Z523,(R Z4728 u127 127),(R (R Z7733 u28 28) u92 92),Z523⟩,⟨Z1562,(R Z5429 u93 93),Z1562,Z1562⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5732 u102 102),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3593,(R Z6520 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4861 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1821 52),(R Z5509 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2832,(R Z5798 u117 117),Z2832,Z2832⟩,⟨Z3860,Z6758,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4399 u93 93),(R (R Z7097 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z1041,(R Z5265 u102 102),Z1041,Z1041⟩,⟨Z2076,(R Z5605 u102 102),Z2076,Z2076⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6016 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4580 u106 106),Z7587,(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5366 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2304 46),Z5681,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3424,Z6304,Z3424,Z3424⟩⟩,⟨⟨Z559,(R Z4798 u127 127),(R (R (R Z7765 u28 28) u92 92) u108 108),Z559⟩,⟨Z1635,Z5448,Z1635,Z1635⟩,⟨(R Z2556 u117 117),(R (R Z5748 u102 102) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,(R (R Z6566 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z801,Z4877,Z801,Z801⟩,⟨(R u52 Z1837 52),(R Z5527 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5820,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4000,Z6809,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4436,Z7266,(R u84 Z181 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5292,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2143 46),(R Z5624 u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6080,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4630,Z7626,(R u65 Z418 65)⟩,⟨(R Z1338 u92 92),Z5384,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2401,Z5699,Z2401,Z2401⟩,⟨Z3488,(R Z6376 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4823 u93 93),(R (R Z7799 u99 99) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u65 Z1694 65),(R Z5465 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z5766 u106 106),Z2632,Z2632⟩,⟨Z3727,(R Z6634 u99 99),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z856 65),(R Z4899 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z5546 u93 93) u106 106),Z1894,Z1894⟩,⟨Z2928,(R Z5842 u127 127),Z2928,Z2928⟩,⟨Z4224,(R (R Z6839 u28 28) u92 92),Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4248,(R Z6849 u99 99),(R u1 Z7 1)⟩,⟨Z882,Z5196,Z882,Z882⟩,⟨(R Z1919 u102 102),(R Z5552 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2947 57),(R Z5847 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z189,Z4448,(R Z7279 u108 108),Z189⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨(R Z2160 u58 58),Z5632,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3302 126),Z6112,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4646 u127 127),Z7642,(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5395,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2418,(R (R Z5704 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3501,Z6404,Z3501,Z3501⟩⟩,⟨⟨(R Z621 u14 14),Z4829,(R Z7826 u99 99),(R Z621 u14 14)⟩,⟨Z1712,(R Z5470 u106 106),Z1712,Z1712⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5771 u106 106),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3754,(R Z6644 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4312 u127 127),Z6909,(R u65 Z27 65)⟩,⟨Z909,(R Z5227 u93 93),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z5574 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4506,(R Z7382 u99 99),(R u78 Z290 78)⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,(R Z5654 u102 102),Z2243,Z2243⟩,⟨Z3333,Z6184,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z483 78),(R Z4696 u117 117),(R Z7682 u108 108),(R u78 Z483 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5416 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),(R Z5720 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3564,Z6472,Z3564,Z3564⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4848 u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5495 u117 117),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5787 u106 106) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R Z6724 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4372 u93 93),(R (R Z6992 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5253,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2044,Z5593,Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z5988,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,(R Z4554 u106 106),(R (R Z7522 u28 28) u92 92),Z334⟩,⟨(R u84 Z1221 84),(R Z5352 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2259,(R Z5670 u106 106),Z2259,Z2259⟩,⟨Z3380,(R (R Z6254 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z543,Z4775,(R (R Z7738 u28 28) u92 92),Z543⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5435,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2507,(R (R Z5737 u102 102) u127 127),Z2507,Z2507⟩,⟨Z3615,(R (R Z6538 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z777,(R Z4866 u106 106),Z777,Z777⟩,⟨(R u52 Z1826 52),(R Z5514 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2840,Z5804,Z2840,Z2840⟩,⟨Z3866,Z6767,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4408 u93 93) u117 117),(R (R Z7154 u99 99) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5271 u106 106),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2081,(R Z5610 u106 106),Z2081,Z2081⟩,⟨(R u126 Z3197 126),Z6036,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4600,(R (R Z7592 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z5371 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),Z5688,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3434,(R Z6324 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R Z570 u28 28),Z4804,(R Z7777 u99 99),(R Z570 u28 28)⟩,⟨(R Z1653 u92 92),(R (R Z5454 u102 102) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2596,(R Z5754 u106 106),Z2596,Z2596⟩,⟨Z3665,Z6584,Z3665,Z3665⟩⟩,⟨⟨Z811,Z4887,Z811,Z811⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z5534 u93 93) u102 102),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 Z2897 52),(R Z5828 u117 117),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z4042,Z6815,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4268,Z6858,(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z5201,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1923 u117 117),(R Z5559 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),(R Z5852 u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4460,Z7323,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,Z5305,Z1123,Z1123⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R (R Z6130 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z443,Z4652,(R (R Z7651 u28 28) u92 92),Z443⟩,⟨Z1384,Z5401,Z1384,Z1384⟩,⟨Z2427,(R (R Z5708 u102 102) u106 106),Z2427,Z2427⟩,⟨Z3517,Z6416,Z3517,Z3517⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4835,(R Z7839 u108 108),(R (R Z651 u79 79) u93 93)⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨(R u52 Z2667 52),(R (R Z5775 u106 106) u117 117),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3775,Z6662,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4326 u102 102),Z6931,(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5234 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5578 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5869 u117 117),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4516 u102 102) u106 106),(R (R Z7413 u28 28) u92 92),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5329 u93 93) u102 102),Z1182,Z1182⟩,⟨Z2247,(R Z5658 u102 102),Z2247,Z2247⟩,⟨Z3341,(R (R Z6196 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z499,(R Z4706 u127 127),(R Z7701 u108 108),Z499⟩,⟨(R u126 Z1544 126),(R (R Z5421 u93 93) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,(R (R Z5724 u102 102) u127 127),Z2463,Z2463⟩,⟨Z3570,Z6492,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R Z4854 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5500,Z1788,Z1788⟩,⟨(R u126 Z2813 126),Z5791,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3830,(R Z6744 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4386 u93 93),Z7001,(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5258 u102 102) u106 106),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2055,(R (R Z5598 u102 102) u106 106),Z2055,Z2055⟩,⟨(R u121 Z3060 121),Z5998,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4564 u106 106),(R (R Z7568 u28 28) u92 92),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),Z5358,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2263,Z5674,Z2263,Z2263⟩,⟨Z3386,(R Z6268 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z547,(R Z4788 u102 102),(R (R (R Z7751 u28 28) u92 92) u99 99),Z547⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5439 u117 117),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2524 57),(R Z5741 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,(R (R Z6548 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z783,Z4870,Z783,Z783⟩,⟨(R u52 Z1830 52),(R Z5518 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2849,(R Z5810 u127 127),Z2849,Z2849⟩,⟨Z3881,(R Z6775 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4420 u93 93) u127 127),Z7235,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5276 u106 106) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2097 57),(R Z5614 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),Z6052,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4610,(R Z7601 u108 108),(R u71 Z370 71)⟩,⟨Z1288,(R Z5376 u106 106),Z1288,Z1288⟩,⟨Z2347,(R Z5692 u127 127),Z2347,Z2347⟩,⟨Z3445,Z6348,Z3445,Z3445⟩⟩,⟨⟨Z577,(R Z4812 u127 127),Z7786,Z577⟩,⟨(R Z1657 u92 92),(R Z5458 u102 102),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2610 u116 116),(R Z5758 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3691,(R Z6602 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),Z4892,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1871,Z1871⟩,⟨Z2913,(R (R Z5834 u117 117) u127 127),Z2913,Z2913⟩,⟨(R Z4200 u93 93),(R Z6822 u99 99),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4284,(R Z6864 u99 99),(R u65 Z19 65)⟩,⟨Z899,(R Z5211 u102 102),Z899,Z899⟩,⟨Z1931,(R Z5563 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z5856 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4472 u102 102),Z7342,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5311 u127 127),Z1127,Z1127⟩,⟨Z2228,(R Z5643 u117 117),Z2228,Z2228⟩,⟨Z3319,(R Z6144 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z461 u14 14),Z4666,Z7659,(R Z461 u14 14)⟩,⟨(R Z1390 u92 92),(R Z5407 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2438,(R (R Z5712 u102 102) u106 106),Z2438,Z2438⟩,⟨Z3527,(R Z6436 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z683 78),(R Z4839 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1736,Z5483,Z1736,Z1736⟩,⟨(R u52 Z2672 52),(R (R Z5779 u106 106) u117 117),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3783,Z6678,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,Z4340,(R Z6964 u99 99),Z35⟩,⟨(R u84 Z947 84),Z5241,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2012 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z5956,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4526 u102 102),(R (R Z7470 u99 99) u108 108),(R u7 Z316 7)⟩,⟨Z1202,(R Z5334 u93 93),Z1202,Z1202⟩,⟨Z2251,(R (R Z5662 u102 102) u127 127),Z2251,Z2251⟩,⟨Z3355,Z6216,Z3355,Z3355⟩⟩,⟨⟨Z517,(R Z4716 u117 117),(R Z7717 u99 99),Z517⟩,⟨Z1554,(R Z5425 u93 93),Z1554,Z1554⟩,⟨Z2489,(R Z5729 u102 102),Z2489,Z2489⟩,⟨Z3579,(R Z6508 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4858 u102 102) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R (R Z5505 u117 117) u127 127),Z1818,Z1818⟩,⟨Z2826,(R Z5795 u127 127),Z2826,Z2826⟩,⟨Z3854,Z6755,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u93 93),(R Z7031 u108 108),(R u65 Z67 65)⟩,⟨Z1032,(R Z5262 u102 102),Z1032,Z1032⟩,⟨Z2073,(R Z5602 u102 102),Z2073,Z2073⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6010,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4576 u106 106) u117 117),Z7577,(R u7 Z342 7)⟩,⟨(R Z1232 u87 87),(R (R Z5363 u102 102) u106 106),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2295,Z5678,Z2295,Z2295⟩,⟨Z3413,Z6284,Z3413,Z3413⟩⟩,⟨⟨Z553,Z4794,(R (R (R Z7759 u28 28) u92 92) u108 108),Z553⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5443 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5745 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R (R Z6556 u28 28) u92 92) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z798 78),Z4874,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u52 Z1834 52),(R (R Z5522 u93 93) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2874 u87 87) u117 117),Z5817,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3886,(R Z6789 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4428 u102 102),(R (R (R Z7253 u28 28) u92 92) u108 108),(R Z164 u20 20)⟩,⟨Z1088,(R Z5284 u127 127),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z5618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6064 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4620 u127 127),(R (R Z7614 u99 99) u108 108),(R u1 Z392 1)⟩,⟨Z1322,(R Z5380 u106 106),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5696,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,(R (R Z6362 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4818 u93 93),(R Z7793 u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u1 Z1666 1),(R Z5462 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2619 52),(R Z5762 u106 106),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3713,Z6620,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),Z4896,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5542 u93 93) u106 106),Z1885,Z1885⟩,⟨(R Z2925 u116 116),(R Z5839 u117 117),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4211 u102 102),Z6828,(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4296,Z6871,(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z5221 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,(R (R Z5568 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z5860,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4476 u106 106),(R (R Z7359 u28 28) u92 92),(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),Z5315,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u108 108),(R (R Z5649 u117 117) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,Z6168,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z472 78),Z4681,(R Z7668 u99 99),(R u78 Z472 78)⟩,⟨Z1461,(R Z5411 u127 127),Z1461,Z1461⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R (R Z5716 u102 102) u106 106) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3546,(R (R Z6456 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z692 78),Z4844,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5489,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u52 Z2680 52),(R (R Z5783 u106 106) u117 117),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3805,(R Z6700 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,(R Z6978 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z5248 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),Z5589,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z5972,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4535 u102 102),(R Z7508 u108 108),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),Z5343,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2255,(R Z5666 u106 106),Z2255,Z2255⟩,⟨Z3373,Z6240,Z3373,Z3373⟩⟩,⟨⟨Z529,(R Z4732 u127 127),(R (R (R Z7734 u28 28) u92 92) u99 99),Z529⟩,⟨Z1563,Z5431,Z1563,Z1563⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5733 u102 102),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3594,Z6524,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R Z4862 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R (R Z5510 u93 93) u102 102),Z1822,Z1822⟩,⟨Z2834,Z5799,Z2834,Z2834⟩,⟨Z3861,Z6759,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4400 u93 93),(R (R Z7128 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1044,(R Z5266 u102 102),Z1044,Z1044⟩,⟨(R Z2077 u102 102),(R Z5606 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6018,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4582 u106 106),(R (R Z7588 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5367 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z5682,Z2308,Z2308⟩,⟨Z3425,Z6308,Z3425,Z3425⟩⟩,⟨⟨Z561,(R Z4799 u93 93),(R (R Z7767 u28 28) u92 92),Z561⟩,⟨Z1640,Z5449,Z1640,Z1640⟩,⟨Z2560,(R Z5750 u102 102),Z2560,Z2560⟩,⟨Z3649,(R (R Z6568 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨Z802,(R Z4882 u127 127),Z802,Z802⟩,⟨(R u52 Z1838 52),(R Z5529 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2878,Z5821,Z2878,Z2878⟩,⟨(R Z4006 u102 102),Z6810,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4440,Z7267,(R u84 Z184 84)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R u46 Z2147 46),Z5625,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6084,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4632,Z7631,(R u65 Z421 65)⟩,⟨Z1339,Z5387,Z1339,Z1339⟩,⟨Z2402,Z5700,Z2402,Z2402⟩,⟨Z3489,Z6380,Z3489,Z3489⟩⟩,⟨⟨Z599,(R Z4824 u93 93),(R Z7808 u108 108),Z599⟩,⟨(R u65 Z1695 65),(R Z5466 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R (R Z5767 u106 106) u127 127),Z2652,Z2652⟩,⟨Z3729,(R Z6636 u99 99),Z3729,Z3729⟩⟩,⟨⟨Z859,(R (R Z4900 u117 117) u127 127),Z859,Z859⟩,⟨Z1895,(R (R Z5548 u93 93) u106 106),Z1895,Z1895⟩,⟨(R Z2929 u116 116),(R Z5843 u117 117),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z4228,(R (R Z6840 u28 28) u92 92),Z4228,Z4228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36735 ok36735)
