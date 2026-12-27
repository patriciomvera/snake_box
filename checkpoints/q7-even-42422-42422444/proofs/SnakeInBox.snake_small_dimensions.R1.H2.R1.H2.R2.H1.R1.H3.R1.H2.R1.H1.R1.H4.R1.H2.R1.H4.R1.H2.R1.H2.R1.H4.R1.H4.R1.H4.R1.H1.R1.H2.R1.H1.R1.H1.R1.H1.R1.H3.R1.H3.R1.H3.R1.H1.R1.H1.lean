import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s41561 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633886960198017777692) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 918833286070501428) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132676) (lf 9150593979034708475980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129789599792) (lf 8191047997842755108872) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 112710479093893) (lf 918833291304992820) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 12214632502) (lf 1450033) (lf 1450033)) (node (lf 4353827965996922093590) (lf 1080990361923141722) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 1121531563521933528) (lf 8191093040436098662420) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 1080990365681320038) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7896161328929044070458) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1130517865612050452) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191291221909447508030) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 963864884297777196) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8855446067257749012544) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 1130522265135022122) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 837764092583575559))) (node (node (node (lf 1597587) (lf 7822284264148849655836) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 963869283015376948) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1008922871206723668) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8781541966586139164680) (lf 811059) (lf 811059))) (node (node (lf 9961593097067841011718) (lf 1053942379637981238) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 106114751766697) (lf 8855392018564662329398) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348821) (lf 1080992560946430052) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 8560262110191096102934) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 7822239236948668891180) (lf 14563860617) (lf 14563860617)) (node (lf 32438948806682) (lf 1080966172667314234) (lf 32438948806682) (lf 32438948806682)) (node (lf 1013431976714764448) (lf 1130534358420930582) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211577) (lf 8560262138778398425162) (lf 3211577) (lf 3211577))) (node (node (lf 15101075617) (lf 1035922479141126188) (lf 15101075617) (lf 15101075617)) (node (lf 116561924366468) (lf 13691027532) (lf 116561924366468) (lf 116561924366468)) (node (lf 136905372803241) (lf 1130517868430622782) (lf 136905372803241) (lf 136905372803241)) (lf 918836583665713159))) (node (node (node (lf 13221568645) (lf 8634040082585348653084) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1053941275965554740) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 14362673238) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 8855446061760190873654) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 1130507969201946632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 8781695102167609573408) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 8633913990591875072044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341791) (lf 136352327729216) (lf 4228341791) (lf 4228341791)) (node (lf 57731139264581) (lf 1130494776672829472) (lf 57731139264581) (lf 57731139264581)) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 819754094939258932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 126458199326806) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234301610) (lf 1130525565817438282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 15033171975))) (node (node (node (lf 145136138895364) (lf 819749701456150572) (lf 145136138895364) (lf 145136138895364)) (node (lf 792728653582860428) (lf 105565330604086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 1053959967663226966) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7231862344203410636812) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1008923975550238806) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 8633941019886220738618) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130507969470382092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 8781505956480817807402) (lf 3211543) (lf 3211543))) (node (node (lf 15944663597068) (lf 11543543852) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953567392) (lf 9150539929242110165056) (lf 12953567392) (lf 12953567392)) (node (lf 61029808136231) (lf 1130534359360454692) (lf 61029808136231) (lf 61029808136231)) (lf 3309929)) (node (node (lf 810740302977712260) (lf 8486367063997741006900) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 15704342628) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 7674512142180183867400) (lf 7449960551) (lf 7449960551)) (lf 810740302372831260)))) (node (node (node (node (lf 548871) (lf 7896026204447548293148) (lf 548871) (lf 548871)) (node (lf 128104984289447) (lf 8855355988668131672116) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854107422429315212) (lf 1117004865827799116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856721) (lf 7231871349203642138632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 112160656171140) (lf 1008905283852566580) (lf 112160656171140) (lf 112160656171140)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976631495) (lf 1117024657037197402) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056429) (lf 7674755343157132083220) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044239291965446) (lf 7084360466799689891884) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120705077) (lf 9150539925943575281722) (lf 8120705077) (lf 8120705077)) (node (lf 53332287299617) (lf 1130491477466808342) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 8781695118660283990078) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 8634040091381441675308) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1080969471202197568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1130507971886301232) (lf 1908841) (lf 1908841)) (lf 819754091852234763))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 10994736881380184383498) (lf 9150548929844295155764) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12396716465226540220432) (lf 1117009263874228308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056437) (lf 8560262102494514708488) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 1035930180151722042) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863656) (lf 963870382527004726) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709622509781) (lf 9150639029324633423974) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227907) (lf 6272640667264605274138) (lf 3227907) (lf 3227907))) (node (node (lf 14563942537) (lf 8486322023603420708908) (lf 14563942537) (lf 14563942537)) (node (lf 1126004372998078634) (lf 9150620990736868098106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 8560289163674697580624) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 8855473077860397006892) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 136353133035596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355549880488) (lf 1130534361105285182) (lf 136355549880488) (lf 136355549880488)) (lf 12885426187))) (node (node (node (lf 11074183301) (lf 1116978477548650524) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8855491096656953032756) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1008923970718351446) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 7674512144379207122956) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 15436415078) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1080963973644058678) (lf 12550824099) (lf 12550824099)) (node (lf 51683154083866) (lf 1130525561388253192) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293453) (lf 8781505953182282924068) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 7822284272944942678060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575607) (lf 918839883811356736) (lf 12953575607) (lf 12953575607)) (node (lf 55531914428452) (lf 1130512368859136032) (lf 55531914428452) (lf 55531914428452)) (lf 3244363)) (node (node (lf 55528894275589) (lf 9150404814656219037748) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 15033172058) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726093) (lf 1130534362313244752) (lf 15906726093) (lf 15906726093)) (lf 15435874315))) (node (node (node (lf 106507) (lf 954857690277511212) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 864791190053584950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 8855491115348650704982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 7674638245168773726220) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 123156577386586) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 116560715481146) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338127) (lf 1130522263121756172) (lf 6510338127) (lf 6510338127)) (node (lf 3195163) (lf 7969849220534656024624) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 8486466149786613104704) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1130511269750145062) (lf 128108608643271) (lf 128108608643271)) (lf 3285391)) (node (node (lf 1324087979878400006) (lf 112162266251316) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 42336164282380) (lf 131956831289446) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192090855) (lf 6272568599774962565128) (lf 132507192090855) (lf 132507192090855)) (lf 1116985077034582044)))) (node (node (node (node (lf 286739) (lf 9150404801462079504412) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 8265096207105371308084) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 9150639015030982262860) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919587504) (lf 7674611221371986198536) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 139275) (lf 1080962877890625588) (lf 139275) (lf 139275)) (node (lf 1369155863667154960) (lf 918834386253217846) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 135804116066455) (lf 1117015860944076896) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986864223) (lf 7010456384819777716246) (lf 7986864223) (lf 7986864223))) (node (node (lf 14429905047) (lf 810742496966901804) (lf 14429905047) (lf 14429905047)) (node (lf 171531867521076) (lf 1008908577555562554) (lf 171531867521076) (lf 171531867521076)) (node (lf 53332220182560) (lf 1130500273559961622) (lf 53332220182560) (lf 53332220182560)) (node (lf 3309867) (lf 8560262135479863541828) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 1035922479141044268) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 9150620994035402981440) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642341) (lf 1130517867491098672) (lf 66528037642341) (lf 66528037642341)) (lf 864791188308672523))) (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 1053941275965472820) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353741) (lf 8855446078252865290324) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056439) (lf 8781695088973470040072) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 918839888374759488) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 1008906378532306998) (lf 3557187619) (lf 3557187619)) (node (lf 15101272279) (lf 1130484879457419272) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 8191210137324945391642) (lf 3293443) (lf 3293443))) (node (node (lf 118757323341960) (lf 7084387488397454164012) (lf 118757323341960) (lf 118757323341960)) (node (lf 9224227823600260169882) (lf 116561118134336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 8781695136252470034526) (lf 3350935) (lf 3350935))) (node (node (lf 6644129827) (lf 9150666019036560490540) (lf 6644129827) (lf 6644129827)) (node (lf 14362927298) (lf 14227898452) (lf 14362927298) (lf 14362927298)) (node (lf 58830516477995) (lf 1130525565414785092) (lf 58830516477995) (lf 58830516477995)) (lf 1008911876090232843))) (node (node (node (lf 73735) (lf 1035913683048103964) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 102266795671606) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1080981565830021206) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 112161461059660) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 9150620988537844842550) (lf 3557187605) (lf 3557187605)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 7453340380972290916390) (lf 3260687) (lf 3260687))) (node (node (lf 12483526811) (lf 8633941012189639344172) (lf 12483526811) (lf 12483526811)) (node (lf 4362592305) (lf 9150503900445091135552) (lf 4362592305) (lf 4362592305)) (node (lf 57731273482279) (lf 1130534359092019232) (lf 57731273482279) (lf 57731273482279)) (lf 3178833)) (node (node (lf 99517413499043) (lf 8633913994989921583156) (lf 99517413499043) (lf 99517413499043)) (node (lf 13691871426) (lf 16107044954) (lf 13691871426) (lf 13691871426)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301)) (lf 1053958868151468043))) (node (node (node (lf 1155085) (lf 94569275097132) (lf 1155085) (lf 1155085)) (node (lf 1958065) (lf 8633941017687197483062) (lf 1958065) (lf 1958065)) (node (lf 1761367) (lf 1053965465221333082) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 8560262104693537964044) (lf 8121147497) (lf 8121147497))) (node (node (lf 12147925125) (lf 131952670539866) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 12483067962) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087583) (lf 1130485979774369812) (lf 6376087583) (lf 6376087583)) (node (lf 3178785) (lf 8781623053369664536624) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084564) (lf 8633995055385167888428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5570617411) (lf 1008911876090445888) (lf 5570617411) (lf 5570617411)) (node (lf 128108608413863) (lf 1130525563401519142) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 100616656707747) (lf 123157382692916) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323595) (lf 136355548954736) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957436268774) (lf 8781325793804024987656) (lf 131957436268774) (lf 131957436268774)) (lf 774704903854850076)))) (node (node (node (node (lf 1204357) (lf 837755298638151708) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 8855392017465150701620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731147) (lf 963886875201421396) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 8781505937789120135176) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 954863187835650102) (lf 253963) (lf 253963)) (node (lf 16174686381) (lf 8265096208204882935862) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 9150639026026098540640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7919747166) (lf 7453340372176197894166) (lf 7919747166) (lf 7919747166))) (node (node (lf 10134659209) (lf 9150395803058917769260) (lf 10134659209) (lf 10134659209)) (node (lf 32439015923739) (lf 1080966172667232314) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 1130517865746268182) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 8560262136579375169606) (lf 3260721) (lf 3260721))) (node (node (lf 10625756967207516225552) (lf 1008900881242652716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361844068098148) (lf 1130534360165761072) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 100061598367755))) (node (node (node (lf 4630814725) (lf 954848889621086236) (lf 4630814725) (lf 4630814725)) (node (lf 12550758563) (lf 8486511179185817124916) (lf 12550758563) (lf 12550758563)) (node (lf 16107962577) (lf 1080980466318475348) (lf 16107962577) (lf 16107962577)) (node (lf 2056419) (lf 6051198665889813790732) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 105564391374912) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 1080963973643976758) (lf 3959840787) (lf 3959840787)) (node (lf 16711885013) (lf 1130493675550572552) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 8560289133987883630618) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 837764094731173932) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 12885721152) (lf 4362592315) (lf 4362592315)) (node (lf 15504007363) (lf 1130525562596212762) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 15235063971) (lf 7822239241346715402292) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121538) (lf 136353669906516) (lf 126458200121538) (lf 126458200121538)) (node (lf 58830449360938) (lf 1130525565549002822) (lf 58830449360938) (lf 58830449360938)) (lf 13690830855))) (node (node (node (lf 1122313) (lf 8855473069064303984668) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8486340043499488362550) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547396) (lf 8634085150467459645526) (lf 48384216547396) (lf 48384216547396)) (node (lf 974935) (lf 7231817308207136849932) (lf 974935) (lf 974935))) (node (node (lf 10182836931262867980292) (lf 1008922876038611028) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751396) (lf 105565599039546) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832803997) (lf 1130493675819008012) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 8191291208715307974694) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738289045536) (lf 954868680830386240) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731273252903) (lf 1130507971080994852) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 99517413499013) (lf 7822284277342989189172) (lf 99517413499013) (lf 99517413499013)) (node (lf 15705137346) (lf 128657893703776) (lf 15705137346) (lf 15705137346)) (node (lf 7584211051) (lf 6124949611188743929864) (lf 7584211051) (lf 7584211051)) (lf 136347495645195))) (node (node (node (lf 80999653353768227677749252) (lf 1116987276863143980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564839) (lf 116560447045686) (lf 1564839) (lf 1564839)) (node (lf 47834326425623) (lf 128649974808666) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 7231844334202947633172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670533) (lf 1117015864165466208) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161190) (lf 136351925076026) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212566) (lf 1130496974890811412) (lf 15034212566) (lf 15034212566)) (node (lf 3326241) (lf 7969876249829001691198) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1080969471202115648) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1130507971483648042) (lf 131407143297191) (lf 131407143297191)) (lf 100066832859147)) (node (node (lf 127005875314855) (lf 131953475846196) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 8634040108973627719756) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 6272586614173472079880) (lf 62129856716849) (lf 62129856716849)) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 286725) (lf 7084369465202851627036) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 8265060178308352278580) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 1035940071327170636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129386946608) (lf 8781343808202534502408) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 112711552835717) (lf 954862088324022324) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 126456051843126) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 1117019159478976602) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905574121688) (lf 8191102047635353419796) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10256632915856606773254) (lf 1080992564704575594) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362526773) (lf 8265096210403906191418) (lf 4362526773) (lf 4362526773)) (node (lf 53332690018385) (lf 1130525562193559572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 8781587032269226901566) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 8265105209906579554348) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1130525563669954602) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 864785690750451719))) (node (node (node (lf 1597603) (lf 864776896402423836) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 8486466143189543338036) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192783) (lf 116554944168020) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 7674755336560062316552) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 864793394311331898) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833321) (lf 9150539923744552026166) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882133) (lf 1117021358502264932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 8781695096670051434518) (lf 3187075) (lf 3187075))) (node (node (lf 10805747849) (lf 7896026213243641315372) (lf 10805747849) (lf 10805747849)) (node (lf 105015911276715) (lf 1116994970223149114) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714698912) (lf 1130491477735243802) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227961) (lf 8191327260602071187536) (lf 3227961) (lf 3227961))) (node (node (lf 1335331) (lf 1053936877919043628) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 136355549880550) (lf 1130522266477199422) (lf 136355549880550) (lf 136355549880550)) (lf 102260621656071))) (node (node (node (lf 10000375941) (lf 9150548916650155622428) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1080962874132430900) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 8855491114249139077204) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1376346) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 1130512367248523272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 8191102056431446442020) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 9150422824656682041388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935570974) (lf 7822338327135587500096) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 57731139018789) (lf 1130496975696117792) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 1351717) (lf 8486322028001467220020) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 128657222615126) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224435015574619766954) (lf 1130531063375659082) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 15033171979))) (node (node (node (lf 145136608681990) (lf 837764099965665324) (lf 145136608681990) (lf 145136608681990)) (node (lf 1062946280693907620) (lf 7527136373262611120182) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 1080981565830103126) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7674584201973245181964) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 117659019280470) (lf 14295408787) (lf 14295408787)) (node (lf 4228309031) (lf 8855301948771138011194) (lf 4228309031) (lf 4228309031)) (node (lf 6510338139) (lf 1130512367516958732) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 7674728333653995716650) (lf 3227927) (lf 3227927))) (node (node (lf 17594132365324) (lf 126455380754476) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115624206496) (lf 963875879414054976) (lf 106115624206496) (lf 106115624206496)) (node (lf 4353927054535982596166) (lf 1130496976098770982) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 3342697)) (node (node (lf 810742502000967812) (lf 8633941016587685855284) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 16107044964) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 5682272789415183171592) (lf 61030076833871) (lf 61030076833871)) (lf 819747501627588636)))) (node (node (node (node (lf 155659) (lf 8486322014807327686684) (lf 155659) (lf 155659)) (node (lf 128104447402121) (lf 9150503893848021368884) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 8855473095452583051340) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 7305658325498614562824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112161729912964) (lf 98967321608244) (lf 112161729912964) (lf 112161729912964)) (node (lf 1369129474381414416) (lf 7896125297933001785398) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 118211661586583) (lf 1035951066443448416) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056413) (lf 8560262109091584475156) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 171528109342772) (lf 963872580879171642) (lf 171528109342772) (lf 171528109342772)) (node (lf 53332622901328) (lf 1130493676490096662) (lf 53332622901328) (lf 53332622901328)) (node (lf 3195179) (lf 7969930296323065118788) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 9150548925446248644652) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1116998268758032448) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1130511270421233712) (lf 62129454243941) (lf 62129454243941)) (lf 864790088797028363))) (node (node (node (lf 1409359877) (lf 10469720092) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1008905279020679220) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 101553901350691461298487312) (lf 1008922871475208276) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 8781623031379431981064) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 1053944578661236794) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8486466144289054965814) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 9150666050922397696102) (lf 136903762043093) (lf 136903762043093)) (node (lf 3252619) (lf 7010510430214329516058) (lf 3252619) (lf 3252619))) (node (node (lf 87970997764232) (lf 8633895976193365557292) (lf 87970997764232) (lf 87970997764232)) (node (lf 1126004372998078618) (lf 8855491099955487916090) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 8781695128555888640080) (lf 3244351) (lf 3244351))) (node (node (lf 3422871587) (lf 9150620983040286703660) (lf 3422871587) (lf 3422871587)) (node (lf 12027736550504854511622) (lf 117661971955796) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925227) (lf 1130512371275055172) (lf 1925227) (lf 1925227)) (lf 918839882200645639))) (node (node (node (lf 13221666949) (lf 1008892085149630492) (lf 13221666949) (lf 13221666949)) (node (lf 26391299309604) (lf 9150639001836842729524) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916739) (lf 117654455795798) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 7969660049559096819724) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 15704850538) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1116992771199893558) (lf 12550824083) (lf 12550824083)) (node (lf 51683154018330) (lf 1130531058946473992) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162383) (lf 8560172045895129923620) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 7896071249239915102252) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 8486421113790339317824) (lf 12819325111) (lf 12819325111)) (node (lf 57181383196708) (lf 1130514567882424352) (lf 57181383196708) (lf 57181383196708)) (lf 3260747)) (node (node (lf 10773132750418740527108) (lf 102266661453876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 819290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 1130534362850115672) (lf 15906726061) (lf 15906726061)) (lf 16643981319))) (node (node (node (lf 221195) (lf 963864889532268588) (lf 221195) (lf 221195)) (node (lf 1450155) (lf 8265006136212335362102) (lf 1450155) (lf 1450155)) (node (lf 9002984002601856041108) (lf 9150639020528540401750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 8191210129628363997196) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 11275108442) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338079) (lf 1130525561656688652) (lf 6510338079) (lf 6510338079)) (node (lf 3244315) (lf 7969930285327948841008) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 7896125292435443646508) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8634040102376557953088) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 1130512369261789222) (lf 128108608643239) (lf 128108608643239)) (lf 3309935)) (node (node (lf 1324114368157466630) (lf 116560312827956) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 43985633050636) (lf 136354877866086) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175194347) (lf 6493929528659879837704) (lf 16175194347) (lf 16175194347)) (lf 6862963500321660567580)))) (node (node (node (node (lf 548883) (lf 7084387479601361141788) (lf 548883) (lf 548883)) (node (lf 128104984289417) (lf 954862083760619572) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919390896) (lf 7674638242969750470664) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 139271) (lf 1116991674909655092) (lf 139271) (lf 139271)) (node (lf 11216124835161333661712) (lf 8633995060882726027318) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798002144061571270) (lf 8634112177562782056544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986864191) (lf 8191048005539336503318) (lf 7986864191) (lf 7986864191))) (node (node (lf 118209782145171) (lf 8264952087519248678956) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 102261293006906) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 1130507970141470742) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 8781695121958818873412) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 1053936877918961708) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953868503918561476612) (lf 8855491103254022799424) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621357445551800420) (lf 1130522265537675312) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 12214255623))) (node (node (node (lf 2483134469) (lf 128653330300956) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1080962874132348980) (lf 102815948431523) (lf 102815948431523)) (node (lf 131956429430988) (lf 9150593983432754987092) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 954868685393788992) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 100062269751350) (lf 3557187603) (lf 3557187603)) (node (lf 16711885015) (lf 1130485978969063432) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 7674728324857902694426) (lf 3318163) (lf 3318163))) (node (node (lf 118757994446984) (lf 102266124582956) (lf 118757994446984) (lf 118757994446984)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 1130514567479771162) (lf 6913024067) (lf 6913024067)) (lf 3178821)) (node (node (lf 11208532131) (lf 7084369478396991160372) (lf 11208532131) (lf 11208532131)) (node (lf 15436669122) (lf 126458065109076) (lf 15436669122) (lf 15436669122)) (node (lf 60480320979018) (lf 1130534361507938372) (lf 60480320979018) (lf 60480320979018)) (lf 1053947873035026439))) (node (node (node (lf 188423) (lf 1053928081826021404) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 7527109351664846848054) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1117010363385856086) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 5903633720499123699724) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 1053954474265886796) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557072917) (lf 8855491097756464660534) (lf 3557072917) (lf 3557072917)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 7969849215037097885734) (lf 3293455) (lf 3293455))) (node (node (lf 102265051635858) (lf 8855301941074556616748) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362592289) (lf 7896161332227578953792) (lf 4362592289) (lf 4362592289)) (node (lf 61029942616135) (lf 1130494776941264932) (lf 61029942616135) (lf 61029942616135)) (lf 3211601)) (node (node (lf 99517413531813) (lf 9150422829054728552500) (lf 99517413531813) (lf 99517413531813)) (node (lf 128656552321218) (lf 16643981402) (lf 128656552321218) (lf 128656552321218)) (node (lf 1080994218401956012) (lf 5460866824533992112136) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1035945568885194763))) (node (node (node (lf 24740152582149) (lf 1035922483570327596) (lf 24740152582149) (lf 24740152582149)) (node (lf 1400999) (lf 8855301946572114755638) (lf 1400999) (lf 1400999)) (node (lf 52232775721031) (lf 1080987063388209242) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147481) (lf 8560289126291302236172) (lf 8121147481) (lf 8121147481))) (node (node (lf 14295408773) (lf 136350717116506) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 126456320278586) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 1130488178797658132) (lf 6376054863) (lf 6376054863)) (node (lf 3244321) (lf 8560289146082511536176) (lf 3244321) (lf 3244321))) (node (node (lf 990879889489084556) (lf 8855355984270085161004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570650179) (lf 105559827890240) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 1130531060959739942) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 127004935774371) (lf 12080414772) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 5903651732698609958920) (lf 1974385) (lf 1974385)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335429) (lf 8633913981795782049820) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957384) (lf 9150539922645040398388) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989319) (lf 8634040113371674230868) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 100066833154102) (lf 647179) (lf 647179)) (node (lf 12953460905) (lf 954863183272247350) (lf 12953460905) (lf 12953460905)) (node (lf 9076798002144061472918) (lf 9150666047623862812768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7919747134) (lf 8191210135125922136086) (lf 7919747134) (lf 7919747134))) (node (node (lf 14563860629) (lf 6863008545114027376684) (lf 14563860629) (lf 14563860629)) (node (lf 34088820293674) (lf 8634085135074296856634) (lf 34088820293674) (lf 34088820293674)) (node (lf 123709890896033) (lf 1130522263792844822) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 8560289158177139441734) (lf 3309873) (lf 3309873))) (node (node (lf 12953329821) (lf 8486511174787770613804) (lf 12953329821) (lf 12953329821)) (node (lf 116561924366530) (lf 117661435084876) (lf 116561924366530) (lf 116561924366530)) (node (lf 136905372803303) (lf 1130511271360757822) (lf 136905372803303) (lf 136905372803303)) (lf 100062269456395))) (node (node (node (lf 9463472261) (lf 8634031075386093895708) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 8634085131775761973300) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 1117009263874310228) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 6124985642184786214924) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1053947877196120128) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1116992771199811638) (lf 12282405043) (lf 12282405043)) (node (lf 16711950553) (lf 1130494775062216712) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 8560172043696106668064) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 8264979109117012951084) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592311) (lf 126456722931776) (lf 4362592311) (lf 4362592311)) (node (lf 15504007331) (lf 1130531060154433562) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 11476983971) (lf 7896026217641687826484) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 14362034262) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1130531063107223622) (lf 131407411962059) (lf 131407411962059)) (lf 14227767303))) (node (node (node (lf 1188959098322862084) (lf 9150620974244193681436) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577765) (lf 8633913996089433210934) (lf 130304007577765) (lf 130304007577765)) (node (lf 48384216547348) (lf 8855446079352376918102) (lf 48384216547348) (lf 48384216547348)) (node (lf 974903) (lf 6051252709085342334988) (lf 974903) (lf 974903))) (node (node (lf 10182981046450943836164) (lf 116559507652692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134152566751380) (lf 864793389076840506) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832738461) (lf 1130494775330652172) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 8191327237512327004198) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 8486457142587358347328) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 1130512369127571492) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 864790090541957172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 8781280757807751200776) (lf 62129856929871) (lf 62129856929871)) (lf 1053968763756265479))) (node (node (node (lf 81000833945388945089052676) (lf 819754099502661684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958055) (lf 117659958689846) (lf 1958055) (lf 1958055)) (node (lf 52232641372183) (lf 131948912345178) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933528) (lf 7231862348601457147924) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117110136348821) (lf 126455112319076) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 918836584605384762) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1835231) (lf 1130500273425743892) (lf 1835231) (lf 1835231)) (node (lf 3195173) (lf 8191237178713918963774) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 8634031084182186917932) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1116998268757950528) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1130512369530224682) (lf 135805189808295) (lf 135805189808295)) (lf 105564391079947)) (node (node (lf 127005875298467) (lf 136351522422836) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 1035940071327088716) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 6493947543058389352456) (lf 62129454063665) (lf 62129454063665)) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 8486421107193269551156) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 1053954470105088076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192074449) (lf 6125039683181291503624) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552966797) (lf 963869287578779700) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 128655075131446) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 1080992560946430042) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 7969849205141493235732) (lf 2056427) (lf 2056427))) (node (node (lf 10256777031044682629126) (lf 1117021361723605098) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120623157) (lf 954865382295502906) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018337) (lf 1130534358286712852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 8560262132181328658494) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 963864884968865836) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1035933474257403968) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266164902) (lf 1130531061228175402) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 11543085063))) (node (node (node (lf 106663500726404) (lf 8633941003393546321948) (lf 106663500726404) (lf 106663500726404)) (node (lf 10994520700901422022666) (lf 8634040095779488186420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62128917192781) (lf 1035944469373599828) (lf 62128917192781) (lf 62128917192781)) (node (lf 64877763379250) (lf 7969930263337716285448) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731789) (lf 12483625018) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 963870381855916086) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 1117024657037197412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7231844337501482516506) (lf 3195139) (lf 3195139))) (node (node (lf 14563942549) (lf 819749696221659180) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276699) (lf 8634112156672061128762) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976446263456) (lf 1130493676758532122) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277113) (lf 8560262142076933308496) (lf 3277113) (lf 3277113))) (node (node (lf 2617548835) (lf 1116987273641754668) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 128656551526476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131957033582760) (lf 1130525565012131902) (lf 131957033582760) (lf 131957033582760)) (lf 1053944574500093959))) (node (node (node (lf 11074117765) (lf 85768618590236) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8634112153373526245428) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 9150639019429028773972) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 7305577262904345001996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 15033761888) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1035927976699265078) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1130514566271811592) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 8191120070829955956772) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 105564659515436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405495) (lf 7896125303430559924288) (lf 106115691405495) (lf 106115691405495)) (node (lf 57181383442500) (lf 1130500274231050272) (lf 57181383442500) (lf 57181383442500)) (lf 3162443)) (node (node (lf 55528894275619) (lf 8633895980591412068404) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 131955757547606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444022773874507946) (lf 1130534361910591562) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 819207))) (node (node (node (lf 11342520453) (lf 864785697729937452) (lf 11342520453) (lf 11342520453)) (node (lf 1062946280693907596) (lf 7822284278442500816950) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 8634112172065223917654) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 8560027917512914272268) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 1053959971824025686) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 9150449853951027707962) (lf 4228309015) (lf 4228309015)) (node (lf 6510338135) (lf 1130514566540247052) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8191291210914331230250) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 128654404042796) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953452704) (lf 8265105220901695832128) (lf 12953452704) (lf 12953452704)) (node (lf 4353927054535982596134) (lf 1130500274633703462) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 3162479)) (node (node (lf 810742502202318980) (lf 8855301945472603127860) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 43985633099844) (lf 16643981412) (lf 43985633099844) (lf 43985633099844)) (node (lf 7449960527) (lf 5903633718300100444168) (lf 7449960527) (lf 7449960527)) (lf 11275567132)))) (node (node (node (node (lf 286731) (lf 8633895967397272535068) (lf 286731) (lf 286731)) (node (lf 97318121808009) (lf 7896161325630509187124) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465227) (lf 9150621000632472748108) (lf 5436465227) (lf 5436465227)) (node (lf 132506789224625) (lf 7674593206973476683784) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112161730035853) (lf 1035926881616838708) (lf 112161730035853) (lf 112161730035853)) (node (lf 1369155863667154988) (lf 918834385582129206) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 122609976533143) (lf 1053965465221365856) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 8560289130689348747284) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 7822230229749414133804) (lf 12282159251) (lf 12282159251)) (node (lf 171531867439156) (lf 8265105217603160948794) (lf 171531867439156) (lf 171531867439156)) (node (lf 53332622901280) (lf 1130494776001740822) (lf 53332622901280) (lf 53332622901280)) (node (lf 3244331) (lf 8560226106682844512324) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 1008900880974168108) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 8634112159970596012096) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500755045) (lf 1130512369932877872) (lf 66527500755045) (lf 66527500755045)) (lf 98962757812235))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 98962758123572) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078771728) (lf 8486511196778003169364) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007251) (lf 8560289124092278980616) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 1080966176425508922) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 8634040096878999814198) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 9150666053121420951658) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 7231979445490303877146) (lf 3260675) (lf 3260675))) (node (node (lf 972865490509791368) (lf 8855256905078282829868) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1126004372998013082) (lf 9150639005135377612858) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181475939) (lf 1130507970409906202) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 8560289168072744091736) (lf 3277119) (lf 3277119))) (node (node (lf 6644097059) (lf 8855491092258906521644) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 14227816532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 1130514570298343492) (lf 61030076801099) (lf 61030076801099)) (lf 918839882200645643))) (node (node (node (lf 13221798021) (lf 8634085118581622439964) (lf 13221798021) (lf 13221798021)) (node (lf 24741830492172) (lf 9150666023434607001652) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916691) (lf 1035945568885227606) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 8191020978444014092300) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 16107503728) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8634112154473037873206) (lf 1482805) (lf 1482805)) (node (lf 50033282596890) (lf 1130534357481406472) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211535) (lf 8560262117887677497380) (lf 3211535) (lf 3211535))) (node (node (lf 102265051635858) (lf 864785692495446060) (lf 102265051635858) (lf 102265051635858)) (node (lf 105565935583414) (lf 8633995066380284166208) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892455) (lf 1130517866417356832) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 95119098552483) (lf 837768493448773684) (lf 95119098552483) (lf 95119098552483)) (node (lf 129206375243971) (lf 15435874394) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 1130531064717836382) (lf 16175177933) (lf 16175177933)) (lf 16643981323))) (node (node (node (lf 352267) (lf 94569275015212) (lf 352267) (lf 352267)) (node (lf 1450151) (lf 864791190724673590) (lf 1450151) (lf 1450151)) (node (lf 9003002017000365523092) (lf 123152013983834) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 8560172032700990390284) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990677) (lf 126455112319066) (lf 12147990677) (lf 12147990677)) (node (lf 65425170161703) (lf 12482986042) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087639) (lf 1130531059214909452) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 8191327243009885143088) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 918828888695078956) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570601027) (lf 8855401031261475225664) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777095) (lf 1130514568285077542) (lf 131407277777095) (lf 131407277777095)) (lf 3342703)) (node (node (lf 1324114369164140550) (lf 117659824472116) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912724082885) (lf 131957099724906) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 7231799291609604079624) (lf 16175194343) (lf 16175194343)) (lf 7084324429206577840156)))) (node (node (node (node (lf 548899) (lf 102265050841116) (lf 548899) (lf 548899)) (node (lf 792726454291169416) (lf 8486457135990288580660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214727) (lf 963886874530332756) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367650955440) (lf 7969786148149640167432) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 253969) (lf 864791195288076342) (lf 253969) (lf 253969)) (node (lf 11879686313) (lf 9150503894947532996662) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 8855473106447699329120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986733119) (lf 6125057705276382412822) (lf 7986733119) (lf 7986733119))) (node (node (lf 117659959222418) (lf 8633886968994110799916) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576115739) (lf 1035930175722438714) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179345) (lf 1130512368188047382) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 8781560015069509140550) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652048) (lf 1080958476085837868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940561512599404548) (lf 9150639008433912496192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361843598311524) (lf 1130525564072607792) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 12214255627))) (node (node (node (lf 4630618117) (lf 131951865233436) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1116991671688183860) (lf 129204227498147) (lf 129204227498147)) (node (lf 15034097868) (lf 1035944469373681748) (lf 15034097868) (lf 15034097868)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 105564391292992) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1035927976699183158) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 1130488177992351752) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8560172040397571784730) (lf 3350935) (lf 3350935))) (node (node (lf 118757994430600) (lf 7527109346167288709164) (lf 118757994430600) (lf 118757994430600)) (node (lf 35738356244535) (lf 12885639232) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024035) (lf 1130517866014703642) (lf 6913024035) (lf 6913024035)) (lf 3195205)) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121538) (lf 128657088397396) (lf 126458200121538) (lf 126458200121538)) (node (lf 60480320978986) (lf 1130514570432561222) (lf 60480320978986) (lf 60480320978986)) (lf 1053947873035026443))) (node (node (node (lf 319495) (lf 1080949679992897564) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 837769592289312822) (lf 130304007577771) (lf 130304007577771)) (node (lf 46734814781461) (lf 1008923970986836054) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 8191029985643268849676) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509573) (lf 963886879764824148) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140413874196) (lf 9150639002936354357302) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101304989) (lf 1130488178260787212) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 8191210143922015158310) (lf 3326223) (lf 3326223))) (node (node (lf 12483518610) (lf 9150449846254446313516) (lf 12483518610) (lf 12483518610)) (node (lf 35738356162593) (lf 954868680159297600) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 1130496975964553252) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)) (node (node (lf 95119098552453) (lf 105565196386356) (lf 95119098552453) (lf 95119098552453)) (node (lf 15705145547) (lf 15033204832) (lf 15705145547) (lf 15705145547)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999)) (lf 128649974726663))) (node (node (node (lf 42334217707533) (lf 1053936882079842348) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 9150449851752004452406) (lf 1564843) (lf 1564843)) (node (lf 52232775720983) (lf 1117015860944044122) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 7231817312605183361044) (lf 8121032793) (lf 8121032793))) (node (node (lf 14295670933) (lf 123156577419360) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322647) (lf 128655343566906) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054815) (lf 1130491477332590612) (lf 6376054815) (lf 6376054815)) (node (lf 3277089) (lf 8781650074967428808752) (lf 3277089) (lf 3277089))) (node (node (lf 990878240020267148) (lf 8265096202707324796972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644392003) (lf 1035933474257322048) (lf 6644392003) (lf 6644392003)) (node (lf 127008828350631) (lf 1130534359494672422) (lf 127008828350631) (lf 127008828350631)) (lf 94569274638343)) (node (node (lf 12282306727) (lf 126455917625396) (lf 12282306727) (lf 12282306727)) (node (lf 112713566560397) (lf 8265105227498765598796) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 6051225685288554807304) (lf 62129856913489) (lf 62129856913489)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1597573) (lf 8855274910680699322396) (lf 1597573) (lf 1597573)) (node (lf 1044931881915941000) (lf 963869282344288308) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731143) (lf 8855401042256591503444) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 8560172030501967134728) (lf 974899) (lf 974899))) (node (node (lf 253959) (lf 1008906383364194358) (lf 253959) (lf 253959)) (node (lf 16174686377) (lf 8486457137089800208438) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 1053968763756265572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7919616062) (lf 8781505945485701529622) (lf 7919616062) (lf 7919616062))) (node (node (lf 10805764233) (lf 7084369473998944649260) (lf 10805764233) (lf 10805764233)) (node (lf 34088820293658) (lf 9150593969139103825978) (lf 34088820293658) (lf 34088820293658)) (node (lf 123709622460577) (lf 1130525562327777302) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326257) (lf 8781650087062056714310) (lf 3326257) (lf 3326257))) (node (node (lf 15100813469) (lf 8634085127377715462188) (lf 15100813469) (lf 15100813469)) (node (lf 112163408068740) (lf 13690945612) (lf 112163408068740) (lf 112163408068740)) (node (lf 132506789404841) (lf 1130512370872401982) (lf 132506789404841) (lf 132506789404841)) (lf 1080963973643681799))) (node (node (node (lf 10000343173) (lf 9150539909450900865052) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 8855446060660679245876) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 8634112170965712289876) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 6272559594774731063308) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 13691584588) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1008906378800791606) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454570708) (lf 1130496974085505032) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 8560262115688654241824) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 837764095402262572) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592287) (lf 128655746220096) (lf 4362592287) (lf 4362592287)) (node (lf 15772442819) (lf 1130534358689366042) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 12013887651) (lf 819754094268170292) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 123159664394326) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234498250) (lf 1130534361642156102) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 14227767307))) (node (node (node (lf 1188959098322862084) (lf 9150666010240467468316) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 8855274924974350483510) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734747664404) (lf 9150593984532266614870) (lf 46734747664404) (lf 46734747664404)) (node (lf 7986798679) (lf 6125039685380314759180) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645553156100) (lf 1053958872312397908) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1098977826827436180) (lf 864793389747929146) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008927826794610844) (lf 1130496974353940492) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277077) (lf 8560262118987189125158) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 11543461932) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624206496) (lf 8634031095177303195712) (lf 106115624206496) (lf 106115624206496)) (node (lf 65428391780423) (lf 1130514568150859812) (lf 65428391780423) (lf 65428391780423)) (lf 3178857)) (node (node (lf 810742502202319010) (lf 8265006135112823734324) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921925) (lf 136354475212896) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 6272559592575707807752) (lf 7584211047) (lf 7584211047)) (lf 1080992560946429959))) (node (node (node (lf 81000834017446539126980612) (lf 864790095776448564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958079) (lf 12214550582) (lf 1958079) (lf 1958079)) (node (lf 4353854988144777773126) (lf 136347495727194) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 136905708437736) (lf 7305649324896429572116) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136283269) (lf 128654135607396) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 918836585276473402) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15034212566) (lf 1130507970007253012) (lf 15034212566) (lf 15034212566)) (node (lf 3162407) (lf 8781532989073698357310) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 8855392013067104190508) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1008911876358930496) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 1130514568553513002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 128654135607307)) (node (node (lf 15503646887) (lf 7822338320538517733428) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 1080976068271882316) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129789796432) (lf 7305604282303086018568) (lf 62129789796432) (lf 62129789796432)) (lf 810733701544968220))))) (node (node (node (node (node (lf 286727) (lf 7527091322972686172188) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 8633995059783214399540) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898132620) (lf 1080976068271964236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074417) (lf 7231862342004387381256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 94568470126724) (lf 98967321526324) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695672337) (lf 131953610063926) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1117021358502264922) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 8191210134026410508308) (lf 2056379) (lf 2056379))) (node (node (lf 10256777044238822162438) (lf 6715425585324827770924) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120705079) (lf 8634031091878768312378) (lf 8120705079) (lf 8120705079)) (node (lf 53332689952801) (lf 1130488178931875862) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 8781650082664010203198) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 8486466138791496826924) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1053947873035321408) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1130534359763107882) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94564040146951))) (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (node (lf 10994736873683535806474) (lf 8855401024664405458996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12396644407632502292496) (lf 1053958868151517268) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 8781587002582412951560) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 102265856409658) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607913) (lf 8265105215404137693238) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769429) (lf 8855491124144743727206) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 6125057707475405668378) (lf 3219847) (lf 3219847))) (node (node (lf 14563844233) (lf 8264961094718503436332) (lf 14563844233) (lf 14563844233)) (node (lf 105015911211163) (lf 8855473085556978401338) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013430876934635680) (lf 1130494776270176282) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326265) (lf 8781623070961850581072) (lf 3326265) (lf 3326265))) (node (node (lf 2885984291) (lf 8634112148975479734316) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 131955086458956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093864) (lf 1130531062570352702) (lf 136355080093864) (lf 136355080093864)) (lf 12885426183))) (node (node (node (lf 13221601413) (lf 1053928081825939484) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150620987438333214772) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 9150666041026793046100) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1376356) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1053942375477182518) (lf 12282388627) (lf 12282388627)) (node (lf 51683154083914) (lf 1130517864806744072) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244301) (lf 8191210142822503530532) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957988797898440714) (lf 7527136367765052981292) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575611) (lf 8265060184905422045248) (lf 12953575611) (lf 12953575611)) (node (lf 57181383442468) (lf 1130507970812559392) (lf 57181383442468) (lf 57181383442468)) (lf 3195211)) (node (node (lf 55528894341157) (lf 8855256909476329340980) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 136353804124246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 1130525566220091472) (lf 16175177963) (lf 16175177963)) (lf 819211))) (node (node (node (lf 11275411588) (lf 11544100908) (lf 11275411588) (lf 11275411588)) (node (lf 1062944631225090188) (lf 7896071254737473241142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 9150621006130030886998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 8191102043237306908684) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1117010366607327318) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 112162668904506) (lf 3691307031) (lf 3691307031)) (node (lf 53332690001951) (lf 1130517865075179532) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 8560262121186212380714) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 131952938975276) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 963875880085143616) (lf 1597507) (lf 1597507)) (node (lf 4353900032388126785574) (lf 1130507971215212582) (lf 4353900032388126785574) (lf 4353900032388126785574)) (lf 3244399)) (node (node (lf 1368103) (lf 9150449850652492824628) (lf 1368103) (lf 1368103)) (node (lf 43985633099788) (lf 128658296356966) (lf 43985633099788) (lf 43985633099788)) (node (lf 13503521126143666995278) (lf 6124994647185017716744) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 92369446535196)))) (node (node (node (node (lf 548875) (lf 8855256896282189807644) (lf 548875) (lf 548875)) (node (lf 128104984289445) (lf 954862083089530932) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465223) (lf 8855491109851092566092) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919587536) (lf 8191102041038283653128) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918828892453707908) (lf 1053941280126353460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369155862660481040) (lf 8265060179407863906358) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 135804653068439) (lf 1080987063388242016) (lf 135804653068439) (lf 135804653068439)) (node (lf 137455329968348) (lf 8781695095570539806740) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14429642899) (lf 7896017206044386557996) (lf 14429642899) (lf 14429642899)) (node (lf 171531867521078) (lf 9150548933142830039098) (lf 171531867521078) (lf 171531867521078)) (node (lf 53332622835744) (lf 1130496975025029142) (lf 53332622835744) (lf 53332622835744)) (node (lf 3260715) (lf 8191327254005001420868) (lf 3260715) (lf 3260715))) (node (node (lf 53328528793629) (lf 94564711612460) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042086981) (lf 8855473088855513284672) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1130514568956166192) (lf 66528037642343) (lf 66528037642343)) (lf 837769590141796359))) (node (node (node (lf 4630585349) (lf 10469802012) (lf 4630585349) (lf 4630585349)) (node (lf 12550774955) (lf 1035926877187555380) (lf 12550774955) (lf 12550774955)) (node (lf 12396716473473078755344) (lf 8634085149367948017748) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007219) (lf 8781650052977196253192) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 12886278208) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 9150548930943806783542) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 1130480481410842632) (lf 136904298930391) (lf 136904298930391)) (node (lf 3285391) (lf 7969849208440028119066) (lf 3285391) (lf 3285391))) (node (node (lf 118757994446996) (lf 9150404810258172526636) (lf 118757994446996) (lf 118757994446996)) (node (lf 1126002723126591642) (lf 112163071557696) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778806307) (lf 1130511268944838682) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 8781695132953935151192) (lf 3309887) (lf 3309887))) (node (node (lf 3422904355) (lf 9150638997438796218412) (lf 3422904355) (lf 3422904355)) (node (lf 127008023044291) (lf 123159530176596) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 1130517868833275972) (lf 61030076604459) (lf 61030076604459)) (lf 1008911876090232839))) (node (node (node (lf 7231862348606289805445) (lf 9150593952646429409308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26391299260428) (lf 7084387493895012302902) (lf 26391299260428) (lf 26391299260428)) (node (lf 14430134467) (lf 1053959967663145046) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 8559955859918876213260) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 16644374648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 8855473083357955145782) (lf 3557187621) (lf 3557187621)) (node (lf 423388398255423514) (lf 1103463281961631756) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3244303) (lf 8560289139485441769508) (lf 3244303) (lf 3244303))) (node (node (lf 10470252690) (lf 8486367059599694495788) (lf 10470252690) (lf 10470252690)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 1130525562998865952) (lf 57731273482311) (lf 57731273482311)) (lf 3342667)) (node (node (lf 99517145063587) (lf 8486340042399976734772) (lf 99517145063587) (lf 99517145063587)) (node (lf 128656552321218) (lf 15704342618) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175177901) (lf 1130534363252768862) (lf 16175177901) (lf 16175177901)) (lf 963886874261880843))) (node (node (node (lf 614411) (lf 1008900885806055468) (lf 614411) (lf 614411)) (node (lf 1564849) (lf 8486367065097252634678) (lf 1564849) (lf 1564849)) (node (lf 9003002018649834291348) (lf 1035951066443415642) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 128654135607386) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841239) (lf 123157785346106) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 1130534357749841932) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 8560262124484747264048) (lf 3293467) (lf 3293467))) (node (node (lf 720662262378037388) (lf 8486421102795223040044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 9150548936441364922432) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 1130517866820010022) (lf 135805324288199) (lf 135805324288199)) (lf 3252619)) (node (node (lf 10847144912192639614982) (lf 12080332852) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301387) (lf 136355146301546) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943847) (lf 8191029983444245594120) (lf 16040943847) (lf 16040943847)) (lf 94568469331996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527109337371195686940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 8634031088580233429044) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 1085497268139327664) (lf 7969849198544423469064) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647185) (lf 12215189558) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 954863182601158710) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 9150621011627589025888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7449862207) (lf 7453232285785140805654) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805764245) (lf 8855247897879028072492) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 1053944574500356154) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1130514567211335702) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 8191327255104513048646) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919820304) (lf 1116987273641672748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 9150666030031676768320) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361844068098150) (lf 1130531061630828592) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 100061598367751))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1008905279289163828) (lf 129205167038635) (lf 129205167038635)) (node (lf 16107839692) (lf 1053958868151599188) (lf 16107839692) (lf 16107839692)) (node (lf 2023603) (lf 5903624713299868942348) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1008911880922333248) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 1053942375477100598) (lf 3959840803) (lf 3959840803)) (node (lf 15101272277) (lf 1130491476527284232) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 8560262112390119358490) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7822257251347178405932) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 123158187999296) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 1130522264061280282) (lf 15772475619) (lf 15772475619)) (lf 3227973)) (node (node (lf 12013838499) (lf 7527091336166825705524) (lf 12013838499) (lf 12013838499)) (node (lf 15436792007) (lf 131955623329876) (lf 15436792007) (lf 15436792007)) (node (lf 60480320782378) (lf 1130517868967493702) (lf 60480320782378) (lf 60480320782378)) (lf 1080969471201902599))) (node (node (node (lf 581639) (lf 8634112140179386712092) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 837769592960401462) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 8486511197877514797142) (lf 48933972254741) (lf 48933972254741)) (node (lf 974951) (lf 6125012663782550487052) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 116559507570772) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 9150666024534118629430) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 1130491476795719692) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 7674728331454972461094) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 8265096213702441074752) (lf 4362477601) (lf 4362477601)) (node (lf 65427989127207) (lf 1130500274499485732) (lf 65427989127207) (lf 65427989127207)) (lf 3293521)) (node (node (lf 99517145063557) (lf 7527136372163099492404) (lf 99517145063557) (lf 99517145063557)) (node (lf 128656552321218) (lf 126458870415456) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856929895) (lf 5682227753418909384712) (lf 62129856929895) (lf 62129856929895)) (lf 128649974726667))) (node (node (node (lf 42334217805837) (lf 1080958479844114476) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958059) (lf 112162400469046) (lf 1958059) (lf 1958059)) (node (lf 48934106488855) (lf 126450683117658) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528373178456) (lf 8191048004439824875540) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 99516339626117) (lf 1053965469382164576) (lf 99516339626117) (lf 99516339626117)) (node (lf 855784546461073558) (lf 131953878499386) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15034212566) (lf 1130494775867523092) (lf 15034212566) (lf 15034212566)) (node (lf 3293473) (lf 8781695110963702595632) (lf 3293473) (lf 3293473))) (node (node (lf 990879889489035404) (lf 954857685714108460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 1053947873035239488) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 1130500274902138922) (lf 135805726941383) (lf 135805726941383)) (lf 94569274638347)) (node (node (lf 15503532199) (lf 128654940913716) (lf 15503532199) (lf 15503532199)) (node (lf 121509793849485) (lf 963882477154910284) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 6125012661583527231496) (lf 62129856913457) (lf 62129856913457)) (lf 8633850931400998748188)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8265105214304626065460) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 9150548947436481200212) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8781532959386884407304) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 100066833236022) (lf 647199) (lf 647199)) (node (lf 16174817457) (lf 8634031089679745056822) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 1117019159478976612) (lf 1777753) (lf 1777753)) (node (lf 7382745150) (lf 7674728322658879438870) (lf 7382745150) (lf 7382745150))) (node (node (lf 14563942551) (lf 100067101294636) (lf 14563942551) (lf 14563942551)) (node (lf 34088820228122) (lf 1035930175722520634) (lf 34088820228122) (lf 34088820228122)) (node (lf 1013431976714764496) (lf 1130531059885998102) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178809) (lf 8781695123058330501190) (lf 3178809) (lf 3178809))) (node (node (lf 123708011454621) (lf 9150593961442522431532) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561454579844) (lf 123158993305676) (lf 116561454579844) (lf 116561454579844)) (node (lf 136904835915945) (lf 1130514569895690302) (lf 136904835915945) (lf 136904835915945)) (lf 864793387331960839))) (node (node (node (lf 11074084997) (lf 8265105201110486532124) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 9150593965840568942644) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107603027) (lf 8855473099850629562452) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 14228455508) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8634085132875273601078) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905995) (lf 1130500272620437512) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 8781650066171335786528) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 8486340038001930223660) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 131954281152576) (lf 4228341815) (lf 4228341815)) (node (lf 15772442787) (lf 1130493677161185312) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 14362116182) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498218) (lf 1130517869235929162) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 737291))) (node (node (node (lf 1188959098322862084) (lf 810742502201393196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 9150422830154240180278) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216432660) (lf 1035945568885309526) (lf 48384216432660) (lf 48384216432660)) (node (lf 7986798647) (lf 7231844329804901122060) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 1117009267095699540) (lf 10537312403) (lf 10537312403)) (node (lf 134152566636692) (lf 8486367067296275890234) (lf 134152566636692) (lf 134152566636692)) (node (lf 1826911) (lf 1130500272888872972) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8560289140584953397286) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 123156845821996) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567408) (lf 8855392024062220468288) (lf 12953567408) (lf 12953567408)) (node (lf 65428391780391) (lf 1130525563267301412) (lf 65428391780391) (lf 65428391780391)) (lf 3228009)) (node (node (lf 774711505958748292) (lf 864790091213045812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921869) (lf 15435874404) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 6493920521460625080328) (lf 7584211023) (lf 7584211023)) (lf 774711505353801756))) (node (node (node (lf 95118293049477) (lf 12080971828) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176731369638) (lf 123157516910646) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 4353854988144777773078) (lf 1053968763756265562) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 136905708437720) (lf 7674584206371291693076) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7822230220957683957892) (lf 136350717116516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 8633995063081749282874) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827030) (lf 1130514567077117972) (lf 1827030) (lf 1827030)) (node (lf 3211559) (lf 8781541996272953114686) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 8634085138372831739968) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1130517867088445482) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 131952670539787)) (node (node (lf 1035927981128999074) (lf 7896125296833490157620) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 121510062301325) (lf 1117004865827717196) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129789796400) (lf 7674539163777948139528) (lf 62129789796400) (lf 62129789796400)) (lf 8486313007608072929308))))))
set_option maxRecDepth 524288 in
private def p41561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e141fa83f31b7a36cc6e48057081e0da43578dcf09f613fc28084711eb91d2e3b887388d5f103c02b818501421b2c36786a30d561d4439e842709c20e92004cd99048a33bc0b58d05017601b434280091b8a3e141f98dbd1b92015c2078fd51b9e06140a1814781421ba43b986cc801336641228cef02d6341405d83db00da1a243428ffb1b92184c20680091f9e373c7be874b0d5e1bb40a38221190a066c1428b769efb01b41e2836f1b7a06747be400982861ba437686a70d5e1b343a580a100120f127fdc3db1ea60ff46e78db31f76061480240939f7e09bc6cc80b51b923d4c6e780931a423fec6cc409389be02540498fbf013a09d46c3806d0d0a18ec31881011f62402408186e10d4e1ba40a081430442130c6e28f851b7a127423d8841033a138c62c500985ce09e46ba500586d6050c1e286ed0ed21d2a7dfcd511f7e09d46c38fff200a0bcc6ba81a905c235447e69009201a403e1378d98a01b01541ab81e903261bf43b886f0a017064c0508fc50de140268028d510d1602940558cef199a00ec7eb8087200f04640b850059ffe18f43188fdea00700ec0334fbf82ae40047df8d3ca0031a1c0a84fff8d0e3f6c1a64ffd82063fd60f48fe78dca1da43814fdd8206016c36f8fc18ee21ada3c3c7730db1027604e82751b0e01b434386851fba1e1c4c9893904463f041a6894d05c209e41378d751b3207a438086ab0d9e3f9c1ab8d511fea04444c04ff58f0e11c427f8dcf1f763fec0504fe79f821a1c7f34fc1869e09d46c38fdd0f0e02740368ff504de36647e18fc11b9235447a98dcf1f763fec7e44ff59a423f7413c83491aea0b9c4924fdd84ea3f746c34fe784f23eb41a64fdd9fba0d3c04e806d1fce373c13c826f1aea366402a8ff49fef02cc6e44fe780da3f741a78fe7013a3fda7fdc0ad023a33327fbcfbb0d0a09e41378fd71aea366469e80551f92130c7e180a71fee37127fcc3f307a93f767f3809d0d0e1a14199834d05c20bcc13782751aea3f5c6cc8d8700aa06a40f48d3d00da1c0435586cf1fba373c7dd84c30142371405a80a71fef0f546e483f319dd3f766ba80550c7218c426f84ff091a161c7fb83571fba35440508f53016a37227fbc94f1fdb195c34c4fe7813a34847f38dcf1fee09d427f8d8708e23fb47d8c0b7017a3ec27fbcfe71b9e3484029809d069e09bc13a8d991b0e01b47facfc11f8635447f9cf531b913fbe02981029fcf3484029809d0d0e3eec2768fe700de130c69e815504ea02dc6c38fed069e3fba7f8c2d3006e072a7f7c68702a202741378d991f823f246a880a702ce33ba7f6c0530d0e0d341708279021635d47f5c6e7035207a47f4c6b30e093f9e27684df12c21a1431d86311b8a3e1424e89891fcb14b42d94fe382aa3f8601083d89fbf09e417e4fdd9f761a7a7edc26f06c93f6638280a10d661b4a7ebc6871f953f560ce84fa83cb3d4c6e741dd83ba006c0f24fcd8d0e05e40bd8fcc9fa706a40f44fd19f9e13ec6e7409d813a1a1c13c826f04ea3f3c6ba8d991b0e373c0d484ff09f611c47e8834d05c207a438186af0dca3f4c69e8155016e03140838d209fa706040888d209fa3026404a834f1fa20a2c69e871302f21a8c6a88709033e089409f81390fe13f46343815102aa067c0628d5102f634827e7c687031206147e6cd211a7a3f2e06281549f930a2c7e3c0a10e263f163b886ca9f871a1405a828b0e261a8c36580a1081a103c7dc4fc18d0e02c414587130e321a8c35786cb0dea02847dd8dcf09f614040cb81571f7e054469e4fbf82ae05640ad8d0519de3ef602180869f771a1420d84171f7336f47c28dc49f6f193c34d4fb58c7218c40fc857e9f6701040334fb19a7a3ebe34381549f5b18f431882fc9f5706841b24fa98c9212ac33f4fa789721cca7d2c6490d1d3e6e1538f9a9f47044417e4fa18716102a7cfc64f0d393e760768f998c963e627cdc18d06c93e6615d82da9f2f199c399467b8c8e19ea7cac65b0d393e4e0768f918c8e0af416d4f8f8c92112425684d901de11a27c6c649057a03d416d4f8b8cca12cc399c6470cfd1a86323859b0cc619f233dc59b0cf5111e31c862b1e9d0db626385450a8e186c1b680390aca069421f844707270e4c00b87330ee21a820dbc1b7036a0cba7c4c32b04ea0cba244c48d0912033a7c3c37f07a13e161bf83d89827192c16c4c07980e304c2c585911819304e609858d1815301e6048c070b1e300a7c1c28f1f031bf47bfc7710e250cbe343832e9efb123427b4f7b8ed21b922b7c5690ade19127bcc2bd05b13dde0db81b90c893dd630782710c2d3dce26984069ee318cc31f84969edf198c3404f6d881a10aa7b5c4e30a1d3da67a98f569ecf134c20546838c8e1a0a7b2c51908713d8e2d485a50cc619fa7b0c20d00cd3d7e10880669ebb0e942138f5b8e723d663b88750893703840e88024892b126c31a84948a37146c34745138a261a3a7abccc5098633227a8c3791ea13d561bb83b29ea7146427d4f5187da0f42316c63b0c5a3d3e26d868e9e9b0efc2634f4b89a61a3a7a4c6430c6a07e417e4f47877e13327a2c0cd029d3d0e7a18c310946316a7a1c4a5094e30727a0c44b089a009279fc2850c053cf615a833506353cee2708441098d3ce659984a5166d3cde53d8f35894a29fa799c2850495) (q (ReplayFast.packedGroup 6 0x32045938221051e1c4c35186cb0dfa0284494813f1a4d41266b78db71252107438286b30e820eac7d6c47109fd24a60d481ea812309e40048d6512523eb4048904904ea35dc82d90531b2202cc08e8d44a0ab0dbc1d35053807606a47eb8d2b20a61bfc38286a70d6641543a08d9520c3413c02a8ff91b1e13fc6cb847120bf36342b0905d86de0eb2829d05305c204747ff505b9aca09d46bb81a91fae34ac04880550d0a32fc05580af1a8a36447a982151b2a011482a86a70dfe07ac2b08d8d1f0a363c2d7905789862f3a82ad04f0e161d1c7fc8d8f0b5e130c11383c90482412e1ed808a9ff31a147fc501fa03e1c0a824c2791aca24a413a8d77035234447d6809500aa4114173901303d234ac38180bd203d4116343863d0c620bf41b2834c9f5b24a413c8d650012415c13a8d77208a3eb482a50458352413c02a86851fae34ac82281eb0a9a15846c68f852092363c05085af0d9a1a9c3a38d971b2a130c1e58367076541167eb8d2b209e015438087050d561acc36787410142412c0c28d451b2a3d4c8228d90a0b315841d3505780da411a82acd11209e015405086cf0d561c04173905380aa3f4c823c2751aed3eb6825901112e3404c6a249298012413c13c8d6500aa1a1c66f827500d235dc7d6834d125225c4050904b1a8a411c6889011031240046ca9051833e13ea823c1a900aa3f5c8248d2b1b1a06142b08d9503d63d4c8238d90a09705e40bd8d2b1fae3442824cfd71a5606146ca8d97891a13fa4b8c1a900d2015434286cb0d9a1b3c35186a70d561adc385870103d615542b08d971b1a3e146c785af044e091c6ab8211197e00a402d49299f5a1a1c1a6809304ea35dc66f82791aca002434486850c6218a405280a9014635146c88cbf209224a4108867d0c22365c09485551b2619d465485d9195524a666f8d57048e25c46c6856112520b9c6c5c11d1a2125c666f868b0d121a147c28f551b1e362c20485af07c225c2824c6390c6215fc2ce81a108713eb613c8009209236446b282751aee06a402a82e103d21c0435586cf19be01a4827863d0c623eb405080a51a8a412c17e504f8d0a106420e904d9b1e3e146c6504b99be01a47a98d95083e0284051811d197d3eb67d68fd71a5606140bc8d951ea63512824cd6504ea35dc0d4805505c207a438086ab0d9e337c03480a9082602847d68fd71a5606146ca90478e0a1acc3a090458826015427f8471091a36342b083aa93531a144d485e11359410e029802901463f32003c06d048a029c00350419f0a36e281fc0b7017a3ebc694503d9a623e14699503b80a602b405086cb0d9e1a8c35586b70dc640e602d800102053d7e01f8f5ea06f00fc033503580f20a2c819c6c520631dcc38a502f83364002816c6870d0a2974496822115a540ae81180a0a0531dbc3714b8f8d0a2e4c2f08b8ea04f02c41ab8fc8a04b0d5c6a450238dc640863b786cea03f3dec081471b8d661c6a80ed01d1a720624683501d8302061468e501b800a0e9a003c68505163f24389800700a6015c3518d0f1a2a1c247c282270b5e345a80cc06b00da34a280ac0b5015a331a808cd2b03023442807cd290302343a7dec16b1f79401602982d30616040c7e8871e9ffb1d1c1e34fd18ee21b7a7e6c05b1f8b02847e286b69f871da43764fc18336021a7dfc19b06c93ec634288750bc221ca370cf810515002680786e100121a24140827504c5202602a868701423f24367834f0d560d3438082e103d11b8613c8d750dc235447df8ffe8dc31b8400482591b32202466680ad04ae361c6ba81a900aa01b412086871f620d341a781a11fa207927d8cd7500aa18f431882e105fa07a48028fc10df907967e18fc91b923eec0f248098dc2002412b8d871aea06a44048157200234f47e68055023a34847d882e703023ff27e6c80902ae400469e863d0c6235447ff815905fa046468248098dc23f346a890131a7a40441708809199a014400482571b0e405435186df0dfa3f4c6ba82f31a423ec480bc1810205405680886e1001209646cc8809199a02b47e68d510c7a18c435b90051fbd404e0b39000a0231b8400482591b32202466680ad00a23f346a882571b0e0904343834d069e09e46ba81a905161c4c38b86a30d561bf435d81e905ce401469050098056016a802c051022e372e02d802b1a0920267e68d510d0e18ec31890051aea40241a6811d033604a40d08d211b9613ec1738dcf092e11d440450099f9a3544802863d0c62047417e50058dc23fee0228ff38406019a7e6c6e1001209646cc82571b0e3f3405882791aea06a47f982e120193fce0c68ffe9f7f1b8400482591b32095c6c381a900aa02c41208fbe9f9f0d5c1454fbf86ae0b841458f8103d13df63b886fc8dc3002404ec26f01271a2413a8264801309d46c38fbf04de366404e824519de090c6b08045010e059c69e8157013a09d46c38fbf04de36641228cef04863584022808702d63414045806d0176024c0048d2100a6060480481030dc21b8c35386ab0dd21b3c0a180a11eba3eec6e28dcf081a3fca004c093013a09d46c38fbf04de36641228cef04863584022808701160f6c03680091eba37142618dcf1ea6372427f84711efa12346de4f7d881a0dbc02b83a50e721a8c35b8751085217ec0318dd11ebe33327aec3db0d0a) (ReplayFast.packedGroup 6 0x130c2ee8c850c2216846438c792042264c113826303a61c2c51886a7060a1bfc0f450218486151a7fecfd7203204e4004809104f21a1c3428d631a5201542b08d7b1f0a365c7fe8d7d1b0610640c284c301421b2c36686cf0d461a9c35587130e8e1c0481081e920930b841a6834f0bba0a42810c6850ac235ec7c28d7d083200542f083ca831f011404341399fae002404882790d0a04e47c28d97031e09d46b18d831a5235f420f8d5f80de3ff402a8d971b061a1c0c28d5f01423f24367834f0d560d3438082e103d93ff605880ad1a86047465e4d5f9b2e360c261818500de01547eb82410faa028405680a7197a33744d4d00721051f56120806f00aa1b3436786a70d561ba43a3870103d6004400a8143078a055c1ed8077011a33720c7c1391b2e3f5c004809104f2063c3ed85af1336349c3ea8d70933701b402a81a9125224fe11386ff10131dcc38547d5801209e40488139031e1f6c2d78419043e01b434486850c7218c40c284c30faa31fc4c9857f0b3e167413181d3190e3214518880906123f22404c68505122ddc1828349156d1f6e0368d970d0a3e147eb8d331ada37040c281a9083e202405880ad1a960474662418f80da365c3428f851fae09041218245031e17cc2fc8285050e1f6c6998d6d1b82061402a8929083e3f6242cd0210e011f6e34284190b5e1f6c49f805510b21f5249fc4190b5e1f6c036868520d624fc3558701125235bc6938d530986011421c8b77010e067c1b2493f8d0a1b3c050818509d605fc2788d2518e2348c5bb8045033e021a3edc06d19d6357c6b88dc7008a0154045892907b60ff437f8db10d4e0dac7fe418f9b2e3f5c0c784190b5e179c3b386ab0e021f6c6b887dd80aa24a23edc6890d0a1f74308859d0fb624fc63f47dd8d0a1f74642893f925221662618d26831f0914121824100da365c3428f8519ca35b46ae8dc100aa24a4022841f0dfe1c0435386ab0dd21b3c3b385e704421a147c28fd71a66021c6cb81571b82107c0c280a1028202c405d8d4b1f7a33fa09cc2790d0e18e431885870272063c42c822115e521663428be68447090c120806d20a61a142fc9081050a0a1c1108b8d18fe088c2ef8ff910b2028409f84f11a723d4c1b2485980da414c36686cf0d4e1aac3a38701125235ac6b68d5306de0f1c022904a844701b48298d6f1b6e34d4494841d20f21c020c7c18f027201b413c90530c6218e42c38fd70012024434482231a4e06a449486fd0dfe1a8c35387130e16089c2d78d331ff2184c69a80b50bf2418a111c6890272088c0c7806d04f2414c31886390b0e0024048893f0c26266c4d488590bf235bc0d489290dfe1a9c38585d9044d21663428859010a0f524d4c06d0d0e36fc83d8d6d016a17e40d48809190204fc593493f8272088c0c7806d04f2414c31886390b0e3f5c004809106663fe449f899b1ada06a449486ff0d4e1c2c11385d910b2401c3fa499b8d0a16bc5f3493f8d12087c13186850be618442d082110fea16bc63f8ca909863e7a3facd6d198a24a40568f828447063c09c806d04f218c431c85871fae024400486890d0e1a144c8893f134e26a411185af0bca184c7fc8d6d1a6604fc09e88090fea02c405690071ed2352a0c7c13900da09e482986310c72161c7eb800901221a2c34486870d0a024c824817320e2422412280a7132224fc4d389a90fea088c309813d20fa349c691899b031e2022844c06d19b6335466b8929016205e47ec507d8d0e1a144c8893f134e26a43fa85af086204f41ea8d32a0e31a14209841f083a41ec6718db71b720f5412284fb086226a2824c091001241c48248413083e10746db8f531b7141c605680a7023a32ba824c093027209e431886390b0e3f5c048800920e241224d4c685134e17644d45071a0a63f5c7a9906b048a258a835c06d19b633546759071125104e613c90530012024409c82751ac635ec65e841d015a41ac83e8cdca10f028403d90858d961dc4361506ba0d604e613a827920a618c431c85871fae002404886892032358c6948d7b083a401c09c88590c2208441318d55034a07ac37e86a30e26420c66e80a704920a3a841c03b010d1ffe3fa87ff038e214209cc6890d0a17dc6c2821104c635540d281eb0e021aac36790810272176442b4139827204f405082871321420634386850bb22c9242cc68719022c9c09e8858a00f1a2c08e9006a0ff1a2c01d803d02e941f6014907500be07ac35b80150d461ce41d3507b883210746da50798d5604fc83650778e86028435a86d4a0eb1bf438286a30d661adc3a0901aa0d709e413a90530c6218e42c38fd7001202446b18d7b197a1074056906b1ff235f41b783a70e721d0435186b30d6e1c14839c05f000607aa838c701030a41be355906d8d9e0282835c6890c26405434390191a5235ec6bf8cbd083a17e46408b27027e41a605086cb0d9e1a8c35586b70e7a406e80d805ea0cf0da405083a70d9e41963b7873c9b03361433a8d80a0b71c143ad8740a09301b482986310c72161c34486132092416c49486fd0e021a8c35587130d9e418c2fc8db71a6a371c20e81850141418e3438685194e2c9c110828ea0b701b434386851ade349c6b884130bf206146538b2701420884369871b051d414e02a80571ad5412603686870d0a412420985f9194e))) (q (ReplayFast.packedGroup 6 0x1b3c35587010d961a8c3898687125241247e950638d0a0f541f983db005201ea825c1a90ac207ba810c76f0e01407605680a7195d402634286390c623ec443a857f0b36176443b4ffd849209146aa4fc18de6347e3b786ba8e9f015480442238d0a106420e81399ada3e146b5409180a60284811810a800f09e4004809102721d3c11180071ad91ace238847b09fe35c2003c6851f0a35ac20e8d0d00a6412c343863d0c620bf4822834d069e09d47fe8d63000e01b466d80a11ff21b2c6b786a30bf21a9e38982908447088c09c8009012209e434386850c7a18e4318805505fa41141a682750d4e3e141ec858700420d9c7d78d1f1a2a343c20e856112521c143598741074d36ee05a80a09a3f1a147c2834f0d0e0b9c68f8d7b1a52158455a8a59027a066c4054d1f80aa1a1c7e986fd0d461c4c68f80b5014e0fcc2b08a590bb2088414646a784f204e482282750d0e18c431e82fd069a0d3c02a82230e9e002404886891a2e1a9c17381a903d21bf43518713194e347c05680a7198a339410882632115347e2ec8290994f1a2431c86310c2215fc83e8dc28fb715542b08dba844704e413c86870c7a18c411182fd0699088e09c82230fb609d468747db84461d3c09c827900121a1431c86310d4e3e142c387db04ea358a3edc6851f0a18f431882fd04ea418c6bd46a784ea35f2111c74f0272024413c806d208a088c68b8d6d00a606a41738fd30dfe1a9c38582270482090c1228d5d1f823392111c27902724114318821f00da0d3c3a7800901221a1431c8f8507b2161c0108faf1a3e088c68687db1ad63ff4108841d204232ea111c6310c721a147c285870c7a0bf410f86890446184c2108ff91ea64074653908907e636e420f8006a1131a14831c56120870b9c5664ca7843e3454669841d000d088e34290431a2a1584653899b0446091466950438c6218f417e82e720a1347e318863d05fa1a24308905120860b9c68f43f38d0a3e141ea8ce307e636da821c6851ada35cc7c285f71ad6154c6534ced816202b465b4b8f8d121a1431c86310c2215fc5c78285194e155467690131a752e3e3428b8d0bba2e3a81fc70b202b40c41474d1f8d121a1431c86310c2215fc68f85f70aaa329a3a7d0430012106409c809104f21a1c31e863105fa41141a6834f04ea4054687874f000e334c81f82410486342c7e0c0451f8140fe2d7806f20c6266a3a7c009027209e48228275202a343c2d786870c6218f417e834d01221a143a790012026067c0498cd309f6091468e84f113251d3e04a8009027209e48228275202a343c2d79043083201bc04886891a0e40747a986130e9e346280ac2790272411413a86870c6218f417e834d2086024400486890d0a40540c082e7205e403c80e85af1ea6184c69a85f915a51d3e2fc874ea02b09e409c904504ea1a1c318863d05fa0d341a7818d208601540048419077601bc048868505ce40ec844903f197a16bc0038fd3156e32bc38090130d5632d43678f69202a028281fd04504ea1a1c318863d05fa0d341a784190d121a1410882632116048c81f85af000e24ac66cc24319b140fe81f8d55200a33e2845c19b2105422634486390c6218442bf90510b5e361483ec5f70aaa2b3a828c68515a617745665043801210640378139012209e434486870d0a18f431c86310c52343413a8d630b5e0bf4822834d069e1f6c7fe902119760844308857f1ae619f42fb8ca7195a1634650502180a602b40508fc920861b2c1208cdb0d463ef435b900919ed3ff60c081891a4e35c482890008fb7358c34486850c7a18a41318d53042a0b64121891505a6048c67b413984ea04e22aecd6d0ac236d209cc1391fae002413c90191ffa157435a87db1ada17848105033a06601f283cc7730d89415e7e3828ea04309e4048904b00121a147c28d6b0aa635cc2ee9020a09702d40538d6f1ff2336a810c00904f21a147c28d6b083a414c048868920420a3c38986a320fa264c64280931ff2184a810c6850d12091466d8ff90c262fb23edc00904f23f5c09c855d0d6a3ff480c80910d0e1a1402a855520423e146cb87db1b8637041208243048a107c0c28d5d19ca08440228cc5015a028436786ab0e023f4c170834d1f823ffa810c0090ac206a402a80910d0e36d4810904b044e1c2438586a30d4e1c4c37f8fd305c20d341a7828d051617e40538db71ff2338a825c5e10011408600485610aaa36ec0488689048609146ad8ce304223fe43098db7202a104c2fc85e10e9f06a402a86870d0a32145959079027e1a8c05087130d9e0a44355834f0e020d341708fd28d6b1a146938d330ac23e14698455d9ffa3f5c80c81390a9a024413c8009083216bc2ae8d2700aa15542b08d3b1a6240841208243048a349466a8211008a32d40568f550766022c697836707b600bc1e3874f00be1ad4360502183520154825455d80123ff409c8279066640842d790571ae2365c6b5855d0d39415e3429056a0fb1b2c38482270452069c09f8d53014208440568cbaa043002409c83330abe408434e50798d961c24050813f045541c66db8d971b8d41ae6718d9719d53da67b48cb6a0c706a402a85af20971a1c11387090e161a8c35387130dfe3f4c170834d069e17741465021827200242aa855b1ffa06a402a85af1fae406404886890d0a) (q (ReplayFast.packedGroup 6 0x33c41698d0b03b6066c45d8339013a344a69bcfd711ee06ec34586290c621a1431d811f022e19fc69b8469120a237418284a31142044447248f78d0a1a1c0dd88ab11ee0ccc19c9014a06b341c8458cf091ef06ec34288ef0d1640d44828f9f09be138c27688f711ca12c429050358d0a18a4318867f096612ec47290a111ed40561b088ba8daf0bec45041bb83761b5c43190b11fae42cc68990351a8e05ec0298d890d161a1c0aa8151004203040bb90b71b1235e403680b10d0a0f646cf90b504f6359c4cd81a90a9a089c2f8870b0be6405285acd891af201b485a8da8a16f3f5c689817b00a61a147d8808504ee0f546d48d9f00de42d620c9026a06b42cc81a8fd71a26014c6c486850d0e05540a89013004203040ab8ce119fa01a4053803100f21b143b986cd0e2a42d413b83d9051e36a46cf85f9083236840508f530312369285ac6290c7a18c4344868504ca254417d82db12560c0c48a50359b121a1c1a7836302aa054480980c102ae338467e8069014e00c481a50b39fae42d4859863d0c620bea85ac63d0c620bec856c34f0d0a1a1c85650b190c61a143438d2d216242d41a790ada13642b285ac8631a5a42c436b90b386be42a27bfc7091efe0a2a854c6850d0e42a2858c8630c7a18c40fa82f8a15f17e459550ab8d0a1a1c4a0833912a124fe02a8d29203206a449f8fd2a153426c57046d78376218c14a86d6a12b07e417c46d78dae34b484a863d0c621a1419c833f12a224ac15389ad05f208240fc8d3b134e162c4d1509b867e1a1419c8a708daf3f5c34386d70c7a18c417d90950d0a42a4151892b12a20ce484d8d12a15318f431882fb212a18a434290a914e22e4c19f8d1305ce359c104867d1b4e2e542c88b86a153425419c863d0c620bec84a86290d0a344c84d90a9041e19f46d38ac715aa164456950a98d0a18a431e82d91ab22714167831ca13718a431e86310d0a0b9c18183071ace080410482d9213542563428687052a25020ddc863212a06ec85490aaa15b0cec52d50ab9a5a1a1434390ab05362b82855c6290c7a18c434286870676296c17c820104120b6433e89d106122cb2854c6290c7a18c434286871fae0bec52d90a915c20cec6898303060e0b9c4e88b2d1ace0b64102867ca1531a1c36b50958376218c85482411f623f5c31e86310d0a1a1c1af82fb15c2296c19d8d891af20d5c12290951a8d42a60dd88630d0a1a1c6968d2b06be0d4457050a78d1210c430950a584561c34385876f0ee61c0438a8fd312520cec2a690a3852217cc2f850a18cb2427e272869ca13b367c20c8da89f631a143438fb0a13719f4525509985360d7a84ad01319c13ec611f801f1f5d0ae60d1823e83770ae41998fb106420adc15a82af03763f5c314863d0c621a1434382fb138a0b6c816c0c102a906ee12086850d0e34a411f801b004606d40dd826b04ee0f646928d271a5634f4699824900aa07a4037841919aa1c14045875b07b61b4c3a683c706d634bc1fe8d35016a0d040504fb186663ec419f833920594236017805ea05b423412086290c7a18c4342902d06be29c417c8b8703f208145c6867d1a7616345ca502d8c5218f431886850402083c17c867d1a7629c456a82a7205a1644563508d848218a431e86310d0a349412182471a56335416c908d05f207e4104867d1a7642545208a450b1a292a84ac2410d0a071c1698b8719e63ef41b0508d8d0a29c44e2836105a63ef46794fb1867e0ccc19c8fd70c7a18c4342868705f629c436bc3610336054215cc31d063e0ae415a82af0dad1b667eb82fa8daf1b6443182411a5a33048048ce11fae344c84181671a8e05ec0b48cfd00a6040c36f86e50ee21da436b87031f623f4c01b8d6704063562804c247048a35641068d888db3218c69690091a8e404c67080a30db1402605586d99ed2014402d86b70d721dc43b986fd0db23f4c6b38fb119c2091c1228d59040236227d8c68702d233f406c815702a105a634381689ed31a1c014802b19c233f40b4c0c102d2054a43bc19b02ed218e13e826f000d1df615a833f063913c63be84f090bf0ff4045477d8666187418e44f1850209f413c80090eea0ccc342885f050a0a1c2ec85df11761df418f869d048a13c43518cdb1a4e404c1b2485f8666218c42f886d855e0c72431c27d001209d4314863d05b6422c80c8d3308321dd413a86290c7a1a14004827905b20b6c024908b212e349c6948cb5120609140568cd50d464244045843109f5217e3ba82750d0a1a1c447822104f2358c65e8d29015a3ebc8458151016e33e40ab802b01b21d3c3bbc6d90ee61ae23bac275050218a431e86390c621a243428687211a09f4004827910c621b443a87770eea3ec480485d90bca15fc2c3887910ee3e14327861310e214b484a8f69212e422c7eb82fd10c20c1416d885e9ed304fc82b80ad01623da284bcd290b5e34ca84ac86d0d0e218c34586290c7a18ec7af806705b200f4020885f08da0abc4349093887e18927abcf571969424609f84f11a71423e4cb84ed13154236140827d000d04e620d84170271422e0608faea11342248458cd102b23352845c15f02b633ca844ccf51a46057466b507d9a9605ec68b50499a8605e40bd8d291fae343a7fec7710e1133667fe8cd919b91aae3428d7d1f0a35ea351c0550142) (ReplayFast.packedGroup 6 0x36946c180ad0352060c6e68db921fa0f0485250fd80a202841ba86cb0a9a1dc47aa86b7211a36c26e6c685082a0dd42a685590be218146e6506f89823704262908700d601446e380af081a09ec13e82771ae236946c181a90306028436686cf0ee61dbc385870104563f4c2d890fca0ab103402890548aa301441d344c180d61a140c284c304e209ec13e9101098244ac6cf8d891ace0f64056915d06ce36b46d3854d0c0a17c2260d101084209dc13d82710982130c0c2908700d61a142a88f8507aa3fe41ec83670aae42cc837843122b541be02886850be215346d691531ad536b6028841b20de36b2859c0ad0146337a6d6c0512165155e261818500d601448a286ab014600a420d8fcc8aa309dc13d827100a235f46c78d6d015a06a48a985ed0c0a370c8ae8db51eaa36b4017805f0d6e1dc437e892903d2155c2a882e8a2bb02b420d855920d1454e0d486850be215342778374a20309f42618685220244ac6cf8da107aa0f641ed83670d5d440613d82710982130c0c2908700d60144342915322ba3e141ea83d907b60d9c1bc91010a9a17c42f991611b2236dc6d780ad0836458e0178fcca2c306140358051015e10448afc0a10d961dc43a88428a203061403591011b2236dc056841b20d144060c2806b00a202bc20886af220235aa8aec0511b7e35b40578411035202841ba86cd0d9e1dcc3b7870b0e0208ac0f4853121f9456e34384e315dd45661378d8ea2af33941329155848a441a8a9c4c304ee454c3555087a10e455413e8da4a2ab0c5c13b8d82a10f4554843827d2255421e8aa84c3027a04fc03580510d0a106c8ab842104fa442c8438d9ea2af130c8aa868b0d121a148ab83d507b20f6c1b38379081601c413e86af2215455e13e8d9ea2ab0c5c8aa82772251455618b84c3027a04fc03580510d0a106c8a9842104ee35f48a2908787aa028c01483db210d454e261868522a20f541ec83db06ce1abc13b8d7e8d5f01ac05786aea2a309dc6be514f88e204128a6c685179d452e6e7847b1a4145266758ff91b8d451e6778ff91b9144ee89d8dc4a21736946d08ce10986442a8a2cd8319ba35fc2618ff91af9450e6de8d4920f6104c0ad83f280bb001402e51419a26345c89fd113079543b634b90eca27b448c6bc513b8d2e370289cc317035f16bc262822b0d2606ba89bcd1d0986345a89acdcf09863ee2899cdbd0d2e36e2898cd210832345a897c76f0d5144b635584191b0d3ee63428fb8a2571a146ce8da51f0a130c6cf51298d56130c6c1512780020172892c47b0209335680c9125029202f466a5125a19e0c5c88e5123a23a361a890c3db07a906c60288104835f06c40d78624a12f13c484b8d3c879716bc1e5511f8d2e371288ec6971b05446e8468d2ea23311c488bc0bd0209445628390cc902b056c40a5113862e004c00a8149078608aa888c6971b2941a60289068a21f3e146e0507ba0f636f420a8dc4a21b1b2c050510b9ff2367a884c05100c5441e1aa831712611fbe0ad82450fdd441605090570d961dc438990e91af2090c6ac5103a03234a4880c1a906e940f63428417083640f287fc685082e106c6cf90419f0a36721b9d0411b810c662d78b1707960c643488372a1fb0bb4174c2e90c493f662d78b1686eb3f640f5437386e60dd431250df8d0a106420e90dea1f702b47ee46c980f21b2438250e18676438287cc68714d20cfc56d50f780a200b402d50f5862e0d0a7e2cfc500c543ce0558fdca1e3361c1288d60a1df014402e50ed8b5e3702875c0290056336c0b48cf682731a1409c50e986aa0a42873c2e51b3d43961728d78a1c7141c2164fdd80a240e43ad870503d200440018fdca073014435f86e72071407e80f8fd29f77107c7dd485990b207b2870c6870672295286fcd4b1f0a352286ec6971b0d436e3b4872ca1b3105c05050d79b120bac68850d5a15a2b82869c6d3044a1c463ad8710a19f433c69e4251836a0942868c73d0749433e18b8d868ddf060c03586ee8e6f1dbc39b47438e621d0a377c34302821cbc3ad86eea10b421405050cd814210b47ac86ca8eef1ddc06c50cb817602e46938fd71a1943266bb83171b110946342868704a208fa863cfc10325431602880a300f20174861cd1f0d8d430605e8102a17f110427084c8a17b01b411250bb8d1209a41358266a1730144055817b0326040c81486f2a16f1da438750b5807a019a859c73d074d40d631e863105f11b263ad86c884b315c41db418f84b2063a69bc1a10a4d1ac63ad86b099ab347434b8d208927127408f8492971f006401d817702a524fe1378d2a91ef17542bf46d7a0521c32278c6290c7a1a1434381bb0dae22ec2788155018223dc450830305b6223a47bcd37020218f431890b305f513c634281bb0d0e22ac36b88bb067223dc47786891a5a09bc1a68d2b05c209d413c827d1a52349c004893f04820a141218245171e240c6928cd50c263d7c7fc84f08daf34dc0dd86850dae40d469690b511420b9c13c8d26a16b1b5c81a8d2d216718c431e8d3702023f7a81ad02f11ed1b5e69b81010d0a1a1c0dd88ab0c7a18c4199833f0dad34de34281bb1a6e223c31e862905b6034481a88f6a1631b4c0505035822e40d280acd2d1fae344a69bc2cd11ee1a1434381bb115634dc683901302aa054400f80190182)))) (q (q (ReplayFast.packedGroup 6 0x10b26d9c1ab00d6060c02880a10d9e1dbc39e86cd0ee61c2c37482ed222644020d5c18305da01ac342868703560eec7c283d507b20f6c011837920e642e413b823f04d609046d98fb91b1a36ac209802f07e640cc87e4db3883a103c6d99147214a00bc861807ca1730eec19981370d161aac20e840f1b0e35fc7fc8f5319ba05cc1388d4306c6056c6bb8355103d41ce27f84710d0a0f641bc83671f0a0144839827704d6028436586cf0ee21dbc35b873d214a44e483bc051074941ce34283d906ce0eec02886ab20ee44020d5c18305da155c85c81ab083a41ec2098419225a365c6df827322623d4c11182eb21e6352a0d5c18305da01ac02880a10d9e1dbc39e86e3035609cc6be910b1af6365c0d68d0e835742e4035818300a20284367876f0dc60bb47d6826b20e644640d58db51b2e44a468b41ab85da060c035805101421b3c3b786e3223213140d5511980a235ac6cb8d0d035b446427f41ab80a20284367876f0dc61b2c3b88713066618f431886850d0e13fc23891391b2e0c048a49153047e0904145828f215a175c1ba81ab0359454e367876f0e02014401181a303d645462a683b2a293014486b81091a2144e636587710e261adc34286871b1a43f4120823f036a43dc6ad50fd85160a3c1aa85f91a923d4c6db507380d6060c02880a10d9e1dbc38086cb0ee21adc1d190fd1ada157483950fd80d6014405086cf0ede1cf41b790fc9f5b01ac0c1805101421b3c3b7873d1afa358c7d68d7b1b2e44a46874fad80a20dbc2b08fad075942e61768557066618f431886850d0e361c6e282731aea44e483d840d0782365c6e483011a423d4c85680bd05d6354452d813d217144e66c382731aea060c035805101421b3c3b7873d221636f46cb8d21225313fc05e82eb08e20242885c36f2203014487ecfad074943c636587710d6e43dc878455784f6060c2ab88ab1b2e09dc6b1906f9a1e41a61758fdc915722ac80dc41522a1155e0c1806b00a20284367876f0e7a155c4558dad89fe11c40c1806b1b2e09dc6b184c11a1d22ae13b8d7a8aaf13fc238805122a20dbc1d244c1817a0bac04842ed8c7218c4342868709820bb46e785571f0a36e4837901b1b5a3694455813f04de09e40038d710b0e22a62b088a89157373c455841d00d601440d4856106e936b680d806b03060c5c6d6501b814602bc8a44dad9b9e1a147c28db9083a014405086cb0ee21b0c80d8d9520d242446e38ff91b5a33aa848c6890d0a1a1c21085f90c2642362f08b2aa0371a147c28dcf1b72107402880a10d961dc435b86cf0ede1cf41368dcf1b7210740288d710ac2406a837c4c105da373c34285571f0a36e420e806b1b0609cc6b88561211a09d46d2818320dd42361768d83015a09ac6ca506f8d0a3e148348db88aaf13041768dcf1b82155c0568d9504de36941358d830b5e0c5c342868715e941666b88dcf0c7218c434286871b7235a62c3855f8ac22c922abc4c105da373c6e084190aae369413a8d830b5e157c455c2791ae1157e26082ed1b9e09d46c1806b026e1a14343826f1b2a001c35190911155155e26082ed1b9e106403580510306028436687730e16155c13991391b05155e26082ed1b9e1064035818300a2028436687730e1635c42ab8d830b5e0c5c0d4822a8aaf0bb46b884c11b9e1064035818300a213141358d9505d217cc2fc8dc7086e0f6c2ab455b8b5a18922abc41901421b343b987470bb217741e3801506e90f5e19f85dd03d90ba605086cf0ede1c04342868720ae090411f81a306ea07a42af855b05d10bb626082ed0aae35a482c83d7014602bc13c910a87af155c26082ed1ad241647dd818500d6014434280a10d961b3c3b8876f0d861d4439e906f04f2362489583d71b5a442a837c26d1ad141660c2806b04da454c13686971f76014405086cf0ede1cf436587710ea21b0c3428f851b7a36641eb8685228e36b612291211b9935a617684c121fa35a405680a3015e442c13791009ad31304176855721fa1abc34283d906f20d9c7c28fbb030a01ac02880a10d961b3c3b8876f0d6e1cf482c826f20de36b42b0908d1ad1416626086af00a244ac82c8d66a1fb1a141ec83671f0a3eec0c2806b00a243f405080a3015e1a5c8a350fd8d2e1b3c3b7873d1f7601446de84ed074941be3578d9d1ad61a8c6c643d780a21a1427684e3074a109c1b383db07ad155e837855704e609e46bc4557898241bc3578fbb030a01ac2ab827504d644ac6b38d890ac202b48344da98d0a17642ee9081027a215a357c0091b51155e89482ed0d0a0f541ec83db06ce1abc2ab506f85da41bc13590fd22a702b40579101a1663fe46c850fd89821a1417683d906f23eec0c2806b00a2028436587710d6e1a5c852c051211a36ca837c4c121b93736014807c85db130c2608fbb030a01ac6e282ed1afa37346cf827904de421c8374dcd8986130488f42ed8982130c6e641ad81421b3c3b7870106ea07b40d682ed0c49421e0569158a0df35b43518d8e9b9b371413a86971b3d36c61718d6c898301ac0288685210e13046e68f8504ee0f646dc8d8306f236c4017906f1b8e3fe467580a304e209ec6ca8d71048a06a4112805f1a3e1c32837c06b00a202bc207827d1b4a060c7e64dcd8982421c03580510d0a3704837827104f609f413b8d951ae2) (q (ReplayFast.packedGroup 6 0x161c2fc87ea915336746cb8d13017a06043f7c0a120460412384c13b079e1a1413e8d9d0daa3e142068d9e8dab0f3c176813b00d601446ce8d971a2606047e243cf85da13fc238813b00d601441e786d504f61abc13c841d07e605e438446d5879e24041d1813b05da01ac02886390c621a1c36a86af0b0e1074481873d0ede1b3c0508179027e0fcc00387ef1ea622a46a047ef8c620e8c31c85870d1235bc309856103551b5648083cf0daa1054176813b026e1a2c344827d04ee36846c48d9f1af23fe47a98ce104ca05cc3f78d468dab0f3c17684ff08e201ac02886d50e13028436586cf0ee21dbc35b873d00ba0e9236ac13b05da05e413e83f39b423d4c6a343cf92020bb427d850109fe11c409d806b00a2103c1e7827b0d5e09e46c485f9085a1d543ac876f0e621cf436a83ab014204fc84843cf881e240417684fb0a0213fc238813b00d601446d486af07e604fc0508709079d0fce31883a30c72161c1f98afe9b53103c028827d04ee35e46b381a91b520e941b3836f1656367a6d4c6850e721d043b8875b0ea21c1421681eb0be615342f8490184da24026b4c4b10a4d2b9e2a68ae6920304ec176806b00a209c4357841d1202240c39e876f0d9e02840bc8d6904de351a6b4cf5304de3682481c41d074613fc238805112060d9c1b78b2b0aba0eaa595c68507b1240e20e9100920304ec13886af120215841378d669203014417684ff08e213ec280813b074609c43578903079e107431886390b0e01ac4808afe964f09ac6b14aff883a4204573c3ab1eb610b21e7c41d07461a1436586cf0ee21dbc3a8873d084e0e941d583db06ce0f3c2ae490382760e8c13886af083a18c431c858705da13ec28084ff08e201ac028836f074a1ce439e87710ede1d44367842d103a240609f80a0903b17cc2ee81aa8fd724042f089028e131b3c3b7873d0d961dc43a8805106de41541d2856108e2359427c85f920650fce2b090911ac906ae3439081164d04ee176863d0c621a143438333027602ac05680a3015e1aec1b68317035609b41f987091ea6352c6a48d411b2e09c41808d091aa20bac2d78a5a8e130ccc26f863d0c621a143438dbf20e2442c6b7830105d609c452d85af1b9106ae176813b0156028c0578709015a1aec1b683170c7218c434383a304da09c40d591470b0e3fe46b7856115e51c266738f5319ad06ae1d186390c621a1434382710b0e06ac7a98d4b1aa235042d7855e835736fc6e485af03551aee6a28f531b210db61148f5304d6350a114c26b1afd06be1358d86835b1c2c0d741ab874618e431886850d0e35a46b7413b85da1a140d58317035a0eec7c2813b04520db4136842f04f62b9c2f28fb8885f104c13d8fb886db1a1417683d906f23e146d584fb0a020d9c1ea83db0776087c26f806b026e1a2c34486871ad620742ea82711b1a0db41f98db700e209147a982651a9205cc0ad87ea86db06a4017805100be1adc35c86bb0ee21dcc3b786fd0e121cd43aa81eb04560e5421785310b160db240ec68507aa3e141dd81370d1618e431886871f72161c20983f31b6e01c47a98431228605cc6d4881c845304ec17681ad03560c5c20e840f045209ec40ac68507b20de427d83d5062e087c19986890d0e09c457f8ff91ea610c41328363102a2bdc499828515b12056345813702e61a1c66f88151a892bfe0288d6f1b5e00bc02f86b70ee21bf483942298d0a0bb41ea806b026e1a2c3438f5d228e37247a98d5102e6205209dc2ed035a13ec28084ff08e21a141ec837906ce0f541ed8f850356060c035805101421b2c36787710ede1b0c3a8873d0dc641dc6d5802f027644641368d8d084e0fcc122807c827706b434282ed07b20de47c284fb07aa0f6c1b384ff08e206ac035818300a2028436587710ea21b3c3b7873d20ee36ac01786cd0ee61a9436185010352005c09d842720c506b60c182ed00a206b427f84fb08e214041b882291b6a365c68b80bd020a1b7c3b886f1077a09ec6e284131b7e3d4c6a5819906aa09b46c743bd9a2e41a46b6422985da06ac0d6837109f6140418b818300d61a143438419081a0ef41e08aff222609ec7b68dc90dbe1b947a984310ee21da46a88b2b0de21c3c136819904520a146cc51138d0a1a1c27d83330c7a18c4889827120f636cc6ba8d9705d60c0452d5113866618f431886850d0e2b9c6cb8301215a2b847e0c1a106c52b9e19986850d0e36dc6c68f531a920d8c1aa8ae086e313ec280818300a20e8c20a840f20f636fc7a98d4b04e2363c1aa80631f8206620d6c1ab03060bb4035805101421b3436787730ede1c2c371837115ce06bc6da8d97035a345a573c37100d6060c02880a10d9e1dbc37182ed09fe11c47b6827b22322b9c2608db51b2e345a7b6c4ff08e2014488b8db295cf0bb427d850109fe11c40d5806b0306014405086cf0ede1b8c36687730e161b2c3b88751062e137c3428687223206a411583bf098236cc87e85f10be63db4885843115cd442e8388d18a1fb01442a683749b6736f46cb8d208983060c03584c086e306ac035818300a20284367876f0e7a1b343b9870b05da137c6d981af09fe11c41d28371098d06be18b806b035d429634986249b6742946d9827b1b8942960d5806b0306014405086cf0ede1c046d98d6d20e70b8c7e950338a02) (ReplayFast.packedGroup 6 0x1446c48d8d1b3236bc0c1827301423594367876f0dc63eb688884ff091a11c48a445b184fa09ec1e585b10306060436a8d9d15cf365c68945b1879610842d8813b00d601443428ae71b3a359c7c282771b3e35e405081a90d9a43f43b985f10dd21d1c2f99057048209141218ce11ab20114045808707b6055c1e4822102892b9e5738da9862e3f62573c42107963eb42d8c5d505da04ec03586890d0a1a1c6c48d8d03063e1413b8d8f04f635dc8648d6503522c5c87e85b10be22c5430b86570b12158a1e5c42105da04ec31c86310d121a141d18da90c260f2c13c80090b0e40cc6718d650ac2176463f43cb88420bb43448da90c2604ec028904104e636bc1e581830daa1abc27f84fb0bf240cc238850115cd0f2e6d4904104e604ec17684210d12184c6d7806b00a21a1405086cb0d9a1dc43b987510e8e41cc3578d790bf20f2c21491211b3d41ce6d4904104e601ac02880a10d9a1dcc37486cb0ee21d4435b813b05da108434486131b5e41cc18b8db8a0e7361c2fc842d0d2e140427d8d82a083108417686891b52184c1d1813b00d6014431c86310b0e410405081830d5e40cc6c450418d961dc435b9108a06717e467150119b1244446cc4da984fa09ec7e281830daa13fc27d84710a0236a27e2c06b00a23f127ecc13b0d0e2bb27adc06b00a20bb405086cd0ee61ba436587710d6e087c09d90c91eb53eb613b806b00a20284367876f0e021b343b986e90d961dc438986b702761a146b18d7919aa017c2a68001000617c40a481e90be60cd41484f6d9b3e16bc6424db9827601ac0288f5a9b5f1a1434390c91b322c5c2ec8b189ab7365423d8d1099c71a1464285e1190123c62fc88f085db09b41764b0b88e201446bd848d222e343a57fc6850d0e36e46c18dcf1f0a0c5c7ec8dc087970dbc1e548598d0e2c442728b0a8dab060c0c28da480c71dc435b806285db09bc176431990b20282176c13b0d0a1b541768271213a22a482042ed85da1b5409d806b00a20c646d283f302f209c427f88a908e202846ce86cf1b2e1dbc68986e320210c6636a813b00d601443428687030a09c435780a10d9a1dcc3a388a91b3a3e146cf826b063235e2454c6af1ace18e431886850d0e0e8c2b0858718fe2c542ec826b190235e414c822113211b56176813b0c7a18c434281830daa22a427d82710a022bfc5938f851b2e0c0489890e119c6088c17585e5156d338e6e48f6d1ea61b7c6a8877120452c9e09d81370d1641ec6db8ff91ea605cc8a1882a95ff04ec09b8687083a09ac8678aec91531a141388fbb1b9e107420c910f22651b560c1806b00a236bc13880a10d9e1dbc39e86e30daa240c88c8daf05da060c0358051027609c405086cf0ede1cf437186d512061b2c3b886f10d6e13ec28084ff08e2137c31e86310982442c7a988a91b2e0c0468490e1033122a66a4819521ee055c0ad8d5b031e338a36ac4ff08e2014436a8f6c85db40cc7d68d6705da04ec035805109fe13ec13884710a021abc45486390c621a141d18b270ac2161c39c8c7f0ee2176457f50638ee61d1a7d6cfad2067103c209840d04e23ee27d6c18305da04ec03580510d0a13fc238827101421b3436787730ede1ba438587470e7a1b8c59390331eda44647c28d97098245041358faca06713fc238827100d6060c02880a10d9e1dbc39e8b270d9a1dcc3a386cb0ee21d4435b84fb0a021a146de842707b640cc1ea8db4a06704ec035805d079609ac6bd4b2780a21b52176c13b00d6014434282ed1ffe36bc6d28d9d030a3e146cf82710d5e028436586cd0ee21dcc35b874700ba2c9a7ffc685082210341b94daf84e201ac0c180511b5e02827aec2e303dd36be36687730dd21b2c3b886b7030604ec03580511b5e0c5c7add127029136be38490f099ab014405086cb0ee21adc02f800306e92c9e1e583ce8e131a5c1358d8280bb014402e42ed827601ac02886390c621a141d1840f04e2161c1768da51ace1abc0c28561014231fc36586cf0bb21dc43b787510e7a10b427286d485db09c4207813b00d604dc028863d0c621a140c180a10d9a1b3c3b9876f0dd21cf436a84710e120f64010826b05da3352384c6cf0ede1cf436687730e8e0e8c207813b00d61c242a88daf0aba15841e58b269b5f04ec34390f11b570c5c576470986de44ea36ac3a3074a0eac1b3836f165615746e243cf84d635e2176c2f9022904ee176813b079e02ac05680af07e609bc35d43cf8e1209e438483cf02761a146ce8f8504f6427436a47098e120f3c17684fb09fe137c6d58daf1eb63d747a985151ffe365c82250238de20662808c0bd03613ffe318863b093204447ff4f5d80d61a146b78d911b6e442c7c281811b7e106435182751afd3d6e1378daf9b5617541e7813b0d0a367436a8f85213936ae09d86af04fa0bb409d84ff09f61c241e7850108e201ac3428d671b3a0fcc7c28d9704ee05e46cf8d131af21b541e080bd035206c436f86e50ee21da4378870f032a04f4115470982761c2413d86af082609e436a490189621262384c421079e0bb427d850109fe11c409d86890d0e1c2435784130daa09bc30980070fd6365c48085f91b5604fc4564dab8bf2104c035805121992bfe3a8842c920301ac09b8d652022344405e82e701211fae21086890c2618e431886851b1a))) (q (ReplayFast.packedGroup 6 0x61c17581a9102a36ae37287690e0645440f74da984d604ec0d783c506e61aee3438155016e3f5c09d84f100a201bc20c85af1ac6343c17581030dca1da436880a10156028c6a1901319b90f1609d81af0d0e055405b8fd700a2361c6e7881500da3eec37287690da21aec050436d84d62c62128c27102760144342836d09fe11c412883bb07b200841b38faf1a7a349c35a841d075a1d043ad870504d604ec02889291a5109461b684ff08e213ec1d182710c6218ec1288fd7120109461d1907b0276014469e8d271a662c642b0836f04a20eb46928741034a1d6c38281ea86db09c409d8685078a0f640108faf06d90f1613883a3027613c483d83c504d6448c03690ed164f1a1c0aa80b71fae04ec0d78d21229635d417580910d7702ac05186ba963304ec84b4ae780da02421b9c69706e520560288d210e1235d23faccff00da00ac7e647d5830e348468b87478b5e343a384c2eb02051aee6a8901319dd155e6c385611ac50f1609d836d9a7a1a5c69c42ed827602ac05180af1a9a339c8098d3484530e940d8c74b0d6d06be0c3818b1a3a3f5c69c413b8d0a04ec0d880ad015e06bc11490b31b223fe4843827d001209d45738d76845309bc0d7c36d035e0bb4357813b036202b405180af045233847fc8d9f0b5e45321b8cd670d5e18e431886850b0e36742b08c7e86db36a40d7c1b1015a02bc17680ab035e1aec80841af879e06c405580af06da0bb438481ae845318e431886850d0e36446d08dc904520c5c58b85af0bc236fc58a8f8504da161a176c271036202b409d8d89102a09ec81a41b182760bb43a381b106e2002413c80070d56107413a87f522590dc613e81b18e8e0bb409d86850d0e155c0d88fbb0d561f541b88317162e17946e78f5306c635441aa8ada86e31d1c0d88fbb078a1a1484e86af1b4a3e1420e8b26836309ec2ab8747013e01441b88dab21fe359c6d28d9d09fe12342388d13017a06c436f86e50ee21da435b870300b624a4017854d163136ae09d82ed1abf40d440ac35f1b350dc66d58d5f0aae1d1c1e2813b026e1a2c20a841b06e236946cf83f31ea63fe40b98ce102b620aa1b8c747083610541e282ed02760c5c6d7881506e136be10f86890d0e37047fc826519d6091449c4dab8aae1d1c1e2813b0c7a18c434286871b4209ec18b8d6f1b5636dc7c28dbf082e442c83882eb060229526d5c74704f60f1420a841b1b7e20546e34d5f84f60bb46c483c51b22155c3a3813b0c7a18c46af8d8d0796105c6ca8f531b2e0d8c1808d9ba1c243e26afc747078a0bb420a841b1b1e20546ca45578e8e0f14176813b0c7a18c434285571f761aac3ea87eb083a1064896827306e63d4c593836321be3e146cb83011b3e229e1aa90f886e71a141b947eb8c7a18c43578d871b9e09cc7a983631aa20d5417c90f88fab1d1c7dd83c50d0a37246e3841d08322c9c7c28dbe8d57413c6cc45578e8e09dc6bc87d50d560eec20b85571b051f5620d901b2172360a3a3c2ed02761d1c3f58d9b001209e400387d50feb014402c86390c621a1434388a711de178411085af0bb223b43fa8f850b0d1f5617687eb1b3609e400380090e8e04ec035813700a218e4318868504ea358c47785e10bb223b42c383a30d56357c80780a10faa415a6cdc27d0fd52c667aa8d9a9617021c6774aff847e090482b47eb878a1fac7e2490380a20284367876f0e021b2c3b887130d0a3f4c87e833b214523c613b8d788fd7060c0bc83f30da91d1e1e282ed02761a146c887470fd6366400388f1079609d46bb85af11dd23c613c8d651b3218e431886890d0a1a1c1d185610b0e31fc58a9047043e16bc1108d8f13223fe413247eb84fa1d1e176813b00d601446c4818311e2366405086cd0d9e1dcc3b786e90e161d1c37187eb1b1a0f2c4818273227e35da481cd891b32060c7d68d648fd70bb46c4818300d6014447880a10d9e1dbc39e87eb1b32240c80847eb84e61faa478c2ed1b12060c13b87eb9eb635da1e2c13b0c7a18c43428687078a103c209840d1ffe3ee4217827d11e23e146cb8d9f1ada1fac2ab48f18826103c2068fb91ffe04ec3438d9d1b6a09dc6d590b88fd70c0468b85b1862e0bac52a43cb8d0a41321e2c42105da04ec34485b10c260f14004800711e20f2c17685b1078a09e400480070fd6411c3428f851b1e04ec573c5af179d0f1621082ed0d1216c430983cb027601ac02886871b5e0f141398f6d03060284367876f0dc62b9c2fc869716322bfc18b8b0b09fd2b9e2d883c504e601ac028813b0796108417686890c2636bc7b6818301421b343b986e90d961dc435b81371b710f166d7842105da1a242d88613079604ec7ec83c50306060457386d4878b16c46d7842105da1a2430983cb027601ac02886850d0e0f143578d671eda17e4819854d20ae0dd415cc24105710f162d8806b00a2028436587710e2636bc21082ed0d12184c09d8687078a17e458c833905210f162d8806b00a2028436587710d6e0f2c6d78fb91aea017c035805101421b343b987470dd204ec01380050002000c01483c50286410467783db02ae09040474f6d8d0a1abc6ce8d790bf23e147b64db9a19e36e2820c06b00a20284367876f0e0204ec7e481e905c243827ecc6390c6236f42c390329b5f108417686890b62184c1e5813b00d6) (q (ReplayFast.packedGroup 6 0x1a1c0aa80c119fa25c43a786b70ee21b7c365806f016e01440508105082e11c427f8da480bf094409d80510d0a018c7c2805f04e609ec1148095013e05f40d784ff09f62cac1ea8db708e20d9c1ed8fd71a5634c469e8d230a320e9469a87391eb20ef2114c6851f0a04ec3438da90d0a1a1c1148fe305d90ef62fc842885db04ec0288d2b1a0e406469e80ad083a0284367876f0e7a2cac1b383a508e211ec27f8d38845304ec0288fd71a56406469e80ad083a028436587710d6e2cac1bc911a80bf1a140318f85027601441768095013e06bc27f8b2b1b6e11c41b383791fae34bc698802f0452017a176c2510d0a018c7c283bb02760bb41e58d311ad602b47eb8d1485db094403186850d0e3f8c04c83bb0276014469e8d2b1a4e1ad420e80ad19aa41d400681ea81331a147c2813b00a209dc595802106f23ebc6978d2b1a62349c80c8d29005e02b402f86b70ee21b2c37e80a11252103c2a685591a6a17c43028d3a80c704ec278806305da09cc58c8fd70faa018c176827316321a1c0aa80c1016e008412889711fae02640288059077a36d468b8d7d00da1acc050842f1f7636fc35d8dc08d670144367876f0dc61aca1dec06305da09cc58c868702aa030405b802104a225c47eb809900a2016403783bd014241ec20b8419081a373c6e486bb89fe3d4c241812c877b04ec2788273078a0144367876f0dc60ef42d78d7b0d67041423883b0877b1b2c3b886b700a2372a176c09900c6094409d82ed1fae40041de818702fa06bc7ea8d08877b0944031809905da25c47eb83bd00c6094404c82ed1fae18f43188301027613c4359821f0d761aac20b8419078210343f58dc88d773ec4037868702aa02dc4b88fd700a2028436586cf0ee21dbc35b86e3102a1aec38490eb00b51c26037805101421b3c3b787010d961dc438986c3048204ec278828f1f92175c870837503da0efc00181a505d601f4685825719a51aee0288d110e123592359c68702aa02dc0108fd70d7636ba176c13b1a7a2c646958d331a62349c037841905da061c0d78d971a0d0bb6056813b09e20144342868701421b2c36787710ede1adc38082ed1a0e0bac18c81e90bae068c57f42ed815a04ec17680bf0e9e33ca176c13b00a243dc02d8d25004e00bc0da802506ee34ba04cc06304a204ec278809904e62c647eb89710faa2c64343815501820e8c83d805105da1acc3fa8d7c8d671a1c0aa80b71fae04ec278805100de0f1405086cf0ede1b8c8a784fe85db2c643438155016e3f5c1d1907b027613c402882ed00de0284367876f0dc60f1435985af22960412359c051224a360a1e2c7471a410bb60288d7d1a2e3704036847b0fdd04e66c78d770b5e366204cc3a300c6094404c8fd71b6e094403180990c623f5c1d1863b06da018c12880991fae25c43438155016e0e8c83d80510fa60284367876f0dc61acc031825101323f5c3e9868702aa02dc4b883a320f604e41768fb104820f123e9c63b0c620e8c24e86390b0e01bc6e28d171b82157423d87d2878b0e8c31886390b0e01445938fc920ae1584840833506310bb66c790d71a22356c0378090827302644b883a320f601446d59123078a01b40d4855d06e902661d186310c72161c83d813b0d1234f46998d270ac202640be81af1a463d4c3098341035502662b0806f027634ac056805105c60c62031c27b00c6094434389031fae40040aa8157018209dc09c8099030e05f46888cf11a1e3424015901319a60914862413984a2018c4818fd712e21a1c0aa80c104ee02dc028813909fe11c47ad8d631a1a35b403681050dbe1b943b887690d6e1b4417680a09eb7094403189031fae25c4343815500423d6c1d98d149eb704e427f847104a2018c4818fd712e21a1c0aa80c104ee02dc028854d20de24a403681a90e0a43f43ad86bf0dce0bb468b8db985d6042a176c63d0c620c04128813b09e210341e082ed1b363d4c1b1413984a2018c481897104ee01446dc8d6321d635c403681391f9936e6128806312063f5c4b8868702aa09dc010906f1a2a0ecc6dc81a900da01442a690fd1252105c3828d1d0eb60bac81c4d15a0d23452481c13b1a5634cc6988d27015a240c27f848d1a0e061c8344903827609dc69481a900de34ac05681af1a7240f4481406384f60e8c0318fd71b6e09444b882771b560ef26dcd0691a2d36de09d86310c76061c0be81af1a1213fc27d8517093125c605580ad12e242ca6d5c36f082a01bc3438155016e3f5c02880a10d961b3436787710ee61dbc35b86a50dc61c044808dab0d67343435981049b571a1c0aa80c1016e3f5c02881a9002e00ac67882eb1fa524063438155018233e43a78d6286db13fc48084fa80c704ec699827b06de1054128813b1a5602b41b684ff08e201441d280630e710db609d8d2704ee34a40d4841500de02b40288685035e02841ba86cb0d9e15343b8876f0be21c4c38085f305220cec0f442ed85da35bc3a78d0084a304ec27886850d0e09c41288d2d0d5e0554010836d0b5e0f3e1ec8d9e86db0f3c128c26d02761a14343825106da3e146d4c3d91a6200840aa436d84a209c409d84f100a21a1c1b68fd702aa008405b826b1b5213fc2388daf1b6e16bc6b68db51a2e06a41758dab020d36de7eb8d7d1a1e061c35d4daf80a234846c38d751b7a) (ReplayFast.packedGroup 6 0x1a1c66e8d831afe130c1ef8afb067e0be4546414580c615743458363090a05142d8c4fb1ad213fa0a2c055030601ac2af8317035216c436687730dd21c2c1128241210626a40ab8145028202f489b45b18b6236446a68dc7016243622d8c40d014202d40598d448abf1a2c2918d771a86360c6bf83550986141c5b8448580c60d8c345863d0c621a2420381730b6213ec27f8527090a0c042af45b18d12099434586870a461aec18b85b10986206457d8b1115b624e403b819119ad1aee34585231aee33746a18d831afe0f7c1aa8507168d15760c1806b001232ec6638cbd197e015405a840d062e06a405086cd0da21dcc3b486e90e161cb41128241048a090c6578cb9008a15747de8cb1010e02ec0ab81408abb0c5c0c180090d1632dc2ae835509f613fc87a852705d6121465946b58d12183c6e48cef1ba20f7c60346b38b5e43521e7c4c30d2e0f3a349c52709f1157e34586890d0e101c0b98693062e0f2c35982eb1ade35042af8cda8d671a1c6848d190abe334a349cd7f1a86358c66e8d0f07be056c17588068b631a1c6758d4f1b8e157e0ad83df102d1576345852300121a1c7ab8cc9198e32dc2838b1087971a143438a5b14aa0efc529406384d6018a1b8c5e120a10c5618a90a483b71a5c6644099802e44bc3634073a10a01f2031c6390c621a14343806304e2425c0c181810daa367c6b38d790d5e344c6cb85af0b0e36741b88561027e2c92031d0190c7a18c4031830104e2425c0ed809900e6367c6b386af1a2616bc17380bd00aa0e8c3428ab7225613fc2388feb02150dce3818fd280e718f431883010d0a1a1c18b80731ada345c6e28055035202f41758a5b0d2e17846e081ef09fe1c14238875b0dce042a039c63d0c620c0403982ed85c60bb21b6c4c3226e0bac6b84073862e1a14343878f14aa296c1e084c3078a16bc1e180bd1aea373c0d484ff08e2130408586e50dc61da43b786ad0e1e1bac00b82250282009c039824102ae2c2a04cc1db04e218f43188063060218e434285870132367c6b38d9d0d5e344c2b085af2085026631882710c72161c0ed90970c7a018c1808687062e02646b68d171b8a15741758a588133076c138909700c60264318863b06d90bb61728d0c8277084c0334099862e18f431883010c76127404c82ed0276130c1e58dce83b709c484b863d0c62018c1808009197a35e46be8d631a1e361c02a80bd05d610640ed911d09fe11c4260810b0dca1da438183731ea6350c0528cdd00763d842abcd55034a07a21b9c4ff090613ec0048cbd0d1618e431886891afe149c0548cdd00760dcc2008f5500ce084c2bf43738076067404441db9b0e18e431886850d0e35ec2c3855714b22ad456681ad862a1314349855a8277366c0d0868714aa21646b882eb1a39026631e8631060200243438cbb196633047ab85b080c7018c1389097027604740318271212e076c6cb83a302761a140d68d9f1a8e44ac35785af200e0264423815b19c106b66cb83a3212e40642af8373062e365c3428687083216bc3d28b17098606b46a787730d9a0284052809919d5157e18b8d9707461a1c6a89135200e026440c815b19dd0f3e6e7868b079d076e09d811d0c6218e42c3813b0d0a1a1c0ed8d9f1ace367435788a90ac216bc2af41db8c6218e42c38687062e076c6b68db51b8a158434b81ab1b820a7c27f8adf0676044452c41db862e18c431c85870d161a1434382ed09f613fc242852703b61acc2d78b250fb635ac2a98d728d6718c431c85870d0e35d46de8dd10ab22bca176c31705da16bc34b905885db18c431c85870d1636f46e784c305da076c1e7c523079e3722351c2e31ae9157e592813d200e215a1e7c687062e1a5c58885071aa10f2e2d7905885db1a1c18b8697162a35d42ac8dd083b7084c30685a48277002431c86310d0a1a1c65d8cc1198a333418b85af162e3d5c6cb85870abe330a031c009197a04746be82711b0e10646b18055001232f480c8d4300c602840528cdd013300ec8038067052a420a031cd870832358c02a86cf0ede1cf489e8d9709fe35ec238836f0aae0eb202fc225002206a40a48d6d098635c2004c05f04f21a1434380631fc6017c09d800904ea34a2004c13b1a4e1a140318f851a620eec04c809f012a017c02883cf00121ad483a892880c7017c13a868705da055400c801f1fae018c02f813b09e20f3c004800702720f2c80980930eea33640ed82cd0d4616bc1228ce48d471a1c0aa80b72002055c8458099012a33e4480802b0eed10be3b486dc8797026409d84f1209216bc83e409980be0f2c13c8098879710bc02f409987961a143438fe30796018c3428f8500be04ec0288d271a620264004841d0ac209d488143cb80be09e402f83cb085f10bc1378970885f02b402f813b127d0f2e1e5805f027613c41e785e500110f3e13e805e8797017c13a83cb00da01bc6be43cb827613c4031805f05da09d413e81390012014405086cb0ee21adc48085af0d4635b2176c05f04ea09f458c406384de017e09d86850d0e017c696815500420f3c09d805f09e2018c128cd67045309cc6bc85af04f61aba031c06f0276017c80a8d2d0d0e05540608cfd2002055c12889711ed21d3c35c87730d8a018c0c4817b1b4a351c1f9901319c20f7c03d406384a2017c09d90151a5a))))) (q (q (q (ReplayFast.packedGroup 6 0xa442f985f91b4216c421c43158cb618920f2c6af1b1218e431886890c2215fc6d385f719c506566c48d47016205e41b18d6700aa01ac1ab86ab1b4a079405084151b3a06540d488f0832b015418a85f30329079605886cb0ee21c4c14881e511e11aae03586850d0e105c2618fc915b62ddc11088f0832b02c40bc8009198213ec27f8d970a0211c468980bd020a1b7c3b886f10e260654147815702b60904351d08319c10c560bc80550d0a17c42a684ff1b2e07ac2388d130e0a02f43ad86e702090796367876f0e020792111c40d0d0a17cc2fd85f11b4e15342b684ff1b3a11c482e41e580aa1a142f985f10a9a24a202fc06b00c600240c1805f04461aac7a981e5198a35b46c78dc51b7e015420980b501421b3c3b786e3023a345c6d890c083cb017c031868904461aac7a986130c7a18c41af81e5062a0be42d6c3510b5a1a1c571833f14e516b62ec90a8862b0d7c3448f530c2618f431886871aca0be41718315215a0ce42d643cb86720f2a15cc6850d0e0c5c35942258d0e35fc6738317048a0d4449841e5830601ac34286871b3235d46e48055081a02d405086cd0d9e1dcc3b786e90e161c0411286a306a2079415c81e8844b0024666818300d6361c86781a9044a09041228cef21063ef40ab87091a091c3e342868706e20cfc84681aa86e30dc456744c5898a189236ec0090d0a1a1c65e8cc7062e16bc85746ab80be44ec355805f00c618f431887290e721b746b882f906a20b8c18a41db8012076a355c06306bd092612480a71f9116b62ec8a5c862b366c2628687062a42a2174c6850d0e04e486490d484af1a143438adb15c2130c2d78dce8447018c02f818300d6088c6b68d8f1b8a352c02a83550162447c6e084fb0b621bd43b486d10e3202842ef90e88447018c1b1805f0e1e095c174822306a235446a0863d0c621a1c3558d97060234246cd90a905d6131418ac5ad062a293a355cd511a8218e431886850d0e161c6a4856116ea2b7c0d68b8c8447060c035835501621aac6ba822309f616c437a87690da2028402990531b2e3432355c0b106aa060c03580550d5610643a380a08d5701540588355030601ac27d84ff08e216c437986f50ede1da437186d1014210546d980bd1b7116c6280819885d3018c02f86ab0b621ca46af818300d602c402a841901421b2c3b887130de21b741aa84c505d2066487487778a021d3e2f9843885d3106402a818300d6371c2fc82e88e531b746e746ab8dba353a260c15b1046204c0d6882484af060c3458d651a8a1aac6cc80550dba365426084fb09fe11c4258852704ae1ca46cb8d1121ae02f47fa810a8e5318c431d8d8d09321584830905b0e51095e34286870346069411f82571aad1ca602a8f5c898301540c1806b19be029405086cf0ede1cf427f8471098234446cb905e8e1f018c02f827e8dfb17ec6e8405f84ee017a35dc59d00cd017e031863d0c621a1c02f8d8f1afa0c5c17c835f1b6212161a88a4e86db02d420880a0828b35f46c786890d0e455a02fc063028a12147a986bb0e9e1bf43bb8d5f0e9e0c5c7a981830986017c3b9872906a23d4c0c190f5023a0db202fc06b0dd21c2c387805e8eef3d4c03180091eae357a37ec31700c6060c03586890d0a1a1c13286fd048a029c49c87811282130c1e08d71014206a4869474f9ea61ce235dcf530d751216031818300d61a143438363090a358c6b28d41062e0d54058879f15c22b6c1e084c3014235c43a3c6cb09f61dc42809022890b018c1b1814500aa12143a383170eee0d443a747d386aa2b623bbc063028a015424283630e8e0c5c6a283530e9f1a1c56c474789f614041b186871aee350c1aa80b11abe2b640c1806b0c7a18c409e81970dea1da436880a1078222ac84d872d9b2e0c022aec6d10141121602a806306c6060c03586850d0e12142ae83170e72357c2618d4f06aa02c457083c101421b443b4872d0fa51ce636e8d948abb01c421091451abd121634586890d0e09940b98485062e157439c84c31a9e455467547398d0e2b6c49c8355048a335a2aec6871a8a337c6ca815b09862062242cd7719ba350c6c1815b06aa130c411414580c6060c03586870aba05146b78d631aca103405a8317090a16c427d87390eee09041af83510f3e3f2239ccd651ac635bc34586890d0e09942038cdb07be091449a45b18dba35c2242c1451ac60c5c0318d650d161a1c1b18d4106aa2b6c26185b11ae10516031855d00aa051424284fb0e721d1c3a787768fa70b8c87a478f881a36ea3bbc19d21051d3e0d4831700aa01ac12082250e1a1dbc17187011fa51d1e27f8471030601ac6bb8d7f016a1d1a39cc4ff08e2137c02a868b0d121a143438265080e1d3c18b87391b22339c122894112720efc49a473980aa060c035840d0eee337c05a80a109821b3c669876f0e7241aa3bbc40d062e1a1c05483df098224d41228d8a8e9f13fc238818300d635dc66e8d7f014e1d1e20680a11b5a1b3c6bd876f0e730dbc868448580aa060c24286bb062e06a436e8dc7081a01ac6ca80b501421b343b986e90e160894387c24121063ef40ab8d030e1302ec0a046bb8dba360a242c68b0d121a1c1328407090a0c5c37e86bb1b22371c12284c312711bf667586dd8986357a35dc68707be24d457d824509863652242c63d0c62) (q (ReplayFast.packedGroup 6 0xf2c7e987050eb60ba21e5c2e5030e350467b8d5321960db61a9900485d31b4c37380a1020602e467a80b31a010ae63438d0d1a120d4c1718225949e088448e42238c5218c433e81451ac6350c8248d0f1afe35546c282eb01660d4c0d2837514ea163453641ab877e06ac17281da83cb0efc0edc3cb14c506b601f8f6083573434684835305c6298a0a2c05300aa3432031c13709e200246628271199a16bc1358cbc80bf017c139806304f6425a031c05f04e6018c6cf8d7904da06ac13d86af0b5e05120d5c06300be09b46c482731af2367c344868504f61abc2d781ab1ab2098c12188748357002481b8cc080c706b418b81ab00c6017c139863d0c621a1c0ed81e5023a0bec13d82e9044a0ae41118d16844b1a1c690835105ca293a111d0e7090907960d5835e83b706ac031805f04e609ec0048cbf198a1a2466681db1ea6184c36e41ad80be09cc0d5818300c6406400486290c7a18c43448cbd1aee35f40d6820b040619f41af82631aaa0b641a881e51f7a33e416989e7025236020f2ccdd19b2029c855894d0f060f047e441ad80c6002402f8273197a06ac6bb863d0c620d7c1a8811d1a1e0bec872889480c7017c13980090d121a140d580631982367c6c48d7904f61abc2d7814500ce00f401f803b20fe098c66c90890fed051635782731af236240048cc10d121a1410582030c22369c6ac82630bee090c4d6406383560d8c02f827300121a24342868700c633146c78d4b1afa05141aa831700762b8413d8dc50bb217845718adf0d761842031c1ab06c6017c139863d0c621a2434381e507e606b411283170446018c033820b04061844131843706da420c80382fb05d20ae46a8842b1ac10db6139868b0d120db420482b903f23d52031c68b00be06ac139836303ca0fcc1128317044641ec1eb8689079e080c131908302e2018c318863b200e049c24c84fe8857090c88343cf879e0792067c10d019d0f5e18b818304e6406431c863100ce082c101857d07ae14741b6c68904ca1a1c6cc8d5119b2441a12bc1b303bd08960c1836304e640643448d771b0e350c20c80b106aa089401d80670416080c3088d850bee1edc88242259a861a2c342868702e6130466e41ad87e6017c0d5836303ca060c139868904ae06b418b82230856082c10182630b5a157c1b682248abf103420c8dc886db1a2c344808b210610040b8837701de0e7a112c05f04e606ac1b183f3035a0c5c34586890d0a1a1c20382250f461e941df87a0844b1a2402f827303560d8c0f2842b0406098c3148631041619f41f981ad062e060c80c855f06da07e417482b90dfa08922d6c6290d12098c318867d203218e483d857d07ae157c841868b02e218c431d9007024e1264349455f8d121a2c20386b50a3b20741b6442b80be06ac1b181e504e60fcc0d683cf862e088c03341ad8d12184c34286871aee361c6a18d7f06aa17e45c98b79035a2b8a12bc55f079e0c5c6ca8d4f06aa095a1f9c27b00bd0db61b683f31a8a029c66b43f38162029466f43d78d0e015c3cf90251b190db605086cb0ee21b0c1b68d451aae337c0ad8033048e01e21b6ccd920ad088e34586890d0a1a1c01e803b20fe010484484091032206c1df881683cb09cc0048687197a32fc65b83170fa506ae136805e832b3fdc6a8406380c6353c6c1831706a6095a031d0dd062e1a5c12b83531aa1017e31e86310d12018c02f8d2d1a6634ac0ca81e51ea606ac69e861305f20d7c2d641ab9a563d4c69a8009196a349c02a806f1a5a06ac3c78187023a341a0f2c19500be34cc03780631a5a34e40f286971a79079669c8009196a34ac6938d2d0c7a18c431d81e506be0be46af835105c613b42718a6714d6147408e849683cb34e469681af1a4e01546958d3506da06ae367876f0e02349c02a8d2d05c63f4c0f2419580be349c02a8d3300de018c6968d2b09e21a1434383631a4605f41aa80b10356065484b8d3d0832028436587710e263f2487482410bae08fc0d18374832b34b469384f10c7a18c40ca8415078234c439688a6832b02c40be806f044617cc0ca4223816205f402a80a10d961dc438990e883cb09dc69441ab80c6017c6958d23016234b41aa817d06c6349c02a8d3300de18f431886850d0e34e481e80a10d961b3c3b8876f0e261c0417c82e321d2293c18c85f307ae15342f88d3c832b015434285f104ee1534881405f80c60024344806b00be33046cf8d671b1201540ca818d044607947a983f30c2606ac355878e83571abc6b386390c6206046898d970b0e36748198561027e06aa0f2c223001233046b386290c7a18c46d284c303ca0be47af81231ab20b6467e82d30dd226f2111cd671b1201540048cc100d61acc11181810dbd088e27d8501031a0fcc05a840d001233043c786cb0d9e1dc43b787510e7a088c82b842b033a09041ef86a28d6736246b386d51b4a0d7c35988f10c7a18c417c84c3082e359c0048cc100d618a40d487090252368c33f87290c0a369c33a86e915751ca655c8b79060e3222384cd6700aa002466086850be617c42a68375051229a4374c2e70dbf047468946b39b4a1b540048cc100aa01ac6d0836d0d571b3c3b786e3023a344c05e82e70205065602f8d6700c6362402a8d9f00d6351c0bc80b1032a1abc84e80a10d961dc4378871306ae) (ReplayFast.packedGroup 6 0xb7a1ebc6470cf90f3e323868086631a1c198432d8d0e0cb2194c687065101ce1dd80728797198c33d43c58c963de21b9c37f076100260048ccc86e30024664436d801233121a0c009197d0bb60048cbc85d3002465742d98012330215cc009199509467bf822680b7431c02d42298a7a0092112c5c90d1d088e2e8826282d30b8c081414180da060c18b816902810796818870a83b702f40c0805505ce407a0ddc18300aa0bac86041af80420eca0d5c4ed09de02420b4c22b216e1bb20a2c75b0e5d040e02a818321ea040c7e9413985ce3f72081c7010ede1caa050c2e305ca3a5a039c26f00bd018e272898080bf002431e86310d121a1c02f81371fae018c1af82fb09e201cc6628d9f1b1e345c8738351149e02841398d7d044206ac1328ffb04c5028631e863100be3f5c17d806306be1a1c0398d1721ce363c6cf8351149e061c0298009198a04dc2788d6d05d2040c6a59013200205546728165016e029c67f80a1200a35f46ae821104ee329c6e2410380e6018c6c78d6d06be18f4318805f1fae0bec68b90e71b3e0d443438a4f0f22061c029813709e202c40508d7d1f62090481385e504ee3712050cfd304421b82039c05f026e13c4039822900be05a4809807319c240040b28cfd006204dc80a805300c636240048cc102ae01bc31e86311fae0bec31c86891ace0b9c05081031af23ec485d827704221abc308857f1b4e17dc1b84103814e3f4c12286c8814301cc02f800902723302039c16900be40040b29013026e18f43188fd705f613c4031835f0d12088c6cd83c1077e0284139826500e6040c0a2820319b20b940d5c687123a0ce448d414580be018c0b4822302731a1c0aa801900cd040e02f8063026e13c4050827304f604e2039c68904e6099403786871a2233c46698d0f06a200c4053824503ca24c41a080728143017c09b863d0c623f5c17d84f100c60d7c6cd83c102d2088c3438155016e4004809806f0d1618a4344863b028a0bb40d584071ea604a40d7867f092e06740ed81030dca1da436880a1044a029c0dd8ce8844b36546c984751e6e2aba0edc6310c5219fc6888d1b03770d4479b8b4082d3017c09b863d0c623f5c17d84f100c60d7c0b48d471b1209441ab8137202a05ec029806f09e21a1c1738a69149e0f04813824104423ec46bc416985b2017c03181db00de04dc31e86311fae0bec278835f1b360f040b48273040606ec7d78187026e18f43188fd705f613c41af80b70182089415c8d3f19ea0d4417290048573061c02982e5057108960c38d451aae33ec172836c837701bc7eb8d091a2208941aa81e482d3017c31e86311fae0bec031835f05b2076c0b481ba85731a1c05883551f92028452786cf04421dbc67c86e3032905a67eb813709e205a415c868b0c5218f4343900102aa007c060817705b602140f142e985ce225216cc05f00c6076c174805e83b700240ed8cc083770d8c7eb863d0c620c0403781370376366c1e083c31fae0514112868702aa02dc06082d91a8234fc67a82eb034a00dc0f480170d621c1216cc68702aa03048008157030e3f5c0a282d901620d5480542d9828a359467d8d5721ae06947fa8194844b3f5c6848d111a1605f405883551f9209041218fb11a1d088e037900102ca055c8098fd7001232fc659901d195e32c402981870062088c03c86c50ee61b343c780a1198e105c7a98cc88447002412082451f6232f20f2c2730d0a1ecc13d83c483b73f5c0048cbf19da32cc65b818706aa422c65880b900123f5c659805300de40040ab81930de61bd43b787690dc61b4408280a108e2105c27f8cc8832b02e4081406384da017c7eb8137001218a431e86310602018c809900102ca09ac1118195202a33046b38ce119fa35e4106900905b6356485d82e704490656343815504d602dc8008165202604dc2788fd70d1618a4344863b032a40bc13881e51ea604a423482d90812076c89d42d9804200641cf41e585da0792112c2d3120d088e02f868702aa006409b84f100ce06520f2c1450d161a2420381db1afa371468b8dbf19ca01b40c38103082602a481541ab83ca366a0cac009198a32f42d782711999018e02f80631b3e09ac09b84f11af216bc13886ae80c709ac03141698356366a031c62900be3f5c31e86310602018c1e782130cfa18e4138857f041a0b641b08169032a422c09782231ada352c6e28d5d19fe370c1a982d30aaa2782111cfd7028a04dc278868b0c5218ec1e281db030e0b941e58431200205dc1fe846d097a11c408486e50ed21c0c7e98556832b18e43188063042615fc106813709e23f5c845812f032a08946e24195a1163f5c0a2813709e21a1c1e2818705ca0f2c0aa8439016e145408186e50ed20dcc891416980be04dc7eb84f10d12088c1338169032a41f46a58d5d1a2e36c467f8353017240121e7c05f00c60ba603382b9807a1a2c3438b8e844b176438741db9b360f141df822503b506560a2806f078a157c0c382e90b5e34140ca80b905710ba60c38d631a86361c6bf8d8505d602cc2aa83188573051403783c50abe0284367876f0dc6040c112c2eb1ac616bc6ba422386c2017c09b8fd70c7a18c418084f10d0e088c6a58d7d1b620d4c11242239b363f5c0a2813709e21a2c344806f07820efc11182b9030e0b940ed840702d2))) (q (ReplayFast.packedGroup 6 0x16ca6a9c64f0ced354630f84550a91353e03b83ea9a9b138c2634d4b8ba202141324d498b4a0f5a6a3c2df02460d92699c2b51a6535161c7854a9a8714ac312405b82f2016a6a0c66307ad34fe74d82e71da934f672a82e71ccd34ee25d8732895f12bc5c64d39854e3eaa69ac1a106c134ce19f81be9a630e3c2a24d2f8386152a696c38f08b134ae0cd81729a5304f43be4d2781a205d2692c4d109522bfa691c52d0a8d34862ea869a9a3b06b41b24d1b827a0c7268cc4e30991345e01490ef21861ad268ac19b06c1344e21f845a9a230e2c2a54d0f808e022a686c1110892119c7aa84989a17178467e41bf84420c6a0dec1bd037e1912684c06d2161145e28b84fc9a0f10641b78561075934162b083aa9a0702f43f74d0180de105c3544cff81e20b7a129c253011533f632b869a99f7183421b4cf98b222fa267bc58f0b1a2f8a67ac5dd17e133ce296854899e30f7c1ee8e4299df0ff42e483d099db3e147c38ceb8b921302673c0cb02a91fbe02987ee99cb01340124ce38a7219ac32241e58516079485e4ce1834e090c1134cdf883a154c1d34cdd8bf20a4266dc0c50229336624183b699af05ec815810899ab16d4199821f0651334e30c8698999b0d1416183289127136c04281769123224444985911115332e25d8682999317742ff4cc783420e82662c43d0942116a661c52b0a8d330625d84d50a4132fe0cd83a0997b03b416d4cbb89b226a265cc0f505b532de31b82da996b13442334cb381820532658c5d90d3532be19990a0994f14a41f94c078b8e1a3a5c7c37f07650e861b2826f06c10e6e1cd801d07412e363328732899f13b42674b758d0a1a3a5a3c2bd05b92c9e15e82da964b0444336849c96330aec5714b158cda0bea588c2a70c212c2e224846a95ff11242344afb85760b72571c66d02220bea570c64b0d1d2b7e11b832e95b7127c28f4acf8bb216da55ac19f06c1299e3368111095a125a265c4e309952976153836494b7074c3b84a5981f211b252ac4210a15294e313868e949f03ec16e49a981de11a24b8c0d702c125061528364927f08dc2604939846e0ca249ac2bd065124c6152861292530abc190491b80de01b448147f785420d7a1f3c42507cd02863fb80a105ce3b42481c52d0b71240621f84cc91e301543a090651fd241b4455c00d03d522a603784190d51229e023808890eb0f541ec83791ecd216643a818110b121d643a8e9103123ac243ac1870306062c7494859830a060c74d4825815e028c0568e6890470d541a1481d805e206605690ee902f14dc1f9414586aa42c40a28342902b13540bb4813805e06c61d381b121dd201e01d80888fef028474c47f5818a05323f5c5d108111f6e2fa85530bcd1f561728fee8fa7032c15e814c8f6f010409d47a5818205940a647a383ba077c15f82da8f4302a401a83e300f91b8e12181a70dc51e7e35b90ee8e6b1cd42af46d183520c5c17586d08aef1a3429042298a7e08a22b9c5730aee19123c7c4d71f491e061c183810c8906ee17581bb1fce07a23b9c6b700c11b5e36b822a8da31b4411547718576304a3b7cf7d0ed11db601483e321de430c03d476b8b9212123b4c2e30abd182e305868e8ecb028c01490ee8ec7135c347476186d20e923afc0bf02291d6e01590ee806f00dc16980d88eb30dec1cf405b8052056c02d474783d600541d3474586ee0ec239ec2f505de191239cc5550bee179a39ad05b075501e603c80d90d561b1a398cfe703d91cbe24683b68dcb1b942af472d85ce155a394c2af06351c962f985a48e47135c234470f891a0ec20b6c16d07fe0222385c02307391c267bb81de8e0b191c34747018aaa17dc7c181ea8dfb11ec08546fb86ee0ee237ac4710a9a0ee2376cf7703c51b46368870c8dd30da41d346e58e0618a418546e3a07e089a370c55f1fce155a36fcfd10aad1b761bb839c8db70ddc1cf46d58b960992128c06d0486069c128437b86fa0dec322425f84be1a3a369cd1f21dd1b46810855e85ff3fa435f9108828302ec0a042f785ee18dc17f46cfa0b60e9a366c675061d06ae0c581aa849302c4806406980d209221bac05506e90c6602a83188d97015c83a449b81e2126a364c41121c51b1602b904a8d871a1c7c4419582f6065235dc17b21e5154620785508d6b01a46e6406180a201820f4c05503d101f6034807c844f01b4113414380d6050a0a4c06b02910ea602b83a8874f015c1d3407980d201e21e3c06f078d0e9602b83a4875b015c1d643ab80ae0eaa0f7c05503dd07ae02a81ea83db01540f6410b80a6042a082c0530209041e02981068213014c08443c980de0f2203dc06900f51ace21283e4845701b411545bf8ede16fa358c76f0ebd1ab63b787228d571dbc36d46a98ee24432352c7710ec91a8e3b887448d271cc43b646818e621d8a33fc7310eb119f63ad876a8cf71d6c3b046298ed21c922e2c7690de916f63b985bc8b871dcc39a45c18ee61bea00bc6ad002d16fe35480168b7b1a9400b405b8156014402d45ad862e060c1a1455f80aa3f4a2abc0bd00a6405a28ec6651f5113be3238f6e85bb192c16e44c18d0a16fa195c687065511a63248468890b1a142e1446f8c9211ba235c64908d5119e324846688db1924236442b8d0a17021fec6850b890fce34285bc85b7192c16d42df8c96) (q (ReplayFast.packedGroup 6 0xc245b950af894e066c85550ad920631f2855c43f1126034422d505d854209a281fc44f004940ae22f845905a6354280ac30909b620345be49cd843e0eec48189cc9f530c2481f4b07826e2402582c30713c1215e32d833b0d3521564ec83071371214e80a89de90a30c1c4de4841a0b228fa41dc1f90b01206e82e8a16901b10c40ce8522900328c44818a2c8d2b134c3824321845e087c1dd832110021a544068903159e30e442a90ab1641203610f83bb12062b3c63d4695845e0c8413b82731f0a087c1dd8851160a20ec21f881b055e214c815833f101a131c27686951082189433685290a56161c42b4b05843e42bc57a4851845e0c8410f8b170e520ccc19c88ef0fee2dda400c21f077620044818b0710a22c14857883890a320041dd821f12062c1c13b82731f0a42b47d488510b0216743f350ad8776087c48190ab15e12c1e5838c7d139b0c244e68b72960f087c1dd8fdd0b363ea463b4801843e20048568b07107642be09e8928a15b20041dd883321562bd27eec27704d61842400c273162e211c61380d71002321c4e8c30916ee27361528fdc90030abc16a81c311de0a8c2d08216864308bc10f83bb1fb220044818321139a28b409e87fc900327445188801215704f448050a986122dda852c4a717b5428e2c48d52a13b03140a7509b8676271284bc30916b54246311845aa11b0c14539508b860e271a844d02718f1421e82c8c86a10b04dc19550818322058a83fc52b0b16151283ec2ab065541ee32b85dd0d3141de82c8bcea0e741cc62150758cc615f2839c5dd187941c64ea833b136941be2ec85e117d132562ec85e1192941ae2ec85e1187d41862528baaa0bf1144322505d9462416e51d9059887e3532829c2f30255315e2768c56a0a317846cb504f809a0e7a826c3031535412e1848be4a09306442865047816a457a482c3091209410e1ec8021029d41061848b5ca07f2d744818b58a07b10c443a46cb8d9604ca80fd01f187540d62ec8d96a02f240c80b85b6a0670ce485050319daa2fb2817c3b10b0d40b624f8732a0571ca440d4fa18a2210847d08458a04f16446a9502592062b3c61c502392062b3c631440b809a102a80fc30916b1407606b845a9faf0c247eb501b972a0c0c56a501986122daa80bc5d91485405618389c0a027177467e501184d60d7a807c903159e323a806cc9906122dfa805c90319220c245be5009860a2af2803cc99060a2afa66bc05319ad40162538be4a003129c5f74fff92062b3c5c44ffb860a29b27fcc4a113d93fde152835e9feb0c1454f4feb894e12845e34fe393ca271c1838a4c9fbb09d41af4fd99426240c50b4fd7860a29c2190c5b90c4214b419089cc9fab129c2508a289fa7129c4fd4fcf936a0c1c4fd4d6389aa358a6b6c6871ad9337605a8cdc9a1b12b46864fc581623f3a3edc41d0fb5120632984809b83172c6e040db8176036a6aac5d91aa935ae0c28d6a998306746604d05883a341267cc58d19f11f560c387d4899f1104267476d81521db2364c0b30d913eee05890e89b2b136c6ca4fb98b16330a7d8c33b1f29065602981948d6b028c35a416d808605b27d7c04503c53eb62b081b09f5314c42dc4fa5884a142a7c4c3331f293e0e0d085209eff0b0c17c4f79831a0a041b24f77838e09327b7c59f1a813db62c483d69ed3007c00c81e09ec306cc0ff4f5d85ce36b27adc6410b0533be67784c09eb3190c17e46cb8ebe04d20d8c1b10d953d5e0d481ee9e3b0e3c6794481894610f42404f1b89a211a276ac5dd0bb22f9a768c66d091a0bf274dc38f11793036620838f18193a662c5859117d533de5f28cf717bd3a5e04f81e91fce0422749c55903de1c0c3838f7b0e86042404f83aa9cd306d40ef4e678c8a0dec72ac53b0049373e25386769b9b15b41d94dcb85c60c626e4c0cd02a9371e05590ee9b8b00e42a183948fc3172429e83cd07e51f7e3ef87e7038e1f821b6c4d506d9370e01588189b8308dc1314dbf808e021a6dec2ad0c4936ee2b081ea9b73136c0bb4db789ae11b26dac167011136ce21f84589b6306941ba45158a2a13da6d7c66d0601036e018815d01b51aae35586ea8d770bac35d4dad834a07a26d5c5dd067633f26d4c5611af5369e738815b1d6d36960d483749a1b19b468647158b821c526d1c01307590db62e7868e80e701cc1b64da18e7e41947bd906d001604126cfc47109f9367631f8633093116163258f4e8b03161431985809b37135c57f4d999c6e05ec7194d978c9e1a626cac5d1010a102a6c9c3391f3d340e0c08d029b23071c2a541b1802a000c0d84d8f8a5615126c6c18d0a19362e32c869c9b131adc3a583a49b0f19941eb4d85887a1162409c3691025360e0f78fe7021536066c08f1b0aaa3c726c0c5590ac23cc26bfc66707ad208e0be88228d971b2c0f54d7d8c7e190c0e04d7b834a07aa6bcc6d30ea935de00e80231e8211aa6bac53707f935ce1bc83d09ae305f41a9900a828702ec0ae81429adf0d441484d6d810e3d3c0454d6b898605226b4c181017a042a6b3c167010d02e60c380b90fa9359622783870c89266e0c3810a850f01bc2d781a906ea07ac4cd8707050e1a4c2f34d6382e640b440a4d618962147a6afc21f07760ff26aec6870d1d356e225839c9ab314b42a24d5789aa148a6aacd4d0c3e) (ReplayFast.packedGroup 6 0xb5431182b30562116c2de84730e761d8247ec8fd170d1a5634a83d491fb23f4879499981ae0eec4cc89af1946321c861843f210e304464c845b09a62b6a4ccc309167925c64c99059133921e60ab83f707a921ce63c9059191916de6b0815707aa0fdc5c6903d13320eec4399127077621cc86b80d70d0e4514382913b07de4434156865b05aa21e42ea85b70d36087c123833312e223ee09b832c90f3184c30782a711f521ce1dd89611fca17842ea90d307de184c30782a710f2166c439499982ae40f406b83bb13320c1486e900b0baa16dc2d9821f0c3e333422d84a71579402e89290b293332664481821f199a3ea6182891e971b402c0ab83d507ee358406b868707762e3426984310a3e127c34a8fa9225225a27d4cd1318f92e3606b83bb171a3f942ea85e11f52071c69182d50b12188c22d849f0d062f7482c8bd29f533e144b483d9070e3f644b14b8d9f0a0eec8a283d9070e435c8a385d50b66187c22d849f171a0f2c7d451479fb22f7a8a2cc9120b231f28a0c1c71a45402e0ab83d507ee358406b83bb220a402c2ea83d90042055c7fd91450b6d402e6b080d707aa055c1fb910502ae0eec8a084311ff60f64010900b228b087c3ebc2c30fad450630785892166134c28f90ff893e354a859cd53094e2f52805c66f201641648594999931e41644cc503d87b20074043903c9ac33e148a083d51ac20eec7f285d5228a183c1f78d5d21fe189c315857ca28b17844fa859b13f545061dd91411ac144062699100a28314b4481821f0c9e45044f78b07960e0cba8a1c625026e0aac1974d6187aa0eec6b051418556189421f89ee9ac328b421f9059098e28dc27684d308623584510513f861244da89ec67b0e8144ee1618ccd068a199c13982f8a273139434c5137860a247289ac2ad0cbe1892893c1c7224d44ce1a29131854e0d7a897c2c3225b19ac17e512b85ca11fa88ec3bb223944a60e3911ca24f3f9469185d5224b162414f8610a24714b42c48546a2430ccc34e511f999a0d1487c511d8a5a151c2c4860f0baa16ca47ecca3220623f288dc29f221d424684882d4a23319b40888496a22f0c145635113854e184a869d0d312d14446153910f868e0d7a886cacb21ae1a84562510b84de3dfa47dc59b11f5441e14f836495b710c456d5105a1ba0c244a251038cce438287fd0d321fd4406218851ea1ff178452350fd8862183a87cc2731efd43de08881f90cda0bf287ac303152543ce1818ac6a1e3241c1838908a1db3db42a350eb860a2a6a874c3051241439e1568314a1cb18dc1eb50e3871e240c1f482471e3943862d083d6a1bf128c2538c54a1bb071c69182d50c46436633a845aa1af14c42f085b2a1ab1624690860ea1a7191c6ae50d184ee1602867c2ad05a9433616183450655432e3358f7ea193128c6a950c780ee0932862c9151482281c861c38f217301dc1f44b2194362c845b04855a1722152857c263215b0994855c045011142a618489f6a1130a041ac504389ca3e7a24ec66b02221272812c58d1aa5408e2f08fe4a02f2d4480ac3031529298e1828a62a01f275c18389b691770c2445d4fff80e209a27f0c6a114093f76199835e9fb3166c83a4fa99916128462f4fa18546185a6c2c4a31785358e21e845a9a570e3c6c24c93871e3562617c6870586338a5bfc4e50a192c861818aa294b30c0c55d43f7801229641fb829904c92c6e19d8f9e962f17547f24a598012410c197862f1ab92746271869c8faf053c19747d180d61f5c48087d0939b198c2c349058c260a8c2d3481b827a20ba406c4ed098d20062c889f88e531964276869c89e3167c1e74363920a2e52190c4e5189508b62c88bee82e7135c1cc8a58813b2ce41838a8080133e1410f83bb0642136c042822f045a3f840aa817502e606740928117092a002481283bb185e309c79d8c1a80133e1404284db1fc205540ba8173022e049424a819d03360d8c004821f07762b3c4818fff201e408c8198b2080130214004809d10020eec5bf90a8813b02144e6821f013a021426d90af101a2c6a04ecc8518e2129c844400984ee206c10f8009165a1ca45ca4009810a136c3828009026e13c2004c17502e6048c04e837100121a5c16c472986721ca240dc085103627360cf8d62903709dc1398f85043e0eec042881b139a2744589d0871931274633184470b0d273621f89d1139a421a4e8cb1b191a324c157852b0cae18924e6c4db0e0a18c421f8085205a42ac0c68fa09037136c58b880d925204dc6954801833a358a1b1c21f0776405c4fb422d8642087c1dd8363100220347d4821f077608b462289031875203610f83bb1fb12006190822f101a0d8c40d8801139a274245ac3091169273610f83bb139a4164481901493a30eec10f880d1036136c1b189d1120608b482c8c90845b021426d822c93a3087c1dd89d1120609dc10f83bb215a2c4c38283391fba1abc2cd90c18bc231da4e8c21f12062dca400c80d1036087c1dd880120b2240c51b4801843e0eec400480d89b6203240dc81b06c60eec86089d116ff0c2482c8b7ea183021486084db0776430c116c7051fba168411683d9217600740f050c3a0b23262860cc871fba1684477481b810a0eec81e881a86c70a9413a819b06c542e6184830514c93fee1848ffaa16f0c1453450b39206)))) (q (q (ReplayFast.packedGroup 6 0x27ec8acc4a513d9455e29885d70b69455632a86531375454e32a8676a29f07dc2c1514d857a452e07d82daa29313942718a1ca28f28245198a49228b0efc2dc514399b604aa894c2cb0655449e4cb90bf13150b2e16482cb0049449685f84cd168a0efc5b5512387b2102288dc6530caa2a9a886cab11e8e2a3a6aac3bf1aa9441625c86829cfb136473e50f9884a2f4266ac5310bc2335467e50f38c360ccc2da84c911f7087c47d50d9a19a333409b8273217e3dfc336866b18c921de0778876a1a713945b150958cd64252865c63508c20f3a862c3031561430e1a28f7ea167199c25c83cea10f0d1468a5077889212ac233458f8bba163c2fe504f8762160a567c333204521ce12185fe8b73138c2658d4d026e187c30d85b90d3a087c43945b395822ac42ec8acf209e16cc10f83330c3e0cb409b84cc899f2b3c827821f066623ec267480d8882203263bc2c318ed416e2ec86590d35133e19d8ab1099e2a9a73ec4b91cf9413e2ec85b30c321a6a826c345199a19b487c4d2785aa09340388d26a083167c277503d8b120f3a811c2c30cce31da80fc687004a0b24733500b868a0d827f6c12506c13f6631a8fa69d03195c2ee91389cff2fb42c88be09cfb03bc2374e7b8b9a1c126cac5cf1ab935b61bc83d29ac312945e14d57838e2102190c4e3064132360e3886e801300241ea4c838c420b5263bd0f906512e962718fb0971b19ac29d8644963713b42718c5c94b329645bd47d785861f5c060832e962f28b44ef8a37138229962718b1a92630c1c79b48fd860e26d2475c4d901de11b2311c623108122d609b887386660cb2004c00910cb19242e684d71ab921362768c5490931904194484185aa21042a44845860624ba420c38b01a211b2307c34b06510fde3358e6685a3410450b400985a22ed41fb83d50b9a00241688687109a211438283ef0c1e166c7ba460f8d0e173438283ef077621043074845909a0fdc1ea800905a21a841ec8385070e211c1dd88450baa3f948268b58908b1a1c2e688450776183e424860e87ef0f542e680090c8e0fdc6ae484d85a200245098f8507760f641c3884d162e3f62426c2d1142628541dd90229093162486b8c35228225e2423c6470d0e0b0c33386448013446c004484187b200841a3827706520cb431787f3029d20ee14f835e893b173c498400985a22cc4423849d0e76210441d83d50b9a0b441dd8009225225fa41dc309108100262e68008893b0b4442083bb108e14b424e8b6121ae2d6c2d985d505a23e141828a651166167441d449d9f0a0eec1848c291866138c86b8c411e7635347d88c1f08761274551484785a2407c420c2d113d51a5621f843d18a516de0e3886485a30b442e683d4888f18941568a8e85a3111c16886870d29111e22382d10c8e16dc1dd88410fe60f52420c84d20b2211a3efc38f17490b462db844705a21cec420883285a3111c3ef83bb05a241645ec42d1932628c463c8c8718e2071c32784a711fa2124168902b1aa215062a086249093321c638864f1b9d1f7e1ea829910e5148e06882d4888f111c2db86870a461a54323868707aa1fcc3ef884587de1c123efc3bb108a3dd42d087df22452116425905910891fce3438f4e8a47111c3238d5d07aa0fde26d83f6888f1fcc22383d509a610c429183d910ea00746b68d670c5e1b0a420c19d1aad1fce22383d50862002600483f71b2a02141bc904f04cd1fc609b821f065d1a4631282d108b516f62f08fec888f16dc7c283bb0b7a210445a87f1228a14b4223843f20b2131c4808137219a3f9456186911b79111e4cb8849038e438c7f28d2317fe17542f08589088e136c6418d5d0c4e15f23f8c3bb0c9e23ac29687f1087e41641ea87f322823f9448186250b12175410f82ad1622333444e47f38fe6136c6ae8627223e2c4e18289268fe30eec1ea87f122823f942c485d51622230a3f8c7f109b63574313911f160f0c1449248eb91d641644808137219a4022475c30521ae2acc4758c7715b70d144dec1f9219522d61dd89ef20b227c2420c5bd1f0a0eec42088b5137a2b6c82c8b8295b710fc3278adb0a5a4414168862495b741645be49bd887e0c248a2852d1fca240c10f84c712021a448a148b5916a25345bd8b73038e193c296910513330b44479cd510c4922d67c283bb0612265c8a281c71fca348c47985d50bc2162464183030b0207e455d4841908222d24b8c0b31ae12106420843f0c9e416451b852d0b72189410f82ab160d22d65168a2b146a276c2538d531fca16242c683070baa28bc443883b137921e62538bc88b7b16f415283d510e70fdc0048d4a8b7b16dc2de83d510e621e4427822f1a960a8c47c487987760fdc0048d4b05464164479487390e60fdc0048d4b05460c2445b487387760fdc0048d4b20b20a8c45a47d186122cda2dec3d507760fdc0048d4b0546221c82c88888b6f21e42db85bd02ae0eec3e880d710e644ec1ea903d17c225940e382d5055a2afc82c8ab690e71f4406b8157077621cc81e83d490e721cc58988fd92e2071c16a86210c4643642a347d182ae0eec51890c5207a416a39dc43107a916f60ab85b707761f4443c89f713320f641ea8023004200740f180ff0b7a10c483b8bd88b7b0f641bc83670cde035c7c288fd12ca071c73f8e7d1cf63a0420880570722) (q (ReplayFast.packedGroup 6 0xccc09b869d0c37186c26443c389c641ec1428a07084a142c301849f0b120f0a3cbc4e30f2e23bc4c486590d3a0ccc19d91b68f2f138c14288ef1f6241ec19684250a16180c24f85890786071c125821f0a5e13bc632452fa17e22d485043c389de2912196cbf915260b2656790a0856302645e785f31739039e1588b3501ce138c33285f311de2d344f19193038e142c24f8f8f207a35145ae42b1a1a6241c4778b3c81cf251c6aa895081331a1c26d8e7b059202640738b8918f6138c7d88ac91f1e1e5c8c58c3881cf026426d82c90cca12cc7c780e7065a0ac44d189770bb20502158c4e3096619941588c371f6234644ae8ac6865b263c63c82b18bb20a1481e85fe81cf19943238b8716e6138c2ec814116b245d483d8449095641dc57f80e701f229b45c28c2f203d05062718cd311f5026634384db1cf60b2433283db028214bc7c984b31f1e253404c8a4918860c0c5d28ad281333e3c25984e30cca0cb404c8fb11a32257449640998a5a138c0ab85b911f601bc1e185af1a323ec409b8797138e1e740e38d2719e6092c12682b305620e44141809900f50cb650c832d12f925363438e7b13ca2e4c19689528a5f19944ca8c851f2628cc291c4b30659050616481410a5e138c291894d12573ec44958f8f12f62e9668c895d826e1e5a4a6c8ef0a5d148e29784e31f26050426d82c9050a3ec483d88ef1f1e253468c81370f2e27140e38f33049e087c03885228f2f19941618796929b199461e8ba505863e8c0fc88dc91df138c29685d90d3e43cc34c452f92ba3e4c0a084db059219942978a31038e0c0c7dc8ab718fe0b0c7d181f911dd14be2ec8fe51246071c4f74141859219947c984b3129a251427184b31f26199426d8157183630744f181c71a3204dc81e85470c321884297869d05aa05046934c1d8a5a176447d494d929a2ddc19689da91f7138c34f8d190b6a0ccc47d4c1b967a199426d864716621124255907715fe039c07c8397203e275459d858b2281248e1dd8285049e01c47998cf30b5e0e2c8d791868a470cbc0ba82ab0a450cb681e914085930b2409b868709b639ec491832d18f642fc631432d92461a1c26d8e7b059204dc1968c1b064242fc63085d9237e3b1260dc32118f20c8c6254b6d8666408c5634923859204dc34384db1cf62db449191b1183642fc68c84c9183a10ec8dc4c1ba3623e4c5198c510cb20c0c8da8ab893270e2c2a449239836018c4c990bf13121764491499380c6260419189929837136c8dd84e3217e3464264843b0c3646e434c85d9183546ee7c984db23763ec48de8c4f154a17648dfd02306661a7a8dec65921421a6419985d920462ada8ddc28509ca452462781c70bb2093c6798fe5230e01c41c583bb235d2db68dd8b6d217e2de28ddd0d3120e42fc2648d19087646e45a949239f621a7c5678922a36f408c49551b5a242408a8d8c4e309ca3142483cb6306462dda164c68709b639ec1648321065a426c4838ec50d3a0cec5634ec58642241c34e833b0d32362e2ec8ac8920f196432d8aa8865b0c845c38b6717120c8e32c91728593426c27c890709b61a1c73d82c906660cac19682ab043e0c8c19d8d27125624b448ec5d923590c8e8698d27123a254c8ba8950859313e4483868709b639ec8da8323059246dc1818d8b15590c8e031869d0cb2196c491406389c6018a164c90709b61a1c73d91b523623e4c0e386c30592078c8db8ec706463b1418191bb0b7216bc34f51bb9b162a928dbc4e309ca0c0c55251b5a1a646dc8da8f9514e146d686985d90d3d241e483909b85861b0a483cf9322921a1c26d8e7b23760ccc196826b04ee46f484d8907067646d28dec9e3136645d44f251bb9f2646ec8a4869ca377196432d89ba920f3ec44834d27838e349a8dcc0ef097211a28dbd0d31b162db2869c4e321a546d64e385d9050a3bd28d9c11f023605c28d8c0eb010205d28d7c421080546b629685b4a35346a459e51ab93da071c4ad43e5a34e0f948d4ca85060627da1f2c43f23520e3c1df8f4d1b66140c1f251a994ee0c0c4f451a7967a2cbc1df90e3128946965168a1d1a5628028d1c6610c4946868ce8a40a33f2d244a3914113ad46761c78db2a337137c7b8519981a2465e24f845aa32b13ec24b5193972610945a651918666087c49a518f857a32f28c6c44f0c89462e09b8d18a30b10fc15e84a721f3461422d4b9d973a257459a8bd121f246262ec9187850a18028c2c0d105b5460e8a289f6a30312847c58bc4a2ff10945db4c278bb2215a5d2cc2716ba2e9454f517d8cae2f028bdc2850bfd45e6569907b159945de1998d14a2eb176432d8698a2e7176434c4a2f8586335451788870cd607e417c8fa3066645247cf508ba1162792534cf9f0f330d4c2864797865e09cc7d14145860a2a3455b87970f32193c1848a691136066c52e8ab9084a1764288850b0d3618040be84e9016205128b8c19b14b945be52e889a97e731148a28bf2a2db10fc2645167811605d26d7c1111b5d346621f8d1890f721ec183887c913b0c1444e4fd393e23f4c4f5489586120c1444a5061861222ca7f5d1671fd641845dc516b85960ca211cc2390381459e5d7916717b945a60cd817119b604ba8b3c4a317793f6626c80ef09723f642345165884a27a28b0c4e3146145766878174a2b7) (ReplayFast.packedGroup 6 0x13240e3843b0c3e188a4a3c32b06661ca434e898b0c3a349a262ca4b145214b42628f3a91e702645e9430184e60c02477cf8f18d5234e0e781d700490e461998c76864f02641938c911876328c1c882ab05862b2c32d8c7d0d8f10fc2adc5b90ab605021c8c099064e324461d894d18f90c9e04c8bdd231e026419388d3072224644d7852d0d8e0b0c4978997087e439a363c099132e138c8c590cd06563e24497439191a60c9c8c786c705860aac04c88ef0722321c56a84e322ee3e521c8c1c705aa35440ab852d1e3a189432d865715760e442dc85af028123be04c8a4b139214b432d909314691b1e4698327231e02643638c8709c6346409b90cd06563e2456a46c78132055c3638ccd043e23cc4778cd5072123ce86681371a3228d2363c52d0132055c4a381c711de33541c8821f0f3a2aec156865b11e60b521c8c1c719e60e448a0852d0b6a3ddc12585d9014e01ec36386b10b2d251e04c89fa91cb0a0412548d3864e02644698955132e138c7d88d19125e04dc84d48d381320c9c8c7894705560b0c47d88d31a3204dc21f852d11ca189426d85b90282196c2d78d271391253668c81370d85251e04c83270d8604dc68c8bd291df451478e81c71469239646984f111ca2d422d9c66d1f450c9e04c8c3312fe0c9c8c78a1b11de2a8c86685b3209a307a477cc450cb630a42718bf311de450462385890b9a1a642ea8b1111bd0c9e04c8c450a5a30cc5b08947143630a42dc8303129a13145518c1f058619b43ce811104e60c9c180494d8606426c551494796c230a42718fb11f3a2a8a495c3051441249e1848a12924b2b041828a3c924744fc87849078b2222d2428c90306122142481d0b713b521164aa8845123123ee80d8a4a91cb405450548d394b228d21e1c38f1e3a0f0c22f48b59a4617fc12191ac90832484182890c901b243418489488fe3447420047b5860a2a92377c1c714c63c747eb45b3826e42fc614452f877e3cea291c5cd0fe5133e1c78ba685670e3c5cf409981320acc5ea444786661ca2159c09917b23e2c15943e592463f921efc30314fd0ace296809907be44ec1598f9307ca111c4c18aa7143e2fd40e3865b055a0efc31290e30876305c26c8840888f14b432c844109da3d342238a0287cb14b4515898d18922ac40e38659055a0f9426c84cf0c490ace04c83df2276136c3438e7b1f26148c1898157069e14b41598aa7143e316c32d82ad0bb245d431284bf1fc90ace32c844109da1ca4312852f09920acc15686ee8a4714b4515898d18922ac40e3865907cb0ab431283e5099f10f461043df81320f7c811833317921ca45de43df81323e4c1ef852d0b66133c4838303151e2a9c1df880c899f28ac4df88d1143d0f7e04c8f9309b60f7c26790230666136c3438e7b11ca148c3948983038e22d467947978fe2240a291ca1f20b628f2267c6871cf614b42d984cf122626344c18523124d133e3da88d3099d16ce5b88b6513ba29ac291c659088236f21efc68709b639ec7c9852d013223ec1ef852305560b0c3da8797038e248c18185b287bf02644c68975130613b41ef86592369148e04c8f930d0e136c73d88fb0a46408c3618333026e2394492843f120213242768a1f18b6071c4914925982e416c61848e59892416c63945238d0e39ec47d85230f6a241c361813711c9241e8628a2a91f72dc45b28b810cb213b48b948e59202234e49181c7184e26fa468c4ed1f611ed6560830314790f7e489898d124e260c21f83de8a47148c50847b3810236e23cbca2b137e287c508843f234514be4df91751479148e54c830316ad0f9615683df087621021efc2ad2345026665f8098879728745078a01065b128469542c989b639ea04ccf8b0131039e66985b48133026407382c9065a0c841e5914518c23ec45b690a087972fdc32c869d06660cec8118a90865b312c19086590d3a0ccc19d902315650b265c38b49228a2dca073c09901ce3e4c164832d07be0f2c8a2918312ca138c33283e5176a13642559077079e0e2c2c48d9087cb0f944ae916c87970f2c6078a0721ea440c46943cb89c616f4291897312de12cc1e545238cca148c4f443df8132039c7c982c9065a0f7c8a291a71f1e2d721efcb4d0f2e469c5a1432d87be0cb427191451f6214bc5568c6922062392297c4e30cb242842978f3b217e1a641998273098a04dc2ea90230a5214ac1958ad3159a18dc2cd857e865b0f7c2718fb1065a14b42dc84c5151625ac3338fb1065a16f43d98f6d2281131632c90a1217e234426247b39fc2451a1efc8fb128a138c0ab914513c61ed45b587b3038e196485086991e7614bc20c821f0496093405383df1ae23daa47dc4e3169a2d14296865908821a74892862511a30ccc09b907c85933e2c16447978cca13642559077079e0e2c49542c99f26039c04c8b350592018c4c086590d3a0ccc19d902312490b263cb88d11f6223ec62782c9156d23ee48388fb09b239f48dc838b219624ae2c48d58920f3c740e38a1d0942469247dcc1505922a5a468c4e52292313c0e38f1d19e6305445ac38b1cf91e5e5008bfd06062a3488188d089e30efc87143c381a2070c16e42b1840a0f5a073c0991f26039c158879709c623bc49584e30cca17cc7d883c3038e3ccc10f879d058645e445084b309e11e762718329065e))) (q (ReplayFast.packedGroup 6 0xf2c26c814500c60b0c15586430fa22c4a2dcc2530796051403182bd13290f2e2dc83cb064e188c03185b9064e05141618b128b730c9c296814500c60b0c15e82ab137e284432a909314550f2e193814500c60b0c15583cb162614b40e3830522822a6433886251aa243721e5c327028a018c16182bd0c5e244c5088a2b087e241c22c8925071e148c501414580c6190c1e584d9028a127c4d4414580c6051437c8861058616e47eb48618df20f2c26c814500c60b0c155864301322b544d7865b190e138c34e8d5705ca187c23f88ee8f6b36341b046f98796051403182bd0132292c8b08a6913c63e3c15e8a3109b22894297c0ef033625940b843cb828a018c16182bd064e0f2c2538ff5142d0f2e03182c3064e05141e5852f0b730c144508ab68a5f0f2c03182c3064e05147eb43cb80c60af40a283270586271418389a313c505160a28f8f0b720f2c1298063058614bc25390e9060a2264483819b14ba2a82297c5b90796094c03182c30a5e1be43da45b9828a3e3c1e5825300c60af42dc84a7121a241c0cd89ba8b730f2c1298063057a26021e5c1451f1e018c12982c3079644fc1e5806304a60b0c15e85b910a10f2e03182bd04a60b0c428894d094e276453289b8828b051403188ed04a60b0c1e5852f960e138c81a819b060a21821e5c5b90f69051603182bd11da45241e58253028a40d426c80ef033605c409b852e828b452481a81448797018c476825305860af43178099128e45241e58911206a23cc2918916879745241e5890711e6136c291888491e7455447989b9136e0efc82c48f392ee10fc82c83bf11e627fa442c8851432289c09b819b02e2034466243cb920e28cc29183ca91e744ac7ca48ed91e61364129852d00c60b0c155864311da355c89f48ed91e6094c03182c3057a0264428915b11d923ce479825300c60b0c15e8851227e16e68a086750b7123ce1298063057a02644a3914911e51f462968d5684a70c9c7c7852d00c60b0c15580990fa224bc4c589970cc2094a3e8c09900c60aac15e82c30a5a0c9c32187d109b2355a3e8c9c91452198451a825388821892031c9531f1e018c1298c5918e21e5e276897484a7254c7c7895309b21f444e3896b00c61e5c6668273218619ac31a821f068a287c077819b08da05dc1ae804704a5287e2968865192a16d23cbc305154e2ac42208a1f0b222b044328a8f221a0efc3cb4a1fa236136433b849f01de45a24e3c9531f1e25ac031809918ea31742208a1f158619844e34a1f80c602644a987d118ea3174220896b133e071c66690cd04e604dc7a390c3180219ac4328c971f72326a4e3c52d1b791f463e889c6943b18fc225904e940319a432289dd8a7239524e3c09900c62f724bac4410e520ccc84284c892a725ac031832712a627741829087157d254e4a989dd064e25ac03189750c4628024bac9c7033629747a189750946241c4c149758b2214b44ba8a1b838e151a4a9c9dd064e25ac03189529403413458949538c9e14b45d78953087e1a424a9c8e90336254c33b49dd864e1f464b580630fa1271e46c84a311c126567c78a2b143e11042769035147a21947a68a0292f72e34012496b997a018c4f849538b2229746394921872e11b2472c04d073a131601181de80c71314031895311ca1294253892109c625ac4c48f8f12f525ae32781c70d3a0ccc19581370992187c33a85469243131447284a712a6018c3278623125a24847c7904d21d125763348e669243138c7c789490d3a0ccc19d8329124209cc6d7492d894a256a472c95300c6131447288a1125a138c18283091f3e29c41998ae2925b24b4450c4e3060a354c7cf850d0b1a1644199818d21b2228452e8ad2925b138c1848f9f12d62daa472c95300c616e426246f989c6363447245b98612138c81a81570b7245147cf850d078205f428580b3032610a433f86f890c324b452e886091cb138c32781c70b723e7c199869906ba16bc472494b8612252a4a9c4c5197a265425284a712a628947c78a1692a7131465e8995094a129c4ae89530132456c0cd8f8f120e26ee50c8a5d1105241e2ec89069347066c6a98591111e2974524452f8a5e22162718a2708821322297c86514ba22042978884932b254c2628cbd1303066c4bf8a5d10fd25fe4008d5292ef283429789fc92e742844b5c3330656259609b90be92bb243c7c7890c92a7254c65e809912ba3e3c8ad495d92a632f404c8fd292a7018c2628cbd129b138c479ca6913a923b6324915511da26ec27084410cee3d342c8900f0a46422a476c30713a9188e33a914080c7188c031904d098a32f43da89ee913702d47e447b5860a29f20a2c88722e228ca031c623098a32f403184d913de051424f84a501de0c142348aa50c6a447a0a2c145068a333413990c30cd6193c33b858d0b2223b48988c80828b193c18983050cee164455c88650289018e31184c5197a23cc4f787b5199a09cc86186270cd6018c8128c7e80c723cc327889b00c641444c8489b838e19dc2c68591184a320478e852317f51ed647987b50c9e19dc2c88305157244c444d47b58666410c3da4947894a3f5450646238c4613141848b3491e712942538c148c47188c2628cbd145e28c2311c4c5197a2142262c3271f1e23cc19384d9013232f426284e30f3a087c4a38137224e) (q (ReplayFast.packedGroup 6 0x228618486278b222cfa073c0e71f1e018c313819d11411e5e51887971449228603184d5110f13fc29048818c6a119a42ac4d50d1d21464d78a4b195a03bc237822d07163642420c65718cd0d8e1b18a4a8ddf067429346918c6e1cca313c063096e039a1f2c5890b1a413c46441418b222332073c141210e0f94073918f097f2a1418289f687cb018c0a084bf0d220b0c15e82ab01ce189c29683e5087e193c31246918282039c65e86ef210e14b4031884110a210fc3278691233a018c0cf885514ba220242ac64f00c6173421889730ced21460cf916f060a45c44434841833e210452e8898908317cc0cf830513751bbe0a08cbd01ce421c37787d19f52242a377d0870dde241c54346ef860a241c4fc43e587ca0c148138a328c4f210431390271541189e182890714310f968138ab88283039c0a082bd058625ac1f2814105860af431780e70c4e148c3778309201e0e3c3e88db312211f4627888508ddf1f4437791368fa3276c8ce89d68c4f050416182bd01ce189c18487d1204e245a3e8c309120e422a313c14105860af407389090c4e45042c8908c8c4f27944d9859122a50f960738141057a0b0c42a414181ce1f440a088a107ca189c1848a312342281a313cb4d233a2dda1f2c3e501ce1f440a088a100c6148c2e684310c4e22d44978964916b24bc4a948a1967a228445a414196ba24345ae830702811f4607387d107ca24ac65e8977233a2534184897513d125de3e880e7197a0c244f747d181ce0f9449587d1197a2cd48ce8975233e16343cb8b4b116243dc5a2497580c6148c2e684310c4e24be63b83331207193c86a86768fa332f44848cbd00c6240c3e8919d0dde403a3e8c43f09aa10c43e889d492570f940738cbd125e2cc4073892b12ea0c244fe83bf21ae1e5c4418a1521ee28324bac063086217340738d5312e716247ba496b92a6259618383091389254e7eb89e2929b0c1c4a3c3091369242689b8908925f32f442a492b8612283a1f2c0e7197a24ac1f2830912fd0f964f28b5f07ca2e4c21f864f0a5a1a42495d02701cd24961848916922b0c2448a49138ca619da486c309142d23be1848a1891db234c60948b5860e3e7455b43e5a04e2de21e1c43f087a2d8a0a0cf9d153d039e03181410786039c25f83e4910b0e3c5d444bf833e441a1f2c62f0a460b0c15e8b2107ca406c25f8997121a2ffa25fcdb3071e405a073c141078618bc03184d50d0e039c47943e59416292c48c84f11469039e16182bd0556039c1f284bf11da2fba25fcc451546311c614852d062a17647f284bf22e90f9603182c3057a1354590888514b210fc4b48bf123520f945a0488593ce292c5268919146a10fc1f240e785860aac5f7852d0a5e2f4c073862490c3293461389c88787018c31b8d3a8283218445a888511de0f0c643843f02810f0e47788b510c222141e1490d838e3c721e1c3c3233a2ea2479c5d30d1d0f0e4cb8bff1e3a071c1e18a3491df21844428bb8916b21844428bef231e22d45dc88ed97a610fc29689fb21ce413454448b597de25a45dc88b500c610c42e686870b0a2f4c26a843f0fa227ea45ac9691772018c26a8b4117a610fc5f883e58bb20f92450c43f21f1222e055841510252216257806290c30c9c5e988538f2e2f1a3f8cc6b0f2e321a3e8c1c70b9a11641c587f08d8f314c64486590bb21a6c19983290ab7087c8d643e587ca11642a188b48a5f196432d8aae879721d47b9432780c60c0627f8cc084a713b434c41458bb20f920a0cc451a5a3042073c43f0882307a04cc58b0bae22d2031c06301ce02646488141057a0b0c8048a368283018c07380991922050462a8cbd146e0c141848abd209a2df20a0c06301ce1e5c63640e78132018c0738ca3028a29040a082c3222d050603180e70282094c7c78c6084a7018c073897318f105168a681418132018c0738ca3186e05140a08ac70cda31e48c28a41061231dc1a28b868283026403180e71946050461b414580c6039c63084e5028a0b0c4ba8c78828b026403180e7194630dc563814198f246141828a4081cf05147c7814105860af415580e700c6193c18086c7079505160a2814105860af4073806304a61364180852f064d094e031814101ce0b0c15e864f06020aac1e58327087a156a0a0c145210e05047c78252864f24ac5544141828a0c9c826814501ce018c65e83010796066c3ce889f028229746c5479d860a27ca1e5d0eb14250e461398934864f0514843825380c6039c65e8321028a0c04129819b1382222c52e917514850c0655983051459094e182897515510516073806304a605147c7814501ce018c19383cb0cda0e443e884a71846193c27181110d3a1e7419983008fa30c2451686f989c629a21c8cb730c9e138c1c8869c87973fec58b43279f3a0c9a0a2c0e700c6051437c83cb094a28820a2d14b028a039c03185b91f3a0f2c37cc30916ce2dcc86989748797277c51084e514d105160738063028a452c03180e7028a018c0738327864e0c1c1e545b9a1be129460c43cb95364614559432796b246145b9425385860af40a2cffb10a5039e0318099064e039c1618acb18fa138c8a28c0910ca45d465240e780c602641938c7d09c6451460488650f3a329410f85d901cd018e04c8063057a0b0c0a28253200e28ea129c5b904a6) (ReplayFast.packedGroup 6 0x365a623c4d5029d31163468264807700ec0454c43808a022a533c44914cd30f669284d1095230ee0258466986f0cfc15a831a984f11047a64c23822204c24e4c5371391308626c846c983b17a440b4c1b85c607b2428c63510a1305e2ac8b74982b10747d64c0f83f2085a30dc4e30c361a62604c4d708dd30062d0868282bf15642b08e8e82b3057c0ae81591cbd057e72c815f1d4928f61d8801d00ce0d2451e4bff9cea056c73c4bfd9c8638ec722841d034a0da43674bfb8536019a38cc457176504162e28718817b02f40824bf98e360a2a5fbc24505152fd62e2819897e719543298a7a86470c8c5f84b8780322e1a18ec2b506392e96179835c973b3f1c66e41e5834e090c0f24b939c7e38e41288e3c970f00841ce46d19c8238cc71a8e3b0da238f25c0c29b06c920ae41684e310552df61bf83b896f3077412b8b778576012416d4b7591e20e9c5b8c00f002a0dd22b3c58d0acd2db62e7826296d7177c274869896c30d1c808893496bf04440994b51881a10a25a6c04d03c52d268728c129657249401280e105b52ca621e84a308b52c8615d89809637164458bc677162b18642a344978c8618dc24b495d8c962572382c6850b921c12589c0f505bd2a3e5478cb0960f0d241af4ae583f20bda569c5370afd2b3e17b811d06b92a3e1998a8e959b09cc10b4a9b8a5a2a6c2a349bf809a26fa565c50b0bea1a62563d129018a0092561cad117220c0c52343bd816a0ef2560c0511f992afe53e8a7b1e7629fa55ec5711ea92ae6173855e956f0dfc7c28ced0a6e0ee2559c41506de0e9237ec1890df91d8e2e68762956314dc49f4aad883a06943674aa987760fca553c13d217d2a8e1ad821a954317547db4a9f8c8218cc17e4a9ba35a070c10f82629527173c1528610952302241344a8f85020d7a424c93f046e212249fc5cb127d2a367cc81e095170b9c87d49c98b8e2722517c59d145d183e042860e94eb13648dc4a718cce34ea535c4771d2510160298da088071014346840294cb0b8c6d64a63a162297e38d8d6e8d9f15843678dba94b31c0c35e90ef000607aa525c1d31825292608a82c105b5291625b8f1a9487074c1e24a41896e3e0a51ec29b06b928ee2718f949467044c1d984989257248c4954a31821a0bf2517c29d0bda1852516c66b03f2413a515c12902ed25364a68a2793aa0c145304a25a28605ba510c1f1038121063278840943f067c40a4a17824e086a509c66b0b05283e2268154940f09cc2f6857e94070b1c0aa490d9636243463a49ff886a18524fec025029644a24f2c2c30b65278e336918c93bf139428549db837e31aa4a9c953115d257615d8ce286832cc42518b3285db11244ae42e986820bb417449c98bd213024e3c66920bd27161398581116a0dca3bac26b04e21302176c2750eea091417649c1836a08fa4dfc379004926ee57784a715d126e6082800b0d5126de1528268844f16bc11349b39656017a4d4c38507a1268e32182da932b090c4a248418cb221024c0c1110b6609e458a497f88f6340a4bbd0a1118925d653c8a7f094e2a224b9c4350c2d243e33589230c89189e313890e92d70ce45284965924a32f24a9c30910fd25461bb892492974184441492f85fa0324322492b8cda417a072c0e50049249615f82c10049248e162892290bf011c42f4923858e009248bc8550c22245613e805e92233b9c78283171d6d1a7e34c869f0cae2ca419c8b90921f2b9419f8a74921b139462948fb965a178459448ef9ff227aa44acfd306121fc243dc15502e921d60889119092a113c1d9486182220bda429c0ed05bd214632182f8901b0c241818a888fe32d04377cb31094e2cda313c33b0672297a311c64f0a5d183e26d87ea85a30ce480941678b962dd20a2c89510f5039e0738063033e0d1c1b040e781ce127c03184d5028a10c43774145828a059c307862705a2188a313c0e7093e0514307816700c60b0c26a914b1f2e2142307c14502ce183c16886270f2f2514184890a8c4f189c48386c7861227e2313c62722822752307c1450d8e19b41a58c7685a30b0c8a5416781ce05140b3866d05a2183c4a887971f3a24523cbc49f0e6626ba307c14505a2183c7ce8623a1522cf2307c0e7093e051416881670cda183c3998cac8c1f039c0a281670cda0b447ce862305861e5c52581c71e66087c3074797a05a039a311c49f0e662e52168c14502ce039c16886231f3a2514492866d0c9e31dc1998cb08c473e7443042d1828a059c07382d112d219b481642d181ce05140b3866d093e40b45a08bf10cda018c26a828505a231dc1998359031a149a168c4212311059e073814505863e7431181670fe20b4425190190f2d188e07381451f3a1b1c311880d0946252c487462390a6128c3118907144d214e429890711dd214e29689d916be071c2c885468d8f05140b382c310a61b1a0b3c0e7093e3e5c0a2c0e7093e018c26a81450b9a10c429185270c5e1b0c0b38875080d05160a2918f1246463c0a280e712d62186483862313f121166c28bb4864f2eb42518bba828b463c193884511f614b403184d5028a27ec52c8a89055a21842248d5690c30c0c5b78b9709da45d20a2c8fb0a5a018c26a8b2110c2071c52c843f21ce29d40a28ad690c321844f3432780c612bc19349098b121a0a45ac6690afd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b24dcc7550ea240a44dc4fe18ae20eca7ebc815213935de2838bbc8b5b05f4354434386a605f4036855d1ae2436c0ab85ad068638d4189814c99bf01b483642f585c209246e982f51c8a10746bb83e999be394217ac111076e09246e9809705c20fa472884191c8e0bd40fe8e3a87d3153413b85791c7a38ec17f8f568493048412442f582220fa41708d76849304446688ccf023a092472082ef05ea3f54722841d1eb53f563c083b08493092409a4d77812e107472882771c7a06a417f81e8849338dc088810d05c2027c7258353147a391420e8e5104f609dc1388e3b1c7a38fc0d481038492040c0ab814f1c6928f651e83b10e8a0edc00e8d7700ce0d048208b4099cb0dec6724fc982f6048471944e78166015c206806f1f9238fc273875520da05f40bd8e411c663f3468b8f729f9b17e47ad4fc988420eec7c4c7b7080633c410988bc95673e2472644e7881a0dbc83283a7156611c4273817d02f605e47208e331c6a336c1798e3b0ac23d6e13e8e5089cf3d6c02b806f081a0a041b79021031a139c1ab8b9d115e394413e835c89cf082c2738e3b1ca229947e3c27d1c813eb63788f9386ae06627c4c47b08e638cc7b9c1211c95003e007842c90e338f471c8e3f04c2090c43847618ec2390c5598f659ea2391a74bcda31c763ecc7218e971eb73d7c71c4e9785ce06946d68e970e0e1d0c3b04da38cf61cfe13d8e508cf7369408e8e331b4638ec1058da5023a38cc6d18e3b083a3ecc72187610e7e3dec7ad82e50cf53d6e08481870cf5368e20e856105ce07b438187071ef61d0c6d181069b7309b45fe4da59f0611dc3524d6d815e43ba2c9c593074d337e13d8e3a96eb09b471d4767816a17ec21646a58252392a273cf5b1ee6374a1d5c243051d003e20e855120aa0eac0078e4709ce1a9472647358aa6362c66f8593a27a164a1f4c3731c8909fe0368da4802b3d7c72785f70ac2107413f80b11c6e04a472586750b2e1d743a58f7d002909fe7af8e4f0bee10742b083d50ece179c2d5871705022dd4148833d1c8236e4367836f04ea09fc723424d8bf202d40e18561083a2dd41ea87170eaa3374147842d067a13ac34e86590cb61cd412643d58ac210748329021002b0e9c00a8dba84ff38fc13f8dd3015a30521bac3ed1ad909fe71f8e3d035215840f587070baa079c7af8e4f04fe1d0c2b0841d06ea39341ea8e370252392c23983aa87ab02c40bf8f6486eb0dd41f48e370fb60f521f4c74307d10dd60d4855903d61c1c3a1806d07a610741ba8e49016238dc1f4c51907d13e0e08e8e328e7315543ee87070d261ce42d58f6d8b5e3e14723473986661ce420f8db90bee15540f587070d023e7c2cb4f658aaa0dd46cfc06d1b3d0dd61ba8db98352367e13a8e3c9ae72a2c7194d6f8ada393c2bc8e3b0a9a09f413b85ed1c8238f43ee90210e2e3d9472485fb1add246e8348e328fb706340bd81791c6638d46dc909c8d4b103c3ed87670d4a41943a883a7077a0da41ed8d731c851f6e2fc80b5081e179c2d587db074e41943aa842d0a0213ea3edc36707b10fa66cf8d04801f003c2fc80b5081e015c1f4915e8cf709e472043e986de0da41f443d387a633742a985f9016a103c02b8f6d074e1d04832867b0cfa1d542c985970fb610b448d8f8320d93db62fc80b50aa6103c02b800f1eda0eac3a090650cf61d548368597085a3e0e19e84eb1f3d3db600785f9016a103c02b8f6d0eaa41b421684e70cb20cf434e4f6d86d2390c00a80050bf202d41e9828f0482154c68f902121de07ac6e98e3b00823e0c7b68e389f07080c12b43d3881e1c5c389871d20ca1a9433f8cdf0fb60ef41b3836f0b560f6c1e98e469eef38fc2fc80b51ee6393c02e871b1ade3ddc720405d8e821afc02e8cde9eef305413c8e3a9ee702d460a8e3b0bf2081471c802d21de1afc38d828f1edb090c7b5c2731c793d6e10582111c762ab471c4f4f85220d5c71b4f4d87623d1e24686971c993b1634b8e409d1315841b4841d075935162e782a31a892b7652b8a6d067e2b7252bc33b0672295a2b3c52b0acd124624886449af3136c20043e19af23a241f08e489af30f8c1ee8e4696a302bc6bc8b50981b303464f4d17881e142421640a38146345a3a9c3dd16a216bc3a99063078d2d461ee8b50837706940dd4ea586f20e7a569c5e915a5004e3f7840500260e924b5c0cb029921f619d896a8b6f21f42db88b89d27171c3ba85eb0c2139e632c917c9ceb048c10d4e678cea36ca72fc5d11e9d396619c869a9cab18dc320857c9b7b07e410d4daf8cce0f3a6d0c6371eb536363418127196f32dc1eb4d8b9c72150c72149938876187c4c98c209b0b074c4294d57846e099e04482669a8b074c1314c61878a2c9c0248c609a4f161c1b983f29a07161c2d14cc1834212f264ac9f30b1a27d2646cc8d11e932461698cc2991308dc6664c8781ae20da642c03b026932065ea9005176131fe19f869c98fb2ec42c88bb6853b0a740fa821a98ef400c09a4c718bda1842634c19d0a412e7605a8b9c98cf196c19f869a98cb172c29b84c098c308dc11e81de95370a0454d49cd86e6273262cc2790b0d31461108f328e17006c385492b925600921fbc92307ed1c560c081791bc9072e05681a7005a090c14587150395313e2248c4b8cda044424c4c4989c6) (q (ReplayFast.packedGroup 6 0x39140d28dbb0e0e19fc05a8e3717fa345c2fc85f51c7e1edc72746cd816239341388e510d4f09bc76246058e0e3df43a186b7074e001403045158166015c05a87b71c6e390c0bf9066890709c4728415f84da38ec084c2710ac23942058c1011c8a02d471b81091c9e057c71f80b1090609f413d82771c8238ec71e817d06aa15643ee87032042171438b81990eee0a42241ce3f1c9e391472885f709063ecc81b87348907393c7228e510aa638fc2418273040607dc71e82611c72090c4b144839c8a394471f8e3b002a085a0afce45016a38dc136826f04e238ec720815f0b02232414d8353167504260808e451ebe38e40848e3f0f6e390c136836904e238ec5568e5082133d7c71c81011c8a02d471b80b102123ecc1058e3b06ae120c728827d0c0a390421c817d14ca14045fa8702890702d471b8357034a02c46dd87032042171438b8e97052238f480482750a0239040be819882130a047af8e39020202d471b8357021239445fe813b841609e41ae88ae821302d471b8357050238e413e827706ba38f41308994820302d471b8109004200740808e4f027638fc1bf8483025e392c1ab848d147a04521bfc01d027638fc05a8e3701620dfc723806f06ee390c1c08021199e392420183e1081a14547258509084e1ee43a886a902f605e47198e350e5e123408a8c2f02a9145605a8e37016233647e4856d0ae2394471d85f900aa1aa41ab86a6820304241bf8e4700de0ddc7218367016a38dc0808e4908060f84059840d0a2a33647e4854d0d9a09b41358e3b04fe38f2366c7b91c9202cc2c48e3f0bf6298c5d38e4104fa185228ace490166162405a8e371c9614245cf84270eaa1cdc6e28e39035a38fc2fd8ba71ed6149a080c1090702008405a8e3719a2333c2418e4b020238cc397848d022a28f4671835305de3902080c1010907120c28a41098766042471d857103ee393c7d9903704e609b43664109816a38dc1d8848d1c6605ec23883b30a9a3cd4728827d1c820bac08482770dce38f47c1cfe91ead3cd605a8e371c6605ec7fa40b3815e02cc79a4f6d835a38e2080c0b5020204ba7b5c68d0c2d3d6e05880ad1e6b38dc05a8dd29d2f090c7e24da585ca390266bccd700da3daa6d1c5f705211d163a28e428f3f1aa4001879e8e7309d413c826f1c7a38ec39c8e3e8e6b390c1b4873494d7081c1058e3f07a6393a0b0c057016a38dc0bd840f0166155c71d82e506a6058453590291b17337c7b54a6b816a38dc0bd80571fde002c2ae4161816a38dc059817b1ef605822abc2e5034a07a438190211ef641b40c9c00b1fdd05862e2855702c2064a352c27304c1165e1728e32827309b471f40b5823a165c13c8e41016a393c71986a51c9a04a4725826d1c7e29ac172813894d7165c13d8e5104da38fc13c8e410d5a1c5c38f8fd1030e0b941a88cdd0212392423888718a3213f2352c59704f2390435286971ca11b366c588708d4b09ec2cbc6a51c76165c13b8e3d0d9a11d23aec26f10c1165e05a8e4f1b4a04a472586751c76047471982e7008239442aa875d1c7206946bd87070d0229ac2cb8e450be617d41bb8e49073e0ec469284388ebb04a472580b51c9e38ec72885551b46083471f85f70eb9369605a8e4f1c7639442aa8e971b491d7633a85970eba3df480b4e97816a393c71d85551b4617dc71f820d1c72362c6bd87070d021a9433a85949b4738ec6d18e511d2e38fc05a8e4f0aaa04a408e8e4b1c6619d417381ed0e0e1a047d985550b2a06b46c54e97816a393c2aa85f71b4b04a4725811d1c6619d417381ed0e0e1a042cb4da39c7609c471f81291c9609dc71e86cd835202d4727811d1c660b9c0f4870304fa18a4720813986a21b3205ac1391c8a3d6c05a8e4088eb09c471f4139827238ec1058fe1003a019a09ccf5f1c72079c7b68e411b46084c71f82e314ca0d4438190211ef618a438b81391ca209dc6e68e3d06fe090c094828b023a392c7fc84751c6504e67af8e391b463db47208a6520421c5c38186291ef6084c71f835105c6079c66e8e49023a38cc09c8e4b08eb3904080818705ee0c3c08484751e6a14647264da39eda39040f3811d1c660bdc1758896816b368c71d80b51b4a3a5c7c150199b16231a398c73102111cfe5c78e468cf70ecc1bb8e428273061c1a881291ba602b409c8e3b20721c6c14882731c7a01b481d85df0e7d02d67af8e3914ca408438b82131c7e0d4433d8e51016a0a3613b8e3c816b19ec7af8e390b12090c146828b016a17f27b6cf6d1c8a3d6e33d8f5a9edb09d471e8f5f1c72406c1098e3f034a079c80c81e90dfe202467085ab04fa3db4728501b84ea38f47af8e3904de403c71f50199c760b9c7c150178fba07b471e901585c63d3613a8e409b0739442fc8413016a15342388f4d1c66014c0c380111c7609cc2ba8e3d1a1219f42f385af19da391a008c18700a60bac6c1906d0122408400881ee9b07002c0068d829f0317e405a827904ea38ec71e824d1c721f747c083aa9e9b0ebc7a650118bf2411a677ce51083a10647228e47075e3e1429b8cee850f1064143500f84c2090c43350098be617e421c8e48a00f38cc1798e40a00b12347264ffb882244527fcce471c9202d47c4cf891c7d3fd62388ff91fea15547278f5f1eba38e27fcc7031ef60b9c0844ff585ce) (ReplayFast.packedGroup 6 0x3d6c454833d1b45005600a8e330122391404a841d0836103c7288e4d1c923d4c71b827b04fa38ec72080b10d76374a04ac0c5019638ec0488e45002a38cc04a81071ca215840088e4104de09d471f8e3d1f021f7472487070e86341c7448e471ea2390a04ac0c5019638ec0488e45002a38cc05b80951eb638fc087827104d6042c7288e3d0dce15847c14107818a032c71d80151c6602dc13e82771c8238f40c382eb15cd031623880c509fe3932065c0c51c9a09cc71e806d04da38fc7ad80151c66014c13c8e41030e1aa437880b7019638dc1aa87ef030e11c42d884f68197005471980c51c9a024472280cb08e211dc28b8e4a819709b471f8f5b002a38cc13c8e41030e09cc71e806d020d03160628e3b04f2032a083c0b70fdd032e0628e3b019239040488e45016e005471980cb0dfa40a40628e3b0312014c6c540c5820e38fc0488e45029239442b080911c8a005471980b704d609bc71e8e4105d6031437e414988ea041e00a8e3303120244722847b016e3d6c0838e510fde051e036828c820f3d6c00a8e3303120244722847b0ac223c45b883ac819b106c4bf40c99eb604e2048c0cd002a38cc08380c9035e033400a8e3300a615e42b8826d04e639447278e3f1c7a09e42fb8f5b1c82061c0488d09066a044e38d82908193033400a8e331b4a06bc010827504fa0322087c0151c6609bc720826d05d638ea083c2e71c75033600a8e33004200641d883b308e215340668dd3016a38dc033817b03ee1cc471d40cd820e033471f410780420ec40838f7b0d7a3d6c8844107802a38cc05b8471020d033600a8e33016e0084136826f04d638ec7208e3d07620ecc238854d133603167f38f568123024471f80c516e9032e00a8596818b005471982eb0352024471f818700da014c05b8021018a1c34836822b0bca120a048c0151c66061c0368053016e00840878e47012238ec17580c50e5641b4411840d082e38dc0c28e488123333c66880911c6a032c066857b035d043e0488e35019a032c0108cd1199e043c71d857b0765043e00a8e33030e02dc01081a905d60314386822b0b563e12062d0292042042c37a8f5681230054199821f026e043c0488e471f0a16ac3684091816e00547198187018a0524036810f1c760bac0d58e4d0352008408983b908e202446b483c10dad044e2a682871eae39443818d6f21b6208c71b410f80da0054719818700a6087c09b810f1a1219f413d8e51022615342ba857119da393c72385f70b5e179a089c0151c66061c05b8021077211c41728090821f09ec728841f083239347238ab719da190424440c5802a38cc0c3821f00da014c0108fc30aba031471d83b304f60084064ccef07610316375902103520bac0f44015816e00846688ccf018a031c0648e3500d6060c00a8e5104e209f413b827b1c7e390471e8e3b1eb60c5c02a8113021e39143b78e4d0922391c6b58417028d043e00a8e5104f638ec13e8e4104ee38f43b480151ca209ec71d8055018a38d413e8e4104ee38f418b81a904e238fc7ad818300d6008437f9021101241b411584150b56043a089c0151ca209ec71d82771c7a09c471f8f5b04fa39040628e350192031c6688ccf0a9a15cc2dd8e44802b005471f826f04d609b47208e3d1c76044c37f81e50a9a0b8c7ab41e582261bfc00a8e3f04da38ec1378e4104d638f40d78e4505c61b12089c0c51c6a005471f826f1c8209ac71e831704da38ec0d48021101208ac2d585af021f0f6472340158192031c010801f19a2333c00a8e3b021e39140f2857b0772044c0ff41e5821e391400a8e3b004207dc1d9410f802a38ec0878dd300a2031471a82791c8209cc71e83171eb6060c035841d21621c6c19883511eb607946d186a68663031471a80151c7609e472082731c7a0c5c0c1806b021e374c028841d018e0cc41408351173a228c34b8e4906ba06167a98e4c821f031471a80151c7609e472082731c7a0c5c06383311c8202d471b83551eb60a040f28e3904060d7445140159eb6060c0628e3500d600840c28e4d083e043c6e980151c8a45442b7cf5b04fe38f413a8dcb1c8100567ad85611b6238e412680151c91043e0c18055018a38d403590b11fd2043c722879f1b75043e010810f076106160108185083a1c3c722418580aa3d6c0c180c51c6a01ac06480c7004242c47f481851c82060c0628e3500d600843878e450ac2372a0c2c2751c7a06a46dd856f1c89060e0628e350192031c0108095030a05e40c18e4d1c6e390413e80b504f239446e98e3b0ade3054722456f99a2333c39c848d1c9e15bc1dc45bb830600840d4831704fe1f7420a86ff1c8e20241ec85ab045512461dc85bb09211dbe24683b88af715d42bd86448d4f393c1028e388b7716ec1ec448b8046334466786a7058a2e3424583b08d4f007c08a848d0d4e39323a8c26b1c791cde05991088e6b38f4720876f0d6d0e9e20e8561074d1cbe05a8e371c96142421084df02fe149420880b30e5e2e3c2a685791c761f0c6d8472f8842391c3978e3b0af20ecc1bb840319e22e7a397c06f082202cc02a8db11a0215343a883b306ee33c421341939c7606947228dbb0e0e1d0c6828ab31c7639140d28dbb0e063dec810841d00aa02d471b80b11c9202cc3978e4b02423f24719906d05ce064a397c0b31c76))) (q (ReplayFast.packedGroup 6 0x2c72785f71eb602d471b8555034a07ac380902104861c5c71e8fbb1e99010605a8e3704fa39040be835504f638ec13b8e3d03520054171810280373d6c05a8e37002a3914020801b00a6394413d827704fa38ec71e8e410fba0d540be87030b8a065c0ab814f00af05a471a40538036004c724800b1c9e02d471b85f7016239340bf8053020a072200dce450082140400d40418016393c2ac855307d1006e72280131c92002c020801b00da1f2471e827321a1010620d815e803702d471b801b1c82015c7ad85ad0e261d3c029401b80ae3d6c0058e4f016a38dc6cf827d1ca217dc20e80530e261aa40bf84fb1c99004e0058e4f016a38dc0098e3b040638e41ab80411c6605ec00d8e4507a605847e38e508037002c72785fb1eb602d471b801b0332044c37b401b816a38dc283801a808306bc05a8e37002638ec1ab82031c72002c72785fb1eb6048472586750082391468b87550eae1ab4358871b062216640e382928083108405a8e3702023934292841102fe1cbc3e187c1173a3942009c00b1c9e17ec05a8e37002a004c71981af00823914029871d0cfe1d9c3648e4d091a092408a40539eb602d47a74041881e15643b3875520ca40843a340139eb6002c72780b51c6e05ec0098e45081e305a009c013016a38dc0bd80550016393c2fd8f5b1ff6006e0808e4c802701bc723806d1c7a026c7ad8373171e11c42a680111e99002e05a8e37027638cc029817b0036392405980130426082c1088e3f1c7638e41ab82e71b5a1c0c8108fe91ef6171438b8fef03920a4400584232161004e00d8e49016602d471b813b1c6605ec02981071c7e010472880131c8a15b46e68b8f06fe391c7268d010a0e3eb2009c0b5027638cc00a801308e211ec726814700d638d40a7881509ed051e0838e3f027638cc02980b51c6e05ec00d8e490166103c35486f1002611ec72684711f26140427e4013816a38dc09d8e3300363924059840f02f6004c0a38041820e38fc00d8e49016602d471b813b1c6605ec02984130bf2010472281491c96345c23b89b88293006c0a48e48820f02d471b801b1c9202cc09d8e3302f6014c1388e51082606b40338e39003a04bc0838e451fc2060a083c01b1c920e8c0d58192803707942c480c91ca204ec71980b51c6e02c4726841f1ebe38e40bd80531eb6006c083820b030738ec1738dad0aae40847208d9f20d9041e2c480c91ca2010609d8067003a0ec47f0810680373d6c2c480c91ca204ec71980b51c6e02c4726841f02f639140c1847b003601042028e431d120da471d83ad0416153466b82e103fd04ee7b98589027639240648e51016239340bc8f5f1c7202d471b85050d9a38fc0e486f70e363a5c71e86971e9907267ad8f92830716240648e511ebe38e4033820b032505e605a8e3702fe057e0588e4c8277057c05a8e37002a3344667813b02fe05f40bc8e4d1c8238d4246848f1c8a139c72387db07a205541928d648277057c09d8e3f0f6e09c40c18e511c9a12346dc8f6c8307137c09d8e3f016a084c0d7842102be09c47288183090e149446241838822137c09d8e3f0f6e390c0d780b30842057c23880b51c8a0da41d290650eaa10b42ee8515024214943e1415f802a04541268e49016a07247228287027638fc1368e3b0f6e390c059824902be23c40c142879c6e05fc0bc8e4d1c6a3f5c27b424d8392391400a81150492048472580b51c6e02c4726817f0a0a11cc1268e3f1eb60d5c0cc86f320ca1d82126c589019239447af8e390f6e36e20e4c015022a048472580b51c6e04041b98e4d02fe07247248a3d06ae07963668e3e8393391c2108f89027706bc05a80b3084204ec7228121020239342928411016a38dc1ab81990de20a040e486a900aa1ebc71d81e184f20d720e4c06d0f6238f413a835c835f02d471b85091ee504ee09080b51c6e103c02b80b31c9614241ab813b033238ec37986f107aa1aa40a3c1471ca104ee05a8e3706ae0a0409d41ab874609b40a48e3e8307103c37441499c8a02d471b81831c7609342b08e391af6408438b8148830702d471b85f9081e015c0598a6b03061c6c0908e3302f60d5c858877f220e1dea0c1c0b51c6e05261ab8cdc827306240c5900680b304e410f82811c7a01640a48e4080b3063402c9052829338fc0c682e11eb6014402c801506860bd4095410f9c8600bc7e68b510e7d042e71981871235041e79a8e3a812b00b47ad90ef0d6e3ff46708c15012a38f2064c2711c9e38fc7ad827d04ee09ec7208e3d1c760b8c1a8855f20423df438b86b70516090c71c8f5f2212374a055cd731ba5025e21b84d3087100066e98f5b1c7e025c138826d04d6394471d8e3d0aaa1f7400086051c8900066e98f5b1c7e09b471d82711ca215541358e3d0fba3df435b87070d021c0c314826f1c8202ac71b8001023e392c17180c90cea0c342ca8061059a0724013802f1c7207840838e42800338cc7ad8e3f04da38ec1388e510aaa09ac71e87dd1efa1adc3818f7b04de39043ea800100c103266e980ab1c6e162406482191c760b8c7ad8e3f012e09c4728855518361c0c7be86290d6e0a5408f8e4b0cea01841868605004e00bc1668e451c86078c083c48b1ea9032e1a88da2818b055471a409584e638ea048c6bf0e361adc028826d04f609e471f8e511c82) (q (ReplayFast.packedGroup 6 0x440028e4504fa014a008c0051c8a002c6e980011eb601742a68f551c8600bc00886d30e9100460028e4500ba15341d98367076e00447238e5100b2014c13a8e3d0b5e015c727804119a2333c1e383db086e10d430480911c9a05fc28d8e368123123428c8d9880bb00447238e51000a391402c805304ea38f42d7800f1c7606a402080150fba1bfc383880920c61a4c11585e7062617cc21b83db079204fc06240598022391c037805900023d6c0088e4700de002c6e9805100820014722854d1eaa458c721405980820004007856f1c75015e0088e4700de39440028e45008200040078e3b0016374c7ad80510aaa1ce4720805311520c6419d87131b45014e7208187031605f47198e4d1c6e12344384011800a39145c7854d1ca2014c72080051c8a0dcc02080011eb6003c71d847100223d1c7194053800a39140058dd30002003c71d82751c7a2e3c2a680970fba390c7be802f0d6e2062020c0051c8a014c0208e5108321cfa020c0051c8a014c72884191c8e00040078e3b1eb6002c6e980410216390413a8cef06e5014e000800f1c763d6c0058dd30082042c7e34041800a39140058dd30002003c71d8f5b002a0bd408a848d1c9a107c728910904fa09dc39a4005802a014c04f8041000a11c417a811480a7003c71d80530002002c6e98f5b0361014e2b0855901923942002c001001e38ec0058dd31eb6305472880c904ee156471e87dd0e0e3df43a186b70752001440c40418002003c71d800b0155003e000827b1ca2015c72480531c8a01042a6800e8083002c6e980011eb609ec72882731c7a09e472080571c92014c722805d1c720a047bb80b11c8600bc00580411ba5014e02b8e4904f239041398e3d04f639440008f5b0016374c02c8abd0ae2390c5c7802f1c8e026c029405984f6394400080571c9217e413c8e4104e638f47ad82810016374c7278615119a01740fb8e39171e0162020cd6d0d7e0d4438d8cdc801f0a040058dd31eee17e4007804080bb01b4028802d0486069c87786b70d7e3ff438d8ce1217a0eac14583370bb61aa202bc2731c7a09ec72880011eb6002c6e980571c9e17dc02e8e390dc60eac2d585af0e2e391c68f8375103a390a02ec00104f6394402b8e4f0bee09e4720827300b2017404888cd13922e3c46485531c8901760058dd304f2390413d8e511eb607dc5c78e4501961c6c02e40918016374c7ad83751c86207452f86be80b306cc000800b1ba609cc71e827b1ca2005472385af01222074721804d004a0ddc1be8e4507fa154c46581f717cd015e1398e3d00da09e4720827b1ca200040058dd319a2333c02b8e450ae209641d98b8f0706391c20c85af00b208147b082e113c60bc471981872075016671e8f5b1c720d44128405780b23d9413c8e4104e638f413d8e5100023d6c14085af00ae08141a88b9280af09cc71e827b1ca216bc02c80570002002c6e980b1012a38e2058c1b3009a2a347b0405984f239041398e3d0002002c6e98e43005e016404dcf5b0016374c10290ef1c721afc1a8824317f1016602b82731c7a000414080591ec2403c71c40598016374c721802f04f6394420e82731c7a01b400080591c6e3d6c0058dd3158204e40c2405784f6394420e827300023d6c0058dd30a9a15ac0fb80571c8e025c4098e42812f02d44e4837480af394471e83bb0b5e0ff446540419eb6002c6e98d6d004e001401685511c721d040d9871b03be0904147400f8bf2103c0058dd31eb61adc360874b0cfe003a000ce3f16ea015c71e8e3f00821f747be86b70002392400587371ba5015e1358e3e800338fc02080011c9e002c6e9826b1c7a09b471d81a900ae083c0f58e391efa00b43b940578002393c04d826d1c76015c1358e3d035218340648e5100820aa412087dd0dfe20241138e47171e31947c240578002393c3068439143e0324728826b1c7a025c67d83db008206a413780571c820fc41fd8e471c8610642d7836b078e1d243a690210e223d5c19f822a80af09ac71e826f1c820d3c00a8ccf1aba053402b409b96ea39140008e4f013618340598e47016a390c1b480c90162394205ac3ed086d02ce7228001019239441b780b1883a1b3c0d48750813739241368e3b1c8a0104207800b1ba602cc0d8404184da38ec02081091c8901060008e4f0a9a0104724860d076e10e425785a280ab10841f08b5106d635b42eb86b70d460f1a020c00b1ba600047278041041e38e4016826d1c7609ac6b6826f0e6901061368e3b0a9a0004727804104e239442b08e45171e0154724860d19f63d5415480970fd5015613580b30002393c1388e5104da38ec2b08e450a9a2e3c7238e3d0cf6014e20c836b0e4a1d4a020c29f000215342d28e4e80032dd40008555090500060058dd304da38ec1358e3d0002006e17f87dc80274014719400b80263ecc0058e4f206e4062009c0131c7e006c05986cd1c91006e0098e3f040e38ec0058e4f016a38dc138826f04d639447208e3d0aaa05f413f8413083e057c72440138016393c05a8e371eb6004c724801b0082394402982031c7601542aa835702f204046d18e4d0e2e1c6c20f9021115642c2029c00b1c9e010472885f7002639247ad8281016a38dc71c80531c7609cc13c81f706ba38f4130835702f201b412186e30f06415c2f1894e80a7) (ReplayFast.packedGroup 6 0x166424588a48b3316647c68af08b333e3465c86371f4e2be407a82df0716070c2cc86750a9516667c680f505be15ec7cc8cb9009a077c4a881c314a2195458d867715ee16242c6913115e609f472a459781ea3e6426c8f8f22ce066c0bb817f99b605fa2cacf8d15dd15ee15f8cb88ae71364237456f84f609b44ff456d991a22222b5c5f50bf63bc22b3c55d13f115862ab83e90b2215761828a868aaf27cc2aac305150108b673f8ca3045a32b22a9c4b309dd05064678141118d10b621689688aa3326c8528c308a3700fc7f944c38986050a28cc01b0652055228bc66d0932367431d86430a111456268846e8a173d0423643eb871e0faa284c9e31255033603580cc89ef0aec17d44e788822d52267c4ab036112d644f88ff060e22e2255c38512b9104e25184a711c110362078413081a3c52248c6671f4d123e59f86c717e105ee38a8df302f6378a246c2370da9122e0e982de891309cc13a82f8890f3dc445a4325864a25aa241c27d06bd11d629e853f077110b6253895e83b7076c75b44238d1a13020edcea11dce076c76e424588264042053cf270bee3baa03cc031014e091405d815d00f1107e0aa816e883b190c225844d11a6293a20cc6370c8215fa20bc4071b7e100211ac2350a7e2882067c2c7019d105632b89d088231094301440589c63e7a1fdc21f18c90fde7c389a909310fd602686da87e307340ea802487db112465a407d814a01f219ac33506390fa640089fa87c3177405943d996b617845ae43d5992e16f464c43d38862185a1e4cb39209627ca063c0c702290f1e320863704e609dc2bf43c1895a0ec21dec6490ec5036e7438eb101b639aa1dcc0e301e600921d9c10d07ed0aa60be82a88067168401943ad8cb244e21d5c0a717ed0ea63288566870712cc611437f88260ef202ec66900b90ba626b89208127024c174437583722d321b7c2a516d90dae2568c4e82d7173c4db404382d6010a0b2c16501810da62e38c1c86c7112461e43558d0a18c431c85f10b063e1448a42ed8c920bb21a1cd970d3d0cde163892e8663198c817431986ee0e042364143977613945e440db82861aac06d40bd830202f218bc04706f20fd41ce43138c6a3d6217fc0f500290bd62c68be685e3142c2638421077635e2175c2810842180a154c0630ba21fca149c13d1a310a462728c7e851f163433b428d83f60702143cfdb156909fe25b8cba84b304f4264425186a217fa126c3512025092619c8728848f17446ae4243856a346a115c6630e65089e2688a40840710dc28f41ff84f209cc19441eb838e330a0f4c3631176223a0f2cfe303ca29cc1848ad683cb0c0c1828b968393072465585e1195907262ec85dd195106c60488b2a835f01dc12741ab890a09dc1f9418b89ae119a0c2c1851216062c48f81ab060625147c5868312b612ec092895f195e0d820d5c18b123e219c2cf896312c216844b38589035314ac2ee81a905c6404a0d4c65f0ac9064e11e81c08317062c0c98944834f0abc16a41939f2e127c0c984ab096a257c4ad819789ca196489087b4832703444ac8a711f16257c662895a8317199c3998a7112be12cc0c5895b0586428419c8932831729c44af86670966046c4ad8caf05f506167c58184830f09e410a418581ea25644ad843d01a2465c0c1c691182505fe01d812a82fb17243f941799f321dc4078825682c314a430c8d210981057e005857e8293133c5db403385461842014c029006600d4703413f827e231a0a3c04b0eb104fe74d88be8277167c6bf41399cae3aa41238ea6822735b42078d88821f01240228174821708848ab41099ce23c94788876d1c51030e061903e820f07d41a48860820b134407a84690c86112c22688d305b9040e13b827d0651040615d895d12f50306060814e8087010c04440cb8cd207e47d188610222190c31e862f0c8212641d7890f04de019402c821481932d04544830313f50316011823f04ee1f8205ac01f0032077a059c4250bf902c62e68f4a8157430463c409f8892112c516409b8d0a301a04bc5cf054a185a04ac3991b6d02465bb877080db0aec07882dc80bb14e41d7857c80b3012401f813080af0aec2d9405589a2149a029c4210a49014662684e518dd01068d88c7280370b0c5014015895a2bfa009c4a31a55004631b8cbc801f172c11b8484801b00947a083971841002e320863305f1001667b8cf91d322fc2001c4a5094e2d4a000c00f1c7600340008e33030e390413a8e3d00261adc7be8ab8800300040088e4900820014722800f1c76002c6e98015022a0b8400986b71efa157c0f481ed1c7a000c2a68b7d0df6391c721827700aa3942009c001002239240028e450016374c02987448003002c6e98001001e38ec7ad80131c8209d471e80510a9a006a028c0131c82004472480051c8a002c6e980011eaa043a009c00d000a39140c3818b002500360088e49008200040078e3b0016374c7ad80511c7a015c721802f00a62b0435b800d1efa40540f44057800a39141bb80511c7a004472480051c8a00041d982750762390413b8d8280a300447248041000a3914000800f1c76002c6e98f5b00a201b413f906d0a9a347c33d8053805e35b2008c041000a3914000800f1c76002c6e98f5b00a2004413b8e3d00da014c836827f1a3e153440e867a80a7)))) (q (q (ReplayFast.packedGroup 6 0x4f418e8738864f0c9c5e947358e861cd438d834d0e7e3c123a1c71b0b121cfc37b474195f2090c5e9473f8e721cdc5e98729178d1ce653e872914f51b4e36988268e6f0c1c1a04735893e1bdc395c6a3013a19f433d82b5060e1caa37bc7350dee2f4c5a088d1178d1cd66a98a888e4b05540b8471b90fa1c94530412d89aa067440a817120063f2c09646eb897a13540ce881502e2400c38d44e181da0d344298cbd05560b043978feb097a1bac108809d09c21c94782872b0e630c1c33d44e19512298453f84e114d11cbe65e80ed09aa067467381708e572ee45f286950cb614ba392c87d067e2b620dec1bd047d1c7618289f48e373f2c095471581a22c2a19acaf3066a2a0a389c94714c1028618289f8813303d404c80a08e23231c07a80988d6703d459a8aa716660bfc6cd8b0b0d1a2cbc1c580b30d660efc6c785d507762cf440b8b3a89c329ec2708a7c8e1f03d457d46d181ea3e62064c6d101911c3626c8469089a21ea383c70710fd1bc626c846908de113422586f08e0f071c43346d18da2289a380c30513a905ce0b9800c8dfb258c0e389f48def2fcc33b46f5a2b227c2378c39d008e21ea375c11502611ba637189fa8dcf2f5c2528bc08d471a8c57c409f8c7e027a371c1c712d11b5e26c827f01de06746e481708dab163446446d3906e128c41446d186123f3a1f5cba90bea1354368845901a2127c40a852700e210841f546d18bea1172367c229127d027604e8be4848f10f425190f882fb091c0be80e68d8f1b1c59f46cd9f3a179a364c307167d18263048b2e8d8b03b444946c18c960aec7ea46bf871e373c30c85448d031a0456c46bb9986232235bc49f0862134c69b46b193762be2355c43f203916c62d88a508d53179c59c456f854215bc24546a79f2e46647cc46a395e2164457b469f923e26d40e38d911636115c0d34693953617fa348c33310c11a061838a508cfb2a1c2c88a888cf72cfc2c88b408cbf0c244fa4623860a27aa306d17f175d182618489e88c0b1a3421285fd0c4a175465345f78c92026a2facbb9110a2f922f3c30913e5179611486448bc7321c5dc45db81c223b223dc47b1aed17161c78b308b630c144e54597872e062a072c0f701c916562ca8b4114c20c1407689d48b2b16540768fce8b2b0b3418480c88af717242698ae08adf04941b2454181f6293c3218468874b103c1d2452f8a821162261c0fb1346308224ec22b0b490f062e78ae081b7201418287fa813332e416f82c111a6026425684b9096e127c2ca82df038632e4321848b1f32075c17485970782162406d84c3093a14bc2c8882f17422f544b08425035e3de4288452f950e2f6c5e282918cc20a4224ecf99013212b425c8a89178e198424e44c381320a9c52e812903ee086a1e0c099095a12e47cc83c10a5e026425c84ad1f322a245e3849d813212e425b859507cb0a445ee43c1813212b47cc8bf30132127c33b40db8b1200142b782a714ba04a410d40a1893a32e432180f505be028406d846c8143028424e8099095a127c07a8cb90c86291431b8fa7058219047cc857b05be3e3426c815303be007402283c10afa3d8427c86230986233c1f288c6898719dc4868eb91ce63a340ae87e88143127465c864301ea0b7c06d80a108d9036e02687a2814303d40508cb904de190c52286371f4e1a3426b827d086a184c2d440a18b120264256849f01ea32e43218a450b2a18dc7d382c11f3215ec16f8f8d06be09b405089bf1842063c0a98361031a047c06d833f14fe130c271850c89872dfc55240db89f2127c2618a7f01b6138c2d88eb081b72164229814301b516c609e8d531021130e69f85c5028613b4271813d107d028665c86371f4e0d7c1368589093a190405085a90b4e181c2c340a1813212b424f80f51972190c52285950c6e3e9c16086411f323e341e0801d05d20c642cb868d06be06ac1b0815309f209b408f85b101420cfc2e284c31a7d171675582e71d2116c66a9890d155e2a5455d8c2715a9127665c82c10c8615ec07a82df03b20094174849d063213642d882df04de42ac13a8c448b630a5c1af459983923c2224ec0f5197218dc3208fa70132122c24e85991526050424f8d53119d166614b84828afb190431b858304f6395224ec5a90b4e3fdc13e8c58893316a42c1409981ea0b7c65c864308d601344a8846909ae1a347c68cbb0582054c52285950c6e3e9c2bd89bf0b32127404c8499091616c224cc04d0716070c32086370f4606ac24c835f041e09b42c18bd5000a152a24cc2ab06662f640df895e81330b7c321863705821a340268951093a26fc32082ab0b62122c0d5823f0b8a426404c81db840a340a04cc3330afa001413c81db035a0d9408e84990131076e55181348133076c2528d610bb6256c5e080991789176e5f081bf12c1171613884828b6305041c581c30a96231a24ec04d0b62077c21a849c8b6344c421a85b08b33233c21a868d0b3244c42d8c27d2225166631b82df038601344a8838b0c8216642c480051caa160c10084828b33152c5f24595998e32e431b8fa71f1a2be407a85b11972190c2cc846b095a127c2ca8f8d15da17145788aeb0b22138457b8f9b0a1917167c680f50c8611ac256849f12262baa2ddc3bb1e7516c67c688a4893b025c24e85ad8bda169a2cccf8d01ea) (q (ReplayFast.packedGroup 6 0x2c9c1e281d7039e03840e180c314023ee4541428f8baa17742ec8a8315622a120cfc28f0056067a147c02b15122be4149828f17b90bae19f8a3a85270a1c04ec02b013a2f7457c8a89051f0cfc32d816393a22f4a04ec0c900562be454488cf020a2f4c18e8d29093e20dc2ca80d88057058c18283270056272c4f8833f080a27ba015c32702c6195404e82eb00560264149828f07d6107469488791759107619f841d118a1014461441da26209f485183fb854e2c4430a85cd08690fae32a833f10561a72147c8a50d622bbc52e818d051e14445798421145d0a4e175809d064e0264578882f17aa2ec41498bca864f331c04e4163813a00ac0b18a7f112e0a9c53e8fdd08090c7e2f48b1082c700ac04e8d39112d027638d809d063e058c04ec2eb013a0c1c56c83270ef902760648897013a041625b8104813b0bac4028a51013a032438d834d005629e41f5849f0cea29f409e8f9f09be44041cd8a77071e152c75681c302a625ac07082dc87d729e41f5839b14ee0e3c0098ef9096229ea1f5c5cd0862240a1e9c5cd07a50f9625483ec866b137c6c94327903e04f459a42eb997e00ac2ca80c910a6192c65e863d02861c6c175831f8caa0c1c59b89d116690bae2ca80c910a6192c65e863d0286058e38d8a7f0c9e274453e4143833a20541b680b1188504b60a184e309da2ef2034c5cd0b0900ae0348a8915f200ac41b8d2917a500ae0348a8915f20cfc0158163025a0504015806915f22a2432d80c90b2a10747c78a4507ca2f1a096c02b00d22be4544833f025a058e7c78cc7178e42845ee412d819200ac07d806917ca130c16f80a1871634ba034c0a100d21be421680690df202843ce4069864e0284015831f0b6201a418287fb1a5227ba034c5b1150e20144da8069066604b453f8a7d027a138c30d8929099640d483d85d5043e0eec5428d75150504b654384d1034212dc29382eb06b901a64da82af150e193c4028793069e354c09680d1198e29fc34e84e909d61414281860302c601a416a43278142158401580a1063e0c9c1828f8f198e1bd46a943279f1e331c79b8d52863f0324050c02b01320c9c19a802b01320c9c050831f00560fac04e86c901ea127c1fd8307103e1acc59b43fb8c92134478d846f0c6a18ec321844d060e0b7445781cf19c90fae8a983278056026438d80f5025b29f47cf84e30e72349453f40a180560c9c09680a1060e026433d40a1825a00ac07d84d90142454a096c02b064e19f46a980fb09b2127c2348aff083a04b479b43278e22027218fc02b01321a0215ac6f1010a1c32050c49f0a8215cc37884690e1a013420e80850f4500ae01580a117ca2fc45448af913f60ad418f85e318ce17542ee85d905aa30dc5f58bef07f61ba218fca89063e127c5e9833f0cb61a7426f84e317ba1354634431f97a60c7619f82b50cb62f945dc843f1b6618942fa852d17de30dc2e48161843e0582050c02b07d60c7c0158557085e10b418f802b0aae10bc050802b063e0c9c2ab842f0c9e354c253831d019110be3278a870cfa373c44b8a7f01921a7c211c2a11f550fae3118a78864f00ac21183eb064e10b618283e8864f00ac2118d53060a0c9c064442387d600ac33e8d53099a03221f5c02b0aad0c9e1438fd2863f00ac2d842438bb21a4a05dc42d12b100ae05d802b033f2a2457c833f064d00ae05d802b033e1a8c37c8c7d0c9e0ad418f859117a210fc1f5852e833f02ec0158d53033e090c1f58bad1a52209a1f5c64f094e0c7466390a4863b0cfc15a849f0d3a137c8098cb10d360c7461b85d5043e0fac5e78bc9179a068429b84230a410fae34e84df093e10fc09e8625105620cc0b081a10aed0c7e18f877c848700ac6a98975048606847ed419f998e26ea05dc02b033e1a8c37c84e1085e196c19f82b518fa0fac2c880bb17a10fae5e5869d09c61cbc5ea419f805615445dc8be515122be45e9865b056a0cfc21f869d0c4a138c294852d0d360c6c5ee8bef0baa087c0cf84c10b920faa2a8c02b1aa6138624f819b01da214c68e8134899b25d4143c19f050d090e69a897480571c6c01583270dd6090a19ac73101390c7e40d8bca848700ac38d832709c219cc18f830715b22cd4121881e863f1c6c53c8a8714c2294453e8805087e04f4809869b19620cd42ea8a85099a0c7c29b8d5e89c31c6c0158d53064f2a2457c8bd3048620da015c02b064e127c2ca812d0fe225d418388ce864f1c6c1a6802b028216a41938f0509621384467402b8e3600ac37b849f0df2196c2a88bd30d3a138c2ca80d917b9154624f8c7d094e03b406c85510b222f5237cc67d15011bde01586a3085e1bae04e87310cf910be5dc8be515122f4c15a865b017710fc297402b8e3600ac24f859501b225d405d86f681b313540ce81711f9604ba05dc6eb12e900ae193871b069a00ac37c8f048057055c38d834d059a168c2a6872b0b2a3a1416f82db040a08441078ed31c2e3ba4673802b015a2964757842f01760362395c3270e361be625884e115121bde5e98a3b17b9138637584e114f91bae18386550da72cc46e78b3689c3298437c8a7e864f1c6c19385a90282138437586d30dee1cdc44b46f78e822a22375c32702821bda270c71b069a13847828feb01da04b2270c0ed0dd50c9e38d84e10e6a1a8c39586d3064e) (ReplayFast.packedGroup 6 0x2cea047cc0312da30142f0853119aa16d41108afc802f16c42f385b10b722ec40478bbf094610f43e287c70c9e14cc59c84050aae0624170866f0b1220bc1e482bb14b625842478ba108b6116406880d501a60e3459382dd002e2bc40e186251b260adc86381af09ea13cc2df828319bd023e2d8808f0bcf3e742f3408f8b62062420285570bce10b433a8a5b12c220bc5d080770576192c088806d1632015c258808f066607c46748f9f233614222f3c5330d51178e1df90d68b7301745ef85b180ba16345d98189080a10b45d1838f1cce2f32202c40517aa18342d88605080a3e342f345b1880a2f5430684050b6216e42f18623183218ac7ce89268c57139482488388c47101436682c3080a0c2431184e5048e41243fe4623880a2efa306c5b10c0a101430683390c3742845df460d880a2bc2302c4050bc714cc59c45b1880a155c2998b39061227cc2d5c1f500ad16561848a22880b101402e858d17ae14cc59d830913ea163e7c68bb3230a2f32202c05d0b1a2f5c579858d00ba14cc59d8339080a2f322c0cc5f1916331461a4579869244c2299c3490a6515de4268c6c8acf193c2b0c12d0d39155e02e85518daa231a240c1a10901153e0978541a16a04ca02ac4b70342015229ac12b1f6611b202ec05d06920174299c83b031114be6b08bd88a430aec3b88b7905f114464e4827315a5011e023817687cf047c17e40fd91aa129446c40e981fa03a202ec1890bda0174335858903fa0f9a282c4d70a0a11a423383970771141626b844b1e820ee41cc846e889f14ec31f8539077211a21f6cbbf09462ec21f4c8c1094622fa1f3c581083215fc31c83e880bb0fb427d83e700ba015c0fd8579164a113c0d8405d8b1201741f3850503f606c2282c05707cf0f9c4a943ed831217b425883ec890f173487e43ed8b12121c0fe850486c70d8c1f645058b02106476844eb987611a2243c589022207f4243442d8b12123a1f3c18907ce10b2247c5cd08623dd2217c68d0c210fb61ce83ec87cf07e42c483e70b6510b60c485890bda07e43358fb5083215fc2c083e98c563f520b9c0ef02e50f9e2f68418831319bc002866f0282062408383e6831319bc0a083e7031216440fc866f00ae123a1f3c66f000a19bc0a083e7031219bc0fc866b058e16241f4864b057601b421682f887cf10bc25f83e6885f22840c443e7885e06242c8864f17b619bc0a081f9178a1624272866b0d3a0ccc1f383ac864f218c4d941898cde00140c483270cde0504266c4b1019503a607480248313062421744bf86920a6c7e04189977e19bc0c4814089030d240fe815f06b9111e2ea84188313111c56d81890cde20bc3518bcb08fb11042768258888f2efc335866f02822ce40fc8bcb09da364c57884471efd040633581f9058e192c036810082bf19ac137827102bd0b1e1638a3083130624143832683133e743544017887a19442a785350a66120423e801703123dec7f7449b8a5223da1f3c5d502bd0c9e3378141085e07e45f1867107ce2f545f08327177e1a44658442f8cde0012216c9dd10c6284c3c08a2c87cf19bc2c48141000a19ac29b81f90bde15fa193c6710cea139456542ed887a4072036c1d700d90b2e15d8f990936304a147c8af060e225a059c0b30df20c9c0cf8293028200142168591164e034406d8bc50cea02646b18c7c81b72c9c15e8c13039e075c32586870187030c0708a00816710bc2b3842f01661f4419380db120e12fa06dc42f01661f441938293033e133427580db198e193c3438677093e14140e386f508920a3c0c58d9b07160e641cb80e320fe0b2c17683ea851f27c44f49165051e01dc1f3858f1a9e17541dd83eb0716205c34684668a0b193c33b849f0a96151c1c5861f0c42141418289f10dea27bc22484e3098e119c0c583bb0c0a27a2282c49f136a3cdc38a82d489d7066c07784d91f1e05c466d90ff025d1336217864f052619dc24f84cd09d33f4c270c30512e913360d08fab06c20a04199860300a61a72217c19f16c20a4a029c4df00a510762278a00863b18345cc40b3833e02cc543830513f2290c46640b3864e067c14980b3085e12fc27085d9051e1744121428f899a13a2059c64f033e0a4c20e84e1016619dc24f828f060a3f4c37a887f09ae366c22482a108ce038c6e0839707e10a3e1478a7f0bfa140c6cb40b38526067c20e84e10b5613ac18289e913e21094059858f0baa0c72275c28f09d329dc0598a7e89c31384182842310fd13867d582a1112d133618289e9016627c220ed18f083910be32786870c960af452183c5164e070c0ec81d101c203d421786771fd6030c5008fb9119110be59380e1078a0af432586871f56096c3618c470d1d107615e8b2701822b7a1f5c71d15050c9e0cf82930d0e2a041938141000a0c1433a89f30c960af46098b270132075c06880e11762116c123843b14022efa193ca8117c6193c149819f0d0e0c144f988c70c960af459383c503ae073c04c80d101c22ec433b8b2919022efc69a80c3066628048098bde852703240cf86870c960af41498b390cf63e3459383c5115e2cc406880f101c2070c0e78b291666030c6618a0116750a4e1838292863b27d455889f68527067c540867d14c20a4c7c680c885272a1c327868714f219dc18484a3136a225c53d864b057a))) (q (ReplayFast.packedGroup 6 0x380a0bdc3110e3e18a47be86bd1b8e1d9472d8e531eba3972052c17b06221c7c7e886cd0daa02940cc46f1830e0d7a2fcc09306bd01362fc86bd0c520c42025c04b009a0b7a377cddd0756377a03cce131bfe384403c8de08dd7084436bc183024e0b7a09cc02f1cc101f636a86cd0052029403e807b02b604e47018dfd1b5237d236acdd51bb21cb46eb45af9c4e388c2d78e108da7389470a8cdd1c551b366f28e050e5a37ca2fcc8250eca1d6c00040e9872e03a2053c0a71e5e3bbc2fc8f24808346c402046c98c820e22362ca830b162a02358cfab14e212ec0c181ad0b611a8e402865b0bb5010662d84ed00810bae57b8a8705d62f4232ad0a1178918ee5e18bb509422f622dacbc321422f62298c1231a3911ce29885e10b7a11cc2b144b5896a2d6226acb6309462d5225ac4a316cd01fe077807e87bb338c4ee890e879719443298b6885ff194c17f43bf87ba0f8c73742ff894a19da13fc2ff04fe2a1217fc94d04fe19bc17f8a6d096a062456285310bc216d4685821f066624d452b42ff929a00ac31d8d2284ff0c1c13f8b3c85eb151430f845c84ff0c1c26a83bf129a09fc17f86550166134c32585cd08620d3434783cb05ea26ca32ac27f129a16e615e85ad964e030606086c284ff253413f80ed05fe12c48c780d885ff2534015865504fe0efc17f86d289ab00ac4a6827f077e1ac433785b909aa02ca1f5c7d307d513562e8864b086213540588f75053216b4853463b838616fe1e2841285ff135c17f45b98c763e3c6c28655116e373c45943d9895a11240c543bf860e0efc13f86b30b7e00ac33786a303120f645978c9316e6178c5c243d996b216e41ec8fe48d670c1c38046a3896a22cc64988b0877f0c1c351866f0fe21acc362827f0d46127c18289d501ea2c2c1c583bf103d1b1618386a304fe3e3c37746b3860e1ac64a6827f0d4619bc3f8849f005619bc07a848b16160e2c6ac84b484ff0c1c13f463b833a1b1226ac63b09a918364f684a313d50efe4a28b35165e0efc85c44e7894619da26ac64b0b9e122c0e982a3016203c4548427f84fe195401583410ced0f0e1e184e684ff1c0431186550056183203fc19d09aa05dc03f889304fe12dc6ad85728d4700ac8a940e981d20b6a1c8c2790721105654c8a9d082a2a5a34fcca11b5632722dccb43077e2d52074c64301d115ee15e85b882bf09b40af417d89b605f22a8c551119d0bbe342857a8067173c01940c785de031a174c44b05d11a4e2e58d568a6714cc56146818916074c150822304e609d410a812306b907de0fb867d852a085233dc295042d18ee31e8a4a8313040431d867b22620d1c2ce81888cf7104c06d8f8d078a070c327802b0cee211439b8d231501183630686768ce30204027465f9a46211231dc0b302030aec33581f905f20bf40808afb04de0e0608c821482030aec33581f905f2218c163806d0202234c4ee83810c5709f42c340b38cde02ca311c0f513462912306c9311e7103a615f80e9012a2492302cee70dca3b722edc5d9151e17fa273c4e716a515ae49285da814f15ac05345ed81de13640b845e78bb20eb22edcb2b003e23b22dfc0f51a4916e62ed8b268b630684365458f83ae33fa0f9c1f31e8108ce61c84a318c502fe09a80bf026507ce11981f286df173c856836e80a301442718c568aaf268458f8d33193914ce2998305160914ce5378309138513c6153848f8436114613c835e885f0c941f5ccb305b503de2b98d0f0e19039607b81d7039e03920f9c1f31af903de60982df01ee2492072c92501ca0b6a17ac01d010d0326241842e805719bc064800501920fac22880170cde00ac17a848f0a6619bc0158bdf12c62e8c2788f8d176513c62788bcc8a6714c42f08d0b232216d2247c3eb002e19bc01582bd01920bd42c4848f19aa163c5eb44518b1215446a281d305462b3217ac0c905ea2f821f5c0c9192a032400b83eb0b1a1552064c0170cde02cc00b866f005603242288f8d1299114600b866f00564444064809908a1149e2e8878e82ff13647c780ef033605dc0bf8170880b12b422484d70b2e0ee400a4247860a225a064c0170cde032405941438c9632f407688530c7a050a0c4c5332261032606480170cde00ac0c48247057a101459380d122220c1c5988b291665091e00b866f00560af445f82471181101653c824714f506260c480171299062622880170cde444401540c98192101400b866f016600ac0c48a43051d032620280170cde02cc0c480c8880b005c33784050a4e036c0154533869a34e42f683fa8a4f149c00b866f00560d1c0644527880a005c33780b322620322202c4050cde005c0158347051d114643f83050a65101620281dd08a224d47348049164d101600b866f080a149c4a98b470055149e337883b0281101620280f10a4e304a299c017112d149e2c4857d075e2492228c017082719bc0154405802e19bc0a0883b02890886228822087933d041b6438d82320c4a07ec41301f90db61dc8a44856f2c042528b02850719ac2f681fd0afd000e0018b6509462d5a110c66d146506262c48105952609f47fb405d85460db42e786850c2e1cec48b401780ba005c20285570a66041435440d589a21924077819d096e1b5c2b985271b2a217c0bb405d80ba14cc2ab8405002e163408280d38cbe) (q (ReplayFast.packedGroup 6 0x163c1a782cd057a1b0c59386cb0ebe359c75081390d7a18a418582e703fe3b7203cc1d30b1e0d3c16682e1061618a435e80870271013601a803103961a0a01ac091006a01343588fab03420e94052404d806a1dc416f83c5009a060c0cf404d806206ea01ac3a500622fbc0268091069e0b3401883a506221ab438b820f1f5618ec030822b0be200d4369404d81220d3c16683a506221ab438b871f1fa2083c7d581d3040a075c25e80611ede0d941af8087024a047c13a8f91009a10bc36a8079015217c427e83b700f602bc0568cdd05ce37aa048c0bf00620b341458cc703a202fc04886cb074e0a2c018822d00b10246018828b017e0bcc018828b074e02fc31d81470cd60aec048834f059a095c1168521014e0bf21d3c28b0b510e465248130851702fc1454147817e00c4166828b028e07463b882df078a16c42d4822d018e0dea0a3c147017e0a2c018822d0b5207441bfc84517dd07462f881d085e717c411685a90c7607468188f2e828f02fc1458031045a16a402c81d10d96153405f8031045a16a402c813505ae0ae4325866b099e1b040a382f309023faa179ce291d7a3c64790888b1e210a2e24e868283c313141cf40bf893e00c405f802b12262f0a0e5c3d70c6e0b6c0ddcfed066616d205fc49f00622fbc5e18bb5097610f45ec845b01a21a9c7c88a8505222bd2051c26d08a100c601880a3017e05a416f80f10246019c0c0835d04f2085a0c0c16905be03c45fd4169805619bc1a782cd007e06b428d8fab1fd612f476e903703a605a42b5802103020d74782812305c62c9c4e0860483033b7413a81150c0a0b9c75041698a360d3c16682e11f32181408c827505ed028e01880a30ee202ca063c34f034204943d281171fd63adc7508e291d9a06040638eef03962a2c77382731db9031e1ad826d1e0a06ec76e40bf874a00c205ac5d70bfd02b618586e50e3e37a436f8df8814f0b8413a82f30c09028e018802b0cde0d3c16683a5014606847f584bd00b2075c0e9808702721af4314830b05c215ac01081151d420b9c1728edd04f23c1202cc1a1097a3fac714834f059a02fc05380b5015a045402c8ea104ae39a406340ad869e0b34170809116f239a430240a79dde02b40d0834f059a09040538edd05161c5c68f86ad0eb60c2c74582e7022e3a82053c27904e60e441f5827b122210e405388ac817f068425e8feb069e0d6c13589351e0a3b9c1f58eb704da05a476e40a380620e94051829b03c2086a051ccc7074e04d402480bf026600c41d2802b0cde0d3c1668feb014639a412b8ee71dba1b9417081148147028c1ae83490d95028e120803100560e943378feb1c52063c738837f07360f6c051437f9fd639c4714837f1e221ae483c87a10d6a3c941ed8432874f00c424f802b1aa50e9633785a3031216a21cacea1018f3b741738604806300c40634331878a067a018c3950062033614d8faa806300c47f583311a3a00c425e8395019a04cc1d2821b174a1b2a1d2c29b072b00c4467437f9fd612f409cce710eca38a2066c0cd018f1dc41e28031033d0296150858f010e082410985a3069e0b3418886290d7a1ab437987711826190431b83c506f6140469a842f018e09f4052858702f61d9436d813886f712f436540cd806203341078fab1fd60d94198c18d04b72f1c5bf8bdc82bb42d416f40cd8b5200c601880cd07ae18dc16d815d0d0508fe81b86d6827300b409c40cd819a0b7c0c1803102bb3fb4358807d866601f2066c0cd0cc61ccc32586b102ba08fc7f682db0c7a1904136843904e2096a175c2eb17b5096e0c786630b0e0dcc1fa840309ba1a3c12d85d2847f09bc0ae419985b6031c095415d80620d7c19988cd20b623020adc2790f46007413e8330819b00c42d240af9bb637c47018e271c4238bc05480cc80fb25dc460407b9bce37dc70580cd1c1d00c601883d70c6e0b6c3418125170100c6375803100c31ac421c4031806200d61a782cd0b1e0c4431486bd0eca0184884802d006a02243408086806b02bc412820f1cc500c62c480310306083c102818303a60d3c1af82750e6618dc16d83651f7a075c0e18f6f0be20b34358856b06221c8438f87270d5a170c3a58fd10cfe1c5c3698b6106ce0d9408b85f1069e1e9427e86d5076e01ec03e815b006a05741f1839517463ee45d3415d86ce0f6c691839482b7386c6f68477074901f670983ab1c2101ee1cd837907b616bc20680a9084e10a42818ed51c5d00c60ad85891ede17c41a782cd0b1e15bc18880870e421c7c35690791fa23df4379803118261dc41e282df057e08fc092811b1fda06141998279064a029436a83b70caa1a8c03b807c80631ab438b871f1fa21d2c2c7856f010e3dbc1a782cd041e08141b2835f024a047c13a8f9105b610bc16086d511a60edc03c86ef06ce00c41f18e1b1c3e0e9c7044031806202a4393867f0e4241e403d815d1c060dfc6fd415b869e012c1cf8379073616247b785f1059a12ec2b78311010e1c7c39386ad1fa219fc37987170332304c3b883c505be1bc44b584fd018a049408d8fed04121b3436a85af014a0ccc32a86a30a0e056c7004199809615bc043839f06f20e6c1ed8f6f0df619e42c4834f0c96083c102836506be024c092811f04ea0dec3e98f990b5e1b5420680a90dde10a476a86a302ba) (ReplayFast.packedGroup 6 0x57659c8b2f0b8a15220adc59d139214dc1b485e91389051e342878e8283171c2f583f2826b053c36141099a463ee465440e98d2a116a06dc54b19860e3c60540cd84d609cc10d40c7995a348c65240a3887e350a020c0a30081030e1e6876a817f30e46898c7a815b10546168a3b1849028e05180510b160c82051c0510b1615da024c90d1e6100a602480290ee214c47cc40298092028c81b8049014600a41088d87018e012429880a2815302cc5f8901317d5028e0148f8b066101260518f9d0091029e5f3901317d9028e02480a3197902965e48baf17aa46745cf40a380520af47c5819e80e70acc5d7405989520f941bb8362809301247d5805906b60e8202ccd35009300a47c580a700b200a4039804901270d247fb4049812618f460982db0092028a039c059014a029c02c863d05b6304c0248a5b010e17e431c8685040201cc1078f850572284c00240938c7a0b6c609804903a6021c15380932261029e0148f8b00b21a1c0cf40a58b52029a02cc0291f1604d402c40a384ae015a02cc0a9053e02b405180e900b1028e0638029014602b402c864b017e012416b81cf014a15a42ba821a817f08742b88214815b0a6c02c40a38052028c05f836481470a7c05181091826070c0598bf117d63ee45f240a3805219a406680db05b6304c02480a30186007c0dc80ad0b06181c24140db805219a406d80bf89f602fa06dc57d0c820d941b0860718b10336014866901b6050406682db0092030c0dc81b30931033606d80cc8187192c16b80c2828303346094135964200a2084c2bd033d036e01480db033d03a62d1848e819b16a42be40c7964e067a05fc0bf05b6190c31b8492817f045c0928494815b19a44ee85868153443c0cf40a782820ae2052c9c7083a009202cc0b3119d00a6052805900520b7c0d68fbe814b03b4014409981f603a204bc4e5118901f65f88ba9084a2f7203dc4d909b60e6a02cc029033603b40544029813200a2026d06f206100fe26b84088063084c1038da0805300a4018804d0ee20cc2018c02900b2074c84182110a3606b401f8031009a3eac06684bd1fd601ec219839b00fa0dcc2b58367025a13e47768f231e1e3b6c7968f170bf6156420781490b2501f67d58433009a01f40028f251e220efc6a98ba880f7084406681ad1f5600fc21c809108060e7c1af853d00f502461e6856a80fb14dc1af807b84ea09f41fe40678b964172030cbc109da2f32014c05900ce00a415386f08053016403386f100ce1dc41e280291692067a014c067078a1dc40cf80670306019c16f811b024a016410482a10b1e021c609826b0ee224943208031059a01847b786b106c20edc13e866f069e1f841fe839b077613f455f812d1a7a00a40bd80a505ce37ba033c0590062019c69c85c70b1e15ac2f591130fc210d2033c05900ce123c14d805880cf0164102820f1f56019c2d184bd1fd60d940c6807d05ae045c89680b304b501e62e481aa80cf01641078f6f1f560d7c199805b825a39e434e405980f6016401885c70d0a0d3c04880ad01e201e43b880bf18260f145a480670d960d8431b8641057e10bc25e851103562cac17780870aa20de409f805a80f3016404880ad01c203c401885c7020a17ac03c40918062192c02c809b0122304c16f82c1057e03c45958097034217ac3f084dc812f171c1b2860704d604e2048c0a70c96026c04b81a1198201f402480e1018e169c2e385e901220da2063c5c7054a181c03c40a78b8e029c60982df0306190409283650c0e09ac26040a78d62192c04d85c7012e031c09287330c66029a048c0910c25031e325809b0b8e0b6c32080a78bd60fcc260809104d6184a04bc5c706ca02a44a086070092038403cce690271016602c877100620d3c16682df078a03c403c80970282031c1bd82ef1a6a0e6c044813f085e016a04bc5a900f3016416f80970305016602c803118c20d1c49a4059821201e4053814100b104261b2814702661fd403c80a70062063c09a804902820a5c0f081df0a7e1dd42e48cc708663fac0848da71d79051e03c80a7198e12f209cc2290981029e34183d70c6e0b6c04bc125074101e62d4864b1ec60e8403c80310b4a14dc1af812505b6056c13a85cb03b242bc24283cd124901e6018826b0b5201e4092849c80f30b6c136864104e20ff44e685a480cf025c0b5816d078100c60188079014e019c066c1ad206e3eac1af827d07f5029e03c80a70ee2304c1e2863707ae067a05fcc13015a0f1431b83d7059a031c2a8883b04f202be13e841880b73aec75a8e6d00b63872053c03100f202b427880a6815b0b6c31b83d70152068425e807c815306641b040a7806220ec0188079014e049434181a1022e012406882cd020a09d47f5834f04ae0e5401588f911be331447340a7a20e00c2052ce051c16379c706847b1c1d02461f7843480cf0b7c01e812314ba019a03cc0790062168452e818d1a723fac2c48d5304b501f67cc839080f301e47d5807d06bd01e6018826f107500d61db8388806300d4026803100f2024416f812306ca06045f74091806200d4026807902d22fba03dd03702b901e601a80790422084c6a34079806a057481b8034809b08fc3758d8c806b00d40668090806b00d4048804d05360872026c0310c76013425e8091006a08b403c819f03a6))))) (q (q (q (ReplayFast.packedGroup 6 0xbe457d826f01c9000e00882bb1f3a16b4008806d000617c4054849f0576192c02d866d1632015c088801304de07c428b8025000e1e0202dc0290022005c054800300b603640e1865e813b2edc2518bc480b712d411980bf00b6128c62f40918cbe0fb2009c2bb01c203b416e40038c96004415d801701521a1400183c5164e073c0eb81c300523e742bd853d0a121f5c10f81cb0302004c11980db0155004e799809112de06644d08013130d0246661907b131e13b44c240038d0a004415d864b00da03640e7814701c2000c11485088007051c07080d90386004403680a9093e005c01480030122050c346809d084205ea04ec09d030312d42a58cc316960e3c5ad417b89fe147a0a1c0030386127c00b866f045207d43ba81ab09fe0eec0a184210a4a168c73a41479f3200420a1c09d096a13541e18cc3098e13b45b4409d828608cc05f809c8287330c04e80db187d02763018f3f06a2264439489868007193c04e80031e860ce480980510d3903ee3378fea81db0434163851b026103961c082fc81b31dc400840bf85a217748bd893c8157330c61f40a98022029600b8d5280b7016c8bd893705a225e204ec2b70946129c586409b8b92051a04ccbef0bc22faa047c4d1196a13ac36e407b88d22bfc31a8a1c80d310c47b38ea5082d017e25c8c00808306f42a5402d80ca0852008c02d0022050c020404b811621ea020c041057a32f401640418082004401680ed09760362020c0410156004401680e5003a3614076819d0122022c40a4041805a463c04d4011805a463c01680e5005200b40208011013901060258041005a017c04d81df00520d343f0827f011e439465e405f813600a405f81df009601043f0809b0b12017c0e181ac80bf214c016405ba0d641ca020c09b00b600a41db8f8b0081016e016805b00520d34034805f0132192c03d409980d200b404c8cbc80f701ec1cd80fb091623ca04cc6430d9101a60258387037201a4016837909860eec02d802903be0d3402680a9017e3f943ef8efc80b7067c025853d00d200a47c5871b00b501a62cf90748097012c0dc8f6f1f160eda025c029069a00b4052817b00be01a4025407988be354422c404b82f6029401681b900963dbc2f8404b8302012c04c839f06fa01e20c0c60f01ca14f4062c0c5018505ee052802d02f606e4164863121c105ee016802901ca0f3413f80210be209ec0dd81810b3e198c0bd418180520d3431381810b0906ee26d83f901da21ea0c0c63d06aa0b641088c128023004487040a583720294016858f197a190c3208a7507360e244b2416d8a9608920a0c03b145504d629e8140814b00b465e863703721ccc01681b901da32dc0dc84b3093e00b46c2885301da03941bc84c3003a08440458a25031a0294096850c822708ec061410b9746258c8638830805b00b42bd82bd004204d205fcbdf17c62a046d58b3881532ecc5db8b311b5629e2020c16d015100b602081d30372060c0208a4b0c6e06e4870810b005a17c40e981bb00520602016c041005a122c52581d30372167c82083c7024e02fc111410b8b1e0104016856b1496190411880c2805b01040e981b9030600a402081d31626122c0688a4b0c6e06e487081bb0b1e042c7b7871b069a127c093811b022600b41b3856a822712cc1db402d8be210cc0268ec91c323c0c77f8e9d005a0c74089847908b506ee25d81828217163c02081d30b9608c4133408f8b4600142cc40418082023c0dc84bb1801023e020808f012200a40dd80ab0976060c34181c30b1207645ef8be115e225840858be283b31c6c0d6cd23014d02ae01481d8811f01042c781ad0376084c25d873300522ce4326863700522b7434e869b03fe137c2ea820301561a7c2ab85e3011d080e31b82db01c212ec101868d0272087c79e8af0842706ec01481ad15ba084c112cb23194a2e2c1688c9e842707fc1838b8920262e120ffcac520262b220f0cd230a961f7c5da41d984fe07243138cfd03b106b60dd81ad008200a40dc84af03061a0c39981c30b12193438d85470d3a14ac03041bd99e608b20ddc1ad208206e20d6c029008212ec04e4041805206e402085a121c2361c326871b0ac1010601481b9008206b482081bb008206e401481ad208217c41a6871b009a06f40e180a71212348a0dec6af0c960b7c60981851d92190c31b81bd079e0bac770858910e506ee56e8bdf1a162f820d6c041037200a47b785f1030312cc1a684f90e3604b40268f0682f714e47c2914e817f09b410c409b9ede06e2020c0410123024416f8c1301e219040e54041837201047c581df0136070c0dc8c01208200a405f409b8372060c020c1b90966077c0dd80290c96026c0208f6f038602fe05f812d15023ec459c40bf82f618640d6404183be06e432581bb013612cc24f82df01a201047b780ad8b02404c05f404189f200a41a6839b1ede02b402081e11d8d02b60c080ac83c313e42a180411df502b62a28149202602b46988ba28137137404d41df80521c6a0ecc27f03922e4442b8ad08123075c0e7809100f214f459541d1961e276c4c541cb812201e20ddc0f505b618dc7d381b9805202720d6c69d02f614ac0284199987e25e47998b5a8303187c295845b015905ee2a380410d3a3e5432c8657155505b61498b4106762a220b4c6850449) (q (ReplayFast.packedGroup 6 0x27cc5df8305026a2a02033c0bb0cea007405f80bb007a043c2528067016604d45cd4067827202ec08784a5025a0a8405f803d003a02cc0fc8215100e04d40338bc5177635546b0410f825a0a8409c801d0c9e02fc05d803d17b602cc0fc8215021e201c199813500ce32c42974139825a19bc05f85a30542087410b88070d4904b609c80bf003a02ec01e8161094a05ac4ab812d038e330c5d1416b817605842528139017e00f400e816b025b02cc56d81b9038e151c30f813510522eec096825915d505ae05f8161027219bc2d1808d02d6259c1f0896282d7071c0ec8cc31061058600e8b9f003a02fc09c882d007a257c0e390c7043e02cc6668bc9026a2bbc23e8bbc827302fc05d801d00061bd408380b2817f02fc0b58807054e061c7fb40bf817e02ec0b084a5027200f400e8fa9037304d44ad4161803a257c09cc01d0176127c01e80bf054e071c6c885470716188416a80d116160d7c1998566817f02fc327800322620ccc4e889ee817f007400189f08177354c02ac017003a015405940438b8e010a04ec5c713ea010e2ce831e807b00f4021809d002e155204ec00313e5010e01e801d0cde32046a9403d808600f400b80b2807b00f4182801d1aa619bc7f5810712e900f60218003100200f2021c01d0cde010c640809c8087007402a803d017e00743378feb093e015409c81db226604444dd80bb02d625044038043026102ee33780bb038e152c6618719034d04e600e866f09c102fe00e809d9aa6015615385890056171c4b9403d803a000c3378fd31aa5007601e81a103ae04e401e81d7002e050c00e88e32192236a00ec03d03ae1dc404e80550342402c0a180170cde16a41cd80bf027e3b2c6ac8d5306c20b3c1bf81b906660c6c2e581610039027601e81d703be050c04e81ff11c61f9c46d80d7165107fe0eb803d03be02740498143002e02fe09f864f1b2202fa0efc1a1027312dc2a78111027102760eb8771007a01560a180170211014e2ea80c4807b075c69c803d00aa068400b864f1a6a0ccc33b849f013a3eac7cf828100a6180a084c60d1aa500f60d087710cda12c40848b5f1f5600f41038055058e03fa0edc2a70b3a303a0ecc1c700ee39920ebc0b3053e3eaa010c0210441050629d8140818714f406141d38896165a0e7c1db0b51072e2c68c90819b0334376414f854a0dba00ec13f0a89003e3498019003a003c320814f15bd003e1e8800e837b2a4c2f4888c837728141c78a1483732ba42518aea836303bc0ce84b70ae6343c40a404781d6011a0d6c5d5155105760c081ad061227dc4fc815d06a232c20d6cb33167a11cc59d41999e720c2437a419389a234320c4c1f10325060632986510b2a0f2a0bdc66f112905b608884b1026105762ec85fe82b303bc0cd8c85028d03e626c801901f221ea0a3c4d910ed015621b8054828706840888109096215020a0c2c5051904e627f8226826b1124256866d02224652089c1270281043e567821482173d546254109834212c4088812e82030d1411e8ac705ed03c650c8a0d1d022842074c89d11110396123887e81c30d04184860c81b73e1c0d540d98d0a1792025c87b008a012a066c0030c961c22063c4ad1615031629b8d268183043c8b340bf90d2139c43540ad91ae373c47440a7888a0e4a036c38f1b1d01a67a08a4480230d2c4de4003800604040084003800600440a38d7f00da039400140138bba45ea001c0030026192c03485230022000c7cc82bd018101a600180110696000c0088f99126a07d417b81190b460332001c0a7002216ac06d80c50022296c0018013028e034406c81d700d23fac05680bf021501a62e68068817f03a405f40c58052000c06280d9038608940028109018d0316009801114b6051c07080f1045203142b5410b907a210c662884e817f307c6148aa7186502b65848b0f198a2c72009c013014f3e7400840138b72004a04cc11905ed004e00885ab002202647cb80d90386004404c91030026051c06d8a71005213e415d86670be2034424f812502360bf417d8201066602fc096804d014e02b477a852d06ae057205fc4f90be204b40268ebe8133000c0098841013202fa076d03318d5004e0a3801101b2004c33382b101cb199c15d82fd02363e5a009c64b00220aec34280290006296c06d80d9038603940e781470b8e06c409a838503ae038411486450c9a004c07681388027070c072821f1d26162400940ed8baa02fa009c01317c90396002816d181a330c11240db81ea051a05fcbc704a62f4a054c5490c3e14ac22e8c40800305645ff800081231524679852b1951001e4d78d591349000e0018a5b0021000e00180070b3a0624008866b03f22b4a036c2050ee101a6269808700d1001e00886d1002216ac0088017000e03640e180910151018617e81190431001e030801101b2001c2bd853d0225001e0eb81cf1f3203840034061802216ac36880d903ae000c0a380e100c217ac2e3823b0271018601480d900da175400881c3002e0182055c3330d350186327866f0cee0fb41a18cc300c101b60088f9d028e038406c864f03ae070c00185c7002e04e410f867700260fb202dc11f05ed004e2a3852b0215001e11480c50049000e00886d10022000c0c4868503f219ac3258537066e0aec00388d30f0217bc2c340078576) (ReplayFast.packedGroup 6 0x43c084815d09ae0f641b58a671a1a0e5c1cc857112463b42084c161002e000c084416182c23e3c0ae416182ba000c00b801d038604d40bd8b1681c30384052415d82c2077c0b08003002e057411dc07f0289057600b800302b907ce0fc82330c9219ac163806504760b0c0f983dc847703bc15a8121025244b400d85ec846718f443190948303000c00b8180846318f43178854830303840c08676845b07e4116416182c20a84583422d8cd608920b0c003002e05840a242298ba208962f780c48447000c00b801d038608860708b1682c3000c0b081c103ca084e25b81d309ae07e4335844f03ff07fc103c27d205d080e0fc912d0266019449141ff83f2425442882c506d9079600b815c8383000c00b817f09a212dc00e81d5039a070c00b81bb9e82344423341618cde168c0b081bb096e13fc8804083810603cc1cc804e806b0e5c1e680348377000c0c3c1990302005c33b41618cde168c0018649002e00740e181bb09a236540e081610612061a0e0c4d10bed06ee00b817f833200740a5c1c3162d04e6001801d0386005c09c85470a9614ac0dd838f212d03a6319855b0381027626d809c81bf136c040840a813b039406f80e8805700a4015814b0b1a02cc04e830522e2225a0a5c14b0056066c4a080b2829700ac143802b029605fc1108d52829700ac0a580b309b6173431680ef03363e3c8b8817119b614d20a5c02b050e00ac0cd81e481bf052c06f817083cb02cc52e820683bf0a847df41d98c62294a074c7e119d608f401240e581d61eca05fc1df13f900ae05f81d9017e03a4015858d0b2219bc0f285331392104c11b80e501d2162405f85910cde0794015858d0a6617a424389c9043e289c18381fe817f00a410180e90b1a02fc18280b3013b00ac04e887e817f03a42c8802b069e163405f867514f226d43558a7c81d3084c00180e9051d084e07486b301d21c4a033c0671a8503a6074820381ca084c20940e98446354c11280290406129c07442258006354c110822381ca354c35b80b2844319bc274421390ca02ca103c0e91aa6129c101c899060a220a100c1c7049507fe07283db123e20144da8a7d0f2629fc3ca81c70496193c0c884e313a21a64287833d048907a634283bc83cf10c4482848683bf08f48b541d78bd610aa0d6cc49035a3532072c0e503ae0766001828e83af00a407241bd850206ba072c1bd060a039453b41bd93d20396072830911fa0396072858d037a0c14530801d01660c140158589020a07740218a82837b2754072858d0056007433781bd013a20020dec589112206f40ee41b98e162d32072ca27003a070c07281b9060a348c54241b9803a070c07281879a4627da072c01d038603941828b170a96151c24f838b071e188416a80d1030e29e45858f36830f145453c40e58372061c07241b9803a070c2a3852b13e9061e02180b2817f1f8c401880b0086203a01ecb2911b5007605f801d061200f44f9416b83e216ca00ec01d167200f605f803c8273060409c8309140a28242ee82511f6d04e63d687ab13ae2d145a58b4f0bba3ee434c85fd0bfe071c27984f5113500f600e803d0c11019e1678546807b00f43b88067007a005c00e813902bb06646a941398272019c01e801d0612005c084836b14ce0e8c26f887f1f3e0ccc19c8ae310c20b0c0f381f90752273a09cc067007a005c00e8d53033200f400e813914ce137c7cf833310c2254c1b583a303ce0ea40fc8b3a82730074033803d021f005c084c17b1aa5036e227859d0b06027c047406780ce02fe3b8803c80cf00744a9803d017e019c00e80db021226f402c8333021e0c244f6872913dd043e59987291669042600b84d10c92064c6a9864f02ba365409c830913ee27d423989ec81b700f405f801d00b2058418481b8817f00f4033801d002e02fc337894b192607a205fc03d003a005c6a9849f01c204444c084970177137c0b54067803a254c01e80bb09a2036c033801d021202fc18480171aa6127c16189f51b1e0e2c233846f0c7e112c0c483b88213192416186850cd614dc0fc89bd00b21914199844b1f6e175481740bf802e04e205dc01d12a600f400b801d1aa6036c03382c301760c2408780171aa6127c161810915c60ccc7cf84df10e902ee01e8017003a354c05d810f017d036e00e8953007a005c6a9849f030e0c2406d81d70cd614dc0fc805913960ce47db85d50b0e023c22583b083af036c01e81870612134468681b9939627bc3fd847d13d9061e01e80db003a058402cc05906d5058640f8ad9166611f459a4139967627540f5879681b704e401e801d0b96005c6a9849f028a2604321864101b6312a09cc1390612007401e80171aa6127c0b086430c1a272c19a911882d73e7c0fa869082c3005c4c0814581c2354a09cc01d007a005c09c894b071e16dc2a54139803a00f400b80bb017e354c24f80cb068102fe05f894900da253a087c1f90b66038205fc10f038e02fc096cc830a8d043e4ec806d13c102fe06b81cb16b502ee00b80bb06121fea05dc8210ff21fb41c78d9080cf0b0c49c826f1b81015629b890e807b007401e85bf028900f600e80031299007601e88c7007a22f401e801d00aa019c00b86bf05fe22fc09a88c080cf007401e88c480ab00f42df80e4807b015400e8067007a000c6a98bd5094a))) (q (ReplayFast.packedGroup 6 0x265c3cc87288143014432482a9014102fe07782e907320d2c05f40a1803a01440a58187089a190c31a800301de1364050857301f207c41f387248333190c31f863503f2081c84a40f99f5e03e47a04187838603bc6888db6829705e40a5817b82b23d020bcc0ef00ca0e64338414b9f1e05e40a58165000603bc6db838b00f505e60b28f8f000604fc0994165897229d4282815983e235f413a8850826713e448685a31d9e04c60e389fa81db2e540768b2c8203085413a812105ed01ee6c88d8f148d01460778f8f09b20074080807b025e12e473e8a7520820e2c21d915d026e363c4c88051099104be4aa8997133e262c39483330672250c85f82c3210904067c781c3020224342a3854b0c3214ac1c588eb01ca2faa080c003037239f2072c6432242425203dc0ef09b2000c00e807b093e11bc1c580e5220604c2072c01d1fb23e3c27c8003121a0404072407b9f1e000c00e812f2206243403d8a3f13ce28a42868353214101ee88181c7198601ec5f541319b1e364403d8a46825f3f647c7800309f224340808a4d147e3e9450541019f1e36440e3838b1d9e05ec2d140e5949a279c142807d0c0502ee0fc912c809736444fb401d809600a400e804b017603840a1818681c3089c0bf84fe8127041c04940bb809612fc00e40ad89a2024e0d08886803b039405d80e10126077400e80170cde02947e98673020202b41698d230a96151c22b85290c3e237446c85c903590386049817f017603940ee801d002e029433986f501c221bc252886a81c3071c07080d10259043e0e3812c81cb012c05280e50176012c052849f025e0d14866909d021e0bdc0f8851b0a0a0072097c09302fe02ec0528131025e1bd2098c92d105a263449d847d130504be24f8017038e152c0969141071603440e5846b08de18d434686e70a5e07e4112410fa13a04cc0b2813081fb269c4ce8e81131103ee08f81f505ed02ee02582870176012c0cd8093002e19bc052849f01f603f4088812f01a23f4c080c12d0ada071c253886881f7066c0778c77028d02ee02582870176012c05280e5820e03ea05dc0930096331c00b90ff02b2141400fc01f0019015e0458146801b03bc174819b01ca13640b8800d03e20554666810100c5012e02580930176015c00181788177254c025810f0962133405d887482d70b140b5410f8096043c0bfc17f02da101416281fb0b6505fe02c81348097012c001817f030f0fa4052417f8da2012a070c6770a96127c1c58c08809703844a9817f0096061c058c649096e074c19380b0830f061c0bf804b002e167487f809882ff254c025866f03ca12dc28281f10426168c0a281c302fe012c25b830913f208f40c588510666060680989f4828b085c0b981450e4505fe3638fb9167505ce10b8219023206ea08ec1f90cd60ba46db863f0239052e07782e90cd607e42ce809f145a0b1c29d8172827f03bc174866b02f607e41cc82c7001a248c84a82750281012e00b804b02963e74001801d038604fa0a5c0e10097024c02584b709a2052c001870f01ea2394237414b8096024c0d8801d022f134425b81b9196a11bc22583b90366044e1898117110d012e368804b030e066400b814b012600744a9807b89b203bc2ce81f90432044c03d417b83f219ac475863f0896047610388508097024c00b818702fe012c4a984d90cd607e4163811d042a05ec0c0819d008e047c0ddc26f05ed067626c80ef0cd627741ce831904e2161a0c0c1451975047626c80ef0076044c0bb8cbb023a3d220bdc8eb028b09bc428404b802e024c0bf84d901de19ac324866f03ba07e4163804b0466018c4de912f0a6e0ccc39e809f08960ec455081ce821307d410c40938126005c3b88b210c9604240bd8181028a070c0ce418189a6059a0bdc01701261dc40a281c3000604fe09f854a828b042431180928273182c20340558d0a0152084c0170126000c7cc80f50c9e2c84084409983a6135c33580988127057404940d383e2073410b40af9f6604c204cc44f209e07ec282409392a602640fc809301a6218405785b281a707940dd81e50132005c0a282130382088a04cc95302f6026425881110cda024c06985cf054618441e9861701ab0fdc43a891504fa144c3178ae281a705ec04c84b110ea137c363907b01a502664a9817b0272026406a8180813305ec049813905460f4c00b801d038608840bd809302720a8c1e9801d03aa07342e7861104fa0a740fa809900d104e60bd81390377005c11d413992a604e400b8145037608fe0ea80828377024c0bd84b703a6134c1e481f1039a08640dd823d87161b1c83f80d28377062c1c6846e827300740e681d5027200740e1817b002e12dc26881ba82c305846a542318c7a18bc72f421183ea19ea0bdc17b0149064e0fa89e482f7079409a817a82db135c686408380ca020a0aec297160d024e0ae8b21012505760ae816d01261dc40e18f9901ea005c1658193033b197c6a941938d0a12ac1b4410981fa19da049c10902ba024c4a9416d8cde04242d3415d821219bc2d4410982ba042411e82a30b3a173c33784b1004205b40c980ff003a098c13b81e682db12c40ce823116be082c2d940ff8b9e000c0ea8205042216cc0b6823101fd08f633785a3021213340ae41098212041c0ae416183ea09d443041098006) (q (ReplayFast.packedGroup 6 0x2400e803109ae0ba400a806300ee024425c87230a0a02fe0e68158812317c400285a303923744293404989f2012203bc00900620ba4041839900ee248c25c8505010f073411a408385d2135c6db8643089a0fc404182350a1501de00e80090062135c174801500c6168c0028003071613e44868e8d0a96363c1698a4680c7192433581f9058e0fc4041805113ba08cc48740318062021400e8491086600142d18062808b363c5f540318012003433581f9008a031c1638077006202fc028801d121a1924235846d0d1a1a2c04883dd010e162422340bf83aa01940fb4091893e2fbc121885d172e412464d4031803a031c006866b03f20b1c004864907161c2c02081c301220194403839d13ba3d0485d837719c6161c01880bb84ee0982048c003043208542c482811ab230444fb900d082232b203bc01d018e003433581f9008a00242e580c50baa01dc0288087921a11ac24f86990cb2210c62e904916dd01de0fc866b008a00242e580c50baa14dc00e80c7121a0e2c03b839d06ee284c2c48cd30a8901de0fc81d500ca19f2023c5890386348c09689f6807f03cc324839708c6248c1d980ba803f070c2c480a0801301dc0068003003a007c0b680dd2206173427c809101a203cc07c80bf001200fc1c58397008e162407385cd01e600fc1cb83b903e2000c881838b008e162416180ed0c66018201fc087007d03b61618397077207c411c40bf921a03dc01382d5034e187447d86988123007406e910300ee003400f816d121a13e42e684d7000603e41ea80ed001202fc0488c090802127c52a40918d0e440c2e684d70c92000c1c583990122011c7a081c30b1207c410c8217210604e205fc90d07aa36dc391838b093e024428686e3017e28d2076c2e9121a135c07680f702ca33cc1c58c092246127c038850d049e0d5c5a040f981ba07a403b40f782ca071c01340cf82a2033a06ec077003a003400f816d00060374068849101df001405081c30266267c4d8898b1d0226aa06ec01d001a01dc00f816d0006037425c90b318121c8c28285890716152c0e1815881bb13e448680050b46011c746838b1812127c04f8cc310b6325c8248b90813f00140e182d302662462045c9f7038e03f44d6407b800a011a00fc003008a007c2ce809f011601ec1748db706ea28b200fc66b03f20b1c02280c70006192400f80d101e6037434382c3137a44bc1ee909d02323d0413781b7042903760b28027038e069c57c401f818e19ac0fc82c7008a243417480dd137a03bc1cc801f13ba162451640ef808a047206ec2e90006135c324819902ca009c0b48db7038e0e2c02040c789724102025c16b06d60ebc1dc40079ab2012c00340b7800a020203bc49100ed0286661812d148d01de006801d000604d403b408181022faa045c0e301e6000c022859d13ba28b401181e300f5021622484ad0216031a03bcbdd16822f1c4fd8ba9106e25a48508077038e0d4412740818dd2330a03dc1f902be085a031c4f9121a01f4794405788da027c2c48b1501c901462258198808f01ec6c789aa808b12b40654027947e279c514903313a5007e199838b0a8a186434e400d801a077c006801f01de1364324808502ea174434781d90462218c36c401f801a007c0e681d51e8203bc26c8a750386192400e8027008a173c151897309b2142c1c585890a95011621985a3000a059c0e485f1006f01f4795402781de13640ea81cd0a160e747a08b870c9230bc119825f10f5007e7ec800d1f1e1364324801d09f2243400f80270b9e0a8c13184d90c92365407782b504e60402013c5a3000a059c0e485f11e61007e7c7890d09f203bc26c86490cd607e40f982c706e20854140868f04aa097443d817705860ca40c6833306b22d02006c003008e051c013800d003e3eba006c0ef004e0ba402381470102248c00e82e1069e0c3c390878722e23f647c7815709f2243400680b7021a02ec2d180051d9e00dc7464027808e051c013804500ad009e02384d901de066c0b88147003a0b841a7830f0e421e1c8b88fd91f1e055c229808b1a1e009c4758a0f09f2243456d85a3000a3b3c74682d301b9011e028801d008e028407c858921663e3c48680f700c503e62c490b317b903de0e180ef05d216248598f8f1326131c1dd80e711d615cc04f849f000a173417840e78386000c1c58375169a28b40da876b0121028602380510b1242cc00e80031f1e05e40a5890d00c602845ee817b01de3e3c65d8db7093e0e2c28680bf0183071c2a4852b17d502fe4f38a2906a61ca2050cf8f027d018e2c490b317a5011e02885892166007400180ef1f1e018c02381c3121a264c0508643017e2e0c62e8c750e5213241998339026e0cac58e40bf80060284226801d0b1242cc7c7890d01de13640608137099228d45bd8c5321420ccc1a88519043e0802050c0ef03723082031cf8f025d011e02885892166007402386430c7e1624050806303123d0403281088143011c0ac8f410b12019410e828101de000c050804f00e204c412740a181de118407b404781de3e3c26c8cbb184229d44868bdd093e14340c68177008e022a028c05101de3e3c00e80a10296061c07380bf0ae639f424f8955133e262c84780f8830f070c7c781651a2239f20b2c9551316265c1248942829700740b2896881f3) (ReplayFast.packedGroup 6 0x47c00d81491992002200dc0030736003e000854b1b1e1ffa005c0070006002c0328127007604a409082f704de003c10b8d7f03c605ac25e400f82de003c00d85b2801f2a7c18984bd0cf2211c163841e8017001c005821b0eba35fc25e400b803a001c2c4800b042a070c007859f0033152c6618008801f17d42a5400b8b12001c3ae84bd0cf2167c13880070eba0a04001826f001609ac007868d09820784006808b029202d4004400fa2160b1c137815523660bda006c1e11ab2022a004cba3071e2eca003c009000e02c40048007003a00640fa82a3001a034c10d8065004a01a2006c2a3001e0094522844d0019003e2ce8a71054608540e681d5001e01a200cc01d0012001c0fa8059096e000c00c8025004632d400f81b90431008e25b84d10225007e00f8022804b016425b84d10246221a011c0030b1229c4040401f896e134433580da803329c400184b709a22914237844b03720e7403282190b1216740404007801200740038019047e12dc0e989230a0a021c0b581f1039a29c410985f1039200142d183b51e3e3cbc10c80bf148a018408c80e91d4611dc6354019803a0024003801914e212dc26880050b46009407980231e82007c65a402380460734385888100c1009625b84d108de007e1c58044803312dc268866b099a07e4227807f052a014465a808f0716229c50985870b12152c0e180ba801b12dc2688a4508de112c1f8802d0739001e004801d000e006453884b70a0a07c400680d1000600142d181450386028200cc4b70a0a05ac1094007803a00240038a710049001e00680f301c627740fc866b14e2034400184b70c92006400f8041024604647a482f7208a32d4066838b02e61624003401f896e07e400680f301c6277400c866b0c921a1400f802702323d24047862a804f000c0fc84cd022e085200fc1f90cd60bdc4288119019a085200cc66b04de09c4428808f0b0d003653884b709a211bc1c5800300f62914225863f0c6a34940fc81fe801300242bc800c801f034400f400d801a0024248801d05c20d3c18786290d7a1c7c7be80190542003c01380350be2072400285a301a614140938465024a38c47898ec1005e371a013c2a101a219ac0fc804b0452010409381230232074c101400f8922009c01b849105c215340fc804b086601f40074027892204d448684f9006210cc03e80050b463ca200cc00d003a002400c803f02da03442488026807f0d2401f404183f2000c6de8047042900fe0fc909515ca214431e811b007e062a013c00301dd00660048491003a0064012401f8006085400f821a804b000c05b4019892210cc03e8026801b0074004800d004a0064153834903ea21441ae80fb0e45006600c8ff704ea053a00cc019054e000c33581f903b6167408382c7043601940f189dd004628b2012c0430012124400e82e1069e0c3c31486bd0e3e3df47e887210b820104150804905d208fc02b80050b4617c40e480d31d1e3bdc28280251b8604347188ea302520654760405789ae005411f82e904820b842a6866b03f20b1c1f8802509f224340d181ef1d063fc4761404989220b84219807d006e15340fc8107001d010600e80090922010c03184d7002a010400285a30be2072402440418922135c00a8adb121a01dc0e180410716015a03bc66b03f20b1c174807700ca248c0128489028101de33581f9058e135c00a82e9042a09ac0a08025012a214407283330c3a19640e84043801200740068077008600668998491010a006203bc009001a018c1748083191208fc491807681070024248801d00c6135c00a82e905c20d3c18786290d7a1c7c7be800d0006020c00285a3076a13e44868e8d013e3b3c0448e2d041a146c5678edf04fa36040f640899b861d94779818f1ce5020e26b80150b9208b2031c009092210cc00e807d004e021400285a3121a13e4794402785c20d3c187871f1efa15340fc8135001f243427c8ed91836157c78082751dc9002600480832206003c0318089006a05b400e802680c303cc1dc892303e20182041c009001e018c044803501c603cc00e80910972199c0e9850507e2248c0f882fd023219f201ac16d08ea020c22580348113018c0078009001a0264001801d22060a8c07980d10b9e0224857843504d209dc00f8614813300740068009001e018c04c8491006f17c421980050b46072401b409981c603cc2e5847501320dac5c781aa81330264161893904fa1b3a04cc4910031020e07180f307720fc4491823480c7003c00481f90096020c03182a30b3a285c04c40838012003c07980e313ba012c0fc866b001a018c151859d00a228b45038583142e086c1bb8807188a119a031c009001e012c03180c7003a2fbc4868323178d018e02580318b9608b2007c01d0062440c007800900c60214013c90d17d616f45f7400f801e0ba400480310546003404183991246009c03bc087004a3d0406740278b9e08dc246831703ad003e004803100c60214881800d003a003c5f58019058633545f7400f801200c403180852206003400e82a3001e00641618237065e123484e8db5100e04aa00ccbc7106e2f4c23e8af8801f000c00c81d500ca003c10e81530b12243427c8beb0a56151c01382d31cee20dc5e9813d15f1018e15185cf0cd607e42ce82c7042e0fc417489728063)))) (q (q (ReplayFast.packedGroup 6 0x745dc80210ba2007c161834b1271008e008800905860004538800700060074011802706962b8a013c9fb1772009c016842d0be900b60608968804f27ec5e38beb108210f4016402380220004538801d000a008c5f840218bea00c2008c0110011007e5f8800f84862fba004c009004e0a8c2e78001003e29c400e800f0b12185c1e986110baa0084336811109620352010cb4115f239e472c400f804e007c004800114e2001c00e8035004217d400740218962008415185cf14e2079c1e9827701fe098a007c001003a001c00f801b14e2000c0074035803a001c0008009003e009c00d8a710b9e2d0457c8beb1cf20ce40368ba91a42079a018c005001d009e00f800114e200745a08af917d60b445f840258bba1a6a007cd8f001e291a00fc009003e173c151859d18e1007e33581f90002133453880070006007400d801f0b122be45a089fb178e0ce41578659087a1a6c24d8624803f007400380010012006c53881f9099a19ac0018b4113f62be45e38bf106721964007869b0bea17542ec85d1018a2fba007c54b05a60bd2004c00114e2000c00e89fb003a001c0008009001e006c5388af917d62f4c15786570145006e5388bb8801f29c400189fb02b62d0457c896917de0ce400d4009800229c4001801d13f600740008a71000602dc00e800114e213345e3801d000200245388af9003a001c0008a71099a19640fc866b168225a419c801b17de14dc00785891a4215fa007c1c7001e17242fa8d9080370abc0df400f98a245ec0298bee801329c45f840018002041c00e80070012440c0008bb91fd60b841a7830f0e3e3f4400d40098002041c000815d003a0b84000834f061e1c7c7e880070006007c01280271afe3e5c2c4849f0072002401b800f178100265f4852b001227e2013cbdd17d62fc47408bc6804b000c5dc8d7f0b1200940788a14804b2ebc5d9852b004a3a045d54025943625f200fc00700020074170834f061e1c7c7e88f6f1fd62ee400dcbdd178e003e8508cc5087a139432c80b908fd0006000800f003e006c88180070006007401285cf05462d044fd8bdd17d600c42fa8027106e035c840807104d209940e181a705aa424457c82ab046e33548004031803a0004881800f003e2fac5ee800313f62d0400380250546173c00d8031004e20dc06b80a903863ffc84040318a5600745d4806d0b1215240e18210804f0a8c0b040258002440c007801f0036000c00e8beb0a5627ec4b48657038e26640d3819315f1007e08881f90b3a2a7c141401b800e007400091031771003e0009103001d00060128f8b0001002650d89668003007c0048001000e000c0188027006a006c01ccbd7177a27c421e865d005900d601a858b1d020034599402787b62ecc5d587bd13d61eec01340318062001c5db40379f723a048d54035967600bc5e04031978a2f6c59f802f8942002a012c01f004900b62958066804f162c295865d0a8e00e40e282cf1a86110c0534025803a2fc40028b41001a2faa011cb4117d6004c4b4401f827607e40048001000e000c00e800f022221842d989e51e9218f4155862f003e032c72f849f177227ec41b86ab17a5007e5f88333071609d45a08bdd15f225a41428359037e06445f788370b92030c02a843900ca037c0758670801f001c00e8feb16822f740058bc68013003c004401b8b162f5a006c5dd001900662c58bb280130074004801920fe2faa00cc007003a2ee40038003003a006481589fa8033127c0658fea801300745f84001800e000400c8149027600242c580731992006c1c7824d165d006e1f08b9880330004007c00702763e2c00c801b0a96009c24f800e8037000c83f801b004e127c5d9902b13e9006e83f85450c3e007c5d9845d05a6006a00fc5450c3e11645d9401980062fa46c78027093e0062006c25120250006003801d0bea0e6c219807d003e0034000849f00f22ee200fc5a3000a3c32000c01d000e17d41cd843300fa000412082e10a9a07e40068ed7093e12f40d28471022221844f281ef1d3e0ccc37f87030b823dec3148ff1017a0c3422f886d1611002e850835316fd000600e80070002000c006801f004a009c00585f5029200246d7852b041608141c18547030a008c664400b8016009e2c48daf0009002e001800a804b003400f81110cda21841898a9f04ea312c13e8b8f07fa1ccc01b401f8006007c0a480090a56162c03985471992008c4ad8959065a255a011c1c7050a275200fc003003e36bc03d401f9f2e168a00dc8ef14710036219839b019641042fa8feb00fa3c2a000c007000207e400e8003001a12cc05b400d897a00346bf4019976e40ac4fc400d83f2127c0018589001600242958547001a071c078806d13d100364ad89591a56255a005cd8f12c636444fa4001803a001c005800d097a00046bf400f80f215242958bb2801b10cc1cd82e1022221842d984b304ea0c942fa807d1d3e3b5c75986e11dc500062c480070016000c1cd84bd0cf2167c0008127210604a409082f705fa0ccc192800d001d000600384bd0b3e1624000821503860062000c007097a19e4163859f0c8e1624001800b011a083c00d82c31efe0bf41f3833302360004006c00920260522000c39b009e0e6c2a5800d1b1e03643ff8f450001006e0468281058e09bc0a682f70236) (q (ReplayFast.packedGroup 6 0x1f343e5842516d60d7c14081af0c02093c34b80751ae2143a008c2a11fba404c34d8cb117d617545588bee801f0064003800101662a24156801f17ca00340cf8005001e2ee426b8cc717ba008416a80d1002a00242f383ad17de17542e48bd3002216ec40b40218386071c4b482a10ba2098c6e0821f123a2fba007c00115120ab432d8005001e3a6401082d50386071c2a189692056108c15085d117ba098c6e09001043e2472010c2d301ae266441b85290a5a0082007c00500022a2432d800f03520b4c06b89991a462fac41b852900432fbc0cd85ef0139003e087812d12d2070c15085d11b82003a00cc007001a00a400080b313f5001e0068007003200a47b7887e803300340038025003e00a400089b513ea16240d489f2800f001c7c58008800f00340038f6f0456127c25d81971189001e00f800d004e0ab40038019004612ec25c8baf087a00845ea402389762f5a00cc49f0a023a0425c8bdf00462eca003c01f000e00343998637004a009c3308471005200042d2801917be139434c869d05221754026833305c60b94579884906520cac37e835f04e6336c1078e948033001c740801e800f007c013866108e2001c00680250b12007c0568bd70bba00b2003c01f003200340128589005e2f5c4648423050e258c418800717bd00be00f80270cc2177400680250b12007c016c69b06660d7c14085fe804f0004541907b09da29f2012c00d07ae19940048d410052007c665802513ea3a044f8401980022ec45d98019035229e2012c00d220a332c1eb866500121a0c24f8025032e2eba012cccb07ae19940048683093e3504011819717a9008e21e8001032e29fc5eb82ad004314ac18a400d803e0084011802d004e00346c38009005a00045308ccb166e22bc32d87a70f5213940128b31094210f434c869d0a1a277c80e85df12e100966658b37018e3a0459d400d8002008c181802d004e332c53f802515061b14006402d800220340008a61060a2d02013c589004600040138a61115e167c59c81a91675009e2c480010606225c2cf800d1505008e00089d5136a0c1c43f89fb0046167c6d589f4804700044da830713f60cec66589f1004e12e4259802313d5009e2778180804300040108003112d00962778553093e002c00440218002000c14788cf0042231425d8d3b004e1a0a010c021000600944648dab003d00960018001051e008446786630e66000c25c84b3117e008e01780088043000c457401f8002008454389f9003e00a459f402180422fc4000855c8043008c32d802117b600947c5909f001100865f18021167e00a44fc84bb04561a0c5f485890b4a108c0f58966804f198c2d2402597c6009c5f6852d00022a1c19d8b3f005227e40128967038e0cfc57b90ed0c6e198c66a8be8804f0004543833b167e00a44fc8027106a00b404d870509a62edc5ed8bd1087e460480e402d906a2e9c5f18001150e0cec59f802913f200944b381c7066606f41af402797a2009c21f8441176e14740044027804e3f645db40278c8e2f8c0008a8706762cfc19f8af702fa2e9c1998027156a2f6a013d1811a5900960008a8706762cfc19987f71199008e0008a8680430004543801f803e0c0c4fc401f80062332008ccf517d50026008800913d900465df801f0002067c53d830316662bac19f88c1002239e45e0801d004a2f1200fc0111782000453d88c1060a0c0c5e38b33003a2f147dc81c3038e256c150801f1b822f0a00fc0111782162c73c85da803b30042d08a5d025213c200dc5a10209005e15385a101923572008c00913da23040008a7b060a3dbc5e3400980062302002c8cf048e00060008b21000900060028009000600047cc80d101ea238c01e88fe801300140088f98800b000400486a9000a006c0a180010012001400b80e107da354a00dc10700020024002801b07da0292004c00514e2002200dc4d1096e024a002c00500022f52002c001000a193c00b8dcf176205fc17f8bbe800b0014004c00117c900167c58001000a12445ea800117622efc0178b38800b00040048f6f1f16001468a83330c3623d2002cf970cce00040048fa71f16127c00d80050666186a002c00506c1006e6158a3710960bb462a40098012006c0008d7f003e082401083331f2e00747c5849f032e2efa010cf9700b60d8200fc0011f2e3e2c24f835f06ca0ccc0c6801d16fe2efa00ecc8f2026322a003c0d7021d0006003801d0002233a003ca71000d004633380110e65001e3338733000e3e64333801182360aec7ef84f6800f3e2c2488001000e2314000801f00221284460401f800222fa003c0211f2e127c2488007003e0a5c7df40219f2e127c00081971181006e3338d48800f001c00086671f161ccc462849f002322bc00588c0800f001c1a48d14800f000400380111f2e199c7d38f8b093e006c6bf401f905a2ef44f882ed175d006e01485890036151c30f8baf08b620b406b89f0803700a42c485470c3e0d8419990a113da20a480e8baa802300a43834007800e00261a4883a800f00046bf85a5069200167cb811f03fa0bda000c001097e00240118005054600442c480068023173c16181030c21001e00e8007000200240088023000a006c2e782c314e2007c08181e6803f2ea40368bea800b00045388011000a002401180070006) (ReplayFast.packedGroup 5 0x440c00985d50bc2184454282810402087c260863321c1004e00291030606195c34c8013199629fa009c00509ca361c004400b801e000c485800b003e0084009400b800600146008f8b0976127c004800b13e1003e007802c805f00840f5402d800a2514011852b005e27540f581c7002200842a4910314c20ab489a82d508aa017c59840258a56177432b8563083641ea006c02f003a0014012801f0b8e003400789f713ea004488190711a15007600280250d42007a006c023001e00740068b2f0b9a001a006c01d0d1a1a240028025003e39ec006401d80220014012801f0b42003c00e83d70d06199424f805f0012002c1968b30803b0014012801f0b42440c0078ccb07be2cda007c025003e004400e80058046003c0038005005e27ea002c001033e2a241818b4122220012015c6570bba162c2958fb91b5a1592014d0b1000200ac014802d06121e240018778805700b41838029806200a4000802d00561e6c182878c806300c43c580030ef500c60168001060a1e42017c003002100b601687cd004f12ec013402d8f8600b43ec806b00de132a016c7bf1f16009c25c806b00de240479d87ce801f0004015800f00022532007c0010056000c00740278d06001c2d080108043162c00f40198b9e16847d04011804e008400c8301004e0024000897700420ccc0088d15115d00962f98006804300840008896804300b40108025115e025c7d8402d8012009e7c5801880430094457801914e2225c010830310fd008600c84bb0042060a012c019004a12ec0128019004e12cc0044027918a1f94014887f004e22fc06b8cc4804f009425c8018804b00a400c822b0d0623242c48007004600940d089410e0e330a012c019045623243418007004614ac2c48f8b00123e5c44b865b0052025c34e854706663fdc38340218042000401340218002006445f851d004a3da443f81c3112e0ab416a80d1022a0082013c897004a21fc3f281c301ae433a012c001112e00a400387e5115e070c01180110cb6009c01285cd0b8e22f478e88ca804f006445f851d00121ca44614025805222bc34d85d5004e00948448610804f00642c4859b0d75009601488af0032064466588c480330064014800510fd008e012802313e5009600188c680470004540800706060c1459c8be5003a231a00bc647002d005614c801480433e9c25c80af0c6a11aa00cc00f119d0056117826480230cec44b400f80020a3a006c303000229da003c0010166001c0008a89001a196c007833302c6331c5ee400f800e2f9400c801f001a00140078001033e2a2432d801112d22ea469a8bdd02c6071c0008a890cb6))) (q (ReplayFast.packedGroup 2 0xa8c00c80330baa33f413b871b002a36541ff90ae8027002c00280070022191c15185a1003200cc02e82771a9610d2007c0070022001400585eb0065002e008802300261e14005800f000a0c0c48f9103003e008401285dd0bfe404c144802b067a3fa401440138046002c007800d000a07ac01785890606) (q (ReplayFast.packedGroup 1 0x2f5c541800d000a001c00880171f162bcc14880088017002c0098657001e1534008800500361fdc02680aa8027001c00880010026002c00680050c8e) (ReplayFast.packedGroup 0 0x28027000200740058a83000e2cec00583030022000c4fa40078016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41561 : (runProg 6 (evenMask 217) (s41561,get4 s41561 0) p41561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h46 h54 h58 h63 h64 h76 h87 h94 h100 h109 h114 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41561 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4948,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z5365 u109 109),Z997,Z997⟩,⟨Z1971,Z5736,Z1971,Z1971⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6776,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z291,(R Z5077 u20 20),Z291,Z291⟩,⟨Z1182,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1182,Z1182⟩,⟨(R Z2213 u171 171),(R Z5829 u109 109),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨(R Z3121 u92 92),Z7092,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z493,(R Z5184 u20 20),Z493,Z493⟩,⟨Z1393,Z5542,Z1393,Z1393⟩,⟨Z2454,Z6152,Z2454,Z2454⟩,⟨Z3501,Z7788,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R Z5277 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5635,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6480,Z2662,Z2662⟩,Z4197⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4981,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5384 u114 114),Z1032,Z1032⟩,⟨Z2030,(R Z5761 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z6868,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5098 u20 20),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1219,Z5470,Z1219,Z1219⟩,⟨Z2243,(R Z5857 u114 114),Z2243,Z2243⟩,⟨Z3317,Z7288,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),Z5212,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5574 u114 114),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2503 u128 128),Z6232,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3582,Z7838,Z3582,Z3582⟩⟩,⟨⟨(R u76 Z803 76),(R Z5298 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5657 u36 36) u100 100) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2710,Z6584,Z2710,Z2710⟩,Z4377⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5025,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5404 u114 114),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5129 u20 20) u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5491,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,Z5996,Z2308,Z2308⟩,⟨Z3359,Z7488,Z3359,Z3359⟩⟩,⟨⟨Z620,Z5231,Z620,Z620⟩,⟨(R u63 Z1569 63),(R (R Z5596 u36 36) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2563,Z6300,Z2563,Z2563⟩,Z3649⟩,⟨⟨Z859,(R Z5321 u114 114),Z859,Z859⟩,⟨Z1885,(R (R Z5675 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2769,Z6664,Z2769,Z2769⟩,(R (R Z4485 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5058 u20 20),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1123 u94 94),(R (R Z5431 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R Z5803 u114 114),Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6951,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5158 u20 20),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1341,Z5517,Z1341,Z1341⟩,⟨Z2402,Z6068,Z2402,Z2402⟩,⟨Z3424,Z7659,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5252 u36 36) u100 100) u114 114),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5615,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6400,Z2632,Z2632⟩,Z3799⟩,⟨⟨(R Z914 u114 114),Z5347,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1931,(R (R (R Z5694 u36 36) u100 100) u114 114),Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z6743,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4905 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4957,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,Z5370,Z1003,Z1003⟩,⟨Z1975,(R Z5741 u114 114),Z1975,Z1975⟩,⟨Z2916,Z6810,Z2916,Z2916⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5081 u20 20),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1202,(R (R Z5452 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2226,(R Z5835 u109 109),Z2226,Z2226⟩,⟨(R u126 Z3197 126),Z7158,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z518 u12 12),Z5195,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1407 28),Z5549,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2472,Z6176,Z2472,Z2472⟩,⟨Z3517,Z7796,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z5281,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5640 u114 114),Z1706,Z1706⟩,⟨Z2666,Z6500,Z2666,Z2666⟩,Z4255⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4993 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1047 u23 23),Z5388,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z2053 u36 36),(R Z5766 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2950 121),Z6879,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5110 u20 20),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1234 u72 72),(R Z5475 u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2269,Z5864,Z2269,Z2269⟩,⟨Z3321,Z7320,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z590 76),Z5217,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1495 u94 94),Z5579,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3608,Z7846,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),Z5304,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),(R (R Z5661 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6600,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z4423 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5034 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5412,Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z5789 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6896,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5133 u20 20) u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5496 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6020,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3378,Z7538,Z3378,Z3378⟩⟩,⟨⟨Z625,Z5237,Z625,Z625⟩,⟨(R u87 Z1584 87),(R Z5602 u114 114),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6324,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3665⟩,⟨⟨Z884,Z5325,Z884,Z884⟩,⟨Z1895,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1895,Z1895⟩,⟨(R u126 Z2806 126),Z6688,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4495 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5063 u20 20),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5435 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,Z5811,Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z6987,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z476,(R (R Z5165 u20 20) u109 109),Z476,Z476⟩,⟨Z1352,(R (R Z5522 u36 36) u100 100),Z1352,Z1352⟩,⟨(R u63 Z2409 63),Z6088,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3443,Z7701,Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R Z5256 u36 36) u100 100),Z683,Z683⟩,⟨(R u1 Z1663 1),Z5620,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6420,Z2642,Z2642⟩,Z3823⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z5352 u36 36) u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5699 u36 36) u100 100),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2852,Z6752,Z2852,Z2852⟩,(R Z4919 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4964,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1012,Z5375,Z1012,Z1012⟩,⟨(R u7 Z1986 7),Z5748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2926 u128 128),Z6824,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5085 u20 20),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5458 u114 114),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2235,(R Z5841 u114 114),Z2235,Z2235⟩,⟨(R u63 Z3228 63),Z7179,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5200 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R Z5559 u109 109),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6192,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3524,Z7813,Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z5287 u109 109),Z774,Z774⟩,⟨Z1732,Z5645,Z1732,Z1732⟩,⟨Z2677,Z6516,Z2677,Z2677⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4997 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1053 87),(R Z5393 u109 109),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2070,Z5771,Z2070,Z2070⟩,⟨(R u121 Z2954 121),Z6883,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5116 u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R Z5481 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2275 76),Z5960,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3325,Z7367,Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5222,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1499,(R (R Z5588 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7852,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z830 1),Z5310,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z5666 u36 36) u100 100) u114 114),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2738,Z6620,Z2738,Z2738⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5042 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5419 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z5793 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R (R Z5140 u20 20) u109 109),Z440,Z440⟩,⟨(R u28 Z1291 28),Z5501,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z7599,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5243,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1611 28),Z5606,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2617,Z6348,Z2617,Z2617⟩,Z3689⟩,⟨⟨Z895,Z5336,Z895,Z895⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z5684 u36 36) u100 100) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4575⟩⟩,⟨⟨⟨Z247,(R (R Z5067 u20 20) u114 114),Z247,Z247⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5439,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2189,(R Z5819 u109 109),Z2189,Z2189⟩,⟨(R u28 Z3080 28),Z7032,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5169 u20 20) u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1381,(R (R (R Z5526 u36 36) u100 100) u114 114),Z1381,Z1381⟩,⟨(R u63 Z2417 63),Z6104,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3469,Z7729,Z3469,Z3469⟩⟩,⟨⟨(R Z701 u94 94),Z5264,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5625 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2649,Z6440,Z2649,Z2649⟩,Z3866⟩,⟨⟨Z945,(R (R Z5356 u36 36) u100 100),Z945,Z945⟩,⟨Z1953,(R (R Z5705 u36 36) u100 100),Z1953,Z1953⟩,⟨(R (R Z2872 u103 103) u127 127),Z6763,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4971 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1020 u92 92),Z5379,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1993 7),(R Z5755 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5092 u20 20),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 Z1212 87),Z5466,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2239,Z5848,Z2239,Z2239⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7259,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z574 76),Z5206,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1464,(R Z5563 u109 109),Z1464,Z1464⟩,⟨Z2489,Z6216,Z2489,Z2489⟩,⟨Z3548,Z7828,Z3548,Z3548⟩⟩,⟨⟨(R Z783 u12 12),(R Z5292 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1756,(R (R Z5653 u36 36) u100 100),Z1756,Z1756⟩,⟨(R (R Z2692 u20 20) u36 36),Z6532,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5015 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1060 87),Z5398,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5776 u114 114),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2958 121),Z6887,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5121 u20 20) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5485 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2284 76),Z5976,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,Z7395,Z3352,Z3352⟩⟩,⟨⟨Z602,(R Z5227 u109 109),Z602,Z602⟩,⟨(R u63 Z1557 63),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2547 121),Z6284,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨(R u65 Z847 65),Z5317,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5670 u36 36) u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6644,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4469 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z5048,Z141,Z141⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5798,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6924,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5150 u20 20),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5509 u36 36) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z6048,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z7624,Z3413,Z3413⟩⟩,⟨⟨Z653,(R (R Z5248 u36 36) u100 100),Z653,Z653⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5611 u114 114),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2623,Z6368,Z2623,Z2623⟩,Z3696⟩,⟨⟨Z907,Z5342,Z907,Z907⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R Z5689 u36 36) u100 100),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u63 Z2827 63),Z6718,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨Z268,(R Z5071 u20 20),Z268,Z268⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5444 u36 36) u100 100),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2204,(R (R Z5824 u109 109) u114 114),Z2204,Z2204⟩,⟨Z3105,Z7074,Z3105,Z3105⟩⟩,⟨⟨Z484,(R Z5176 u20 20),Z484,Z484⟩,⟨(R Z1389 u92 92),(R (R Z5530 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6124,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3475,Z7772,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5629 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6460,Z2658,Z2658⟩,(R Z4131 u20 20)⟩,⟨⟨Z952,(R (R Z5360 u36 36) u100 100),Z952,Z952⟩,⟨Z1960,Z5721,Z1960,Z1960⟩,⟨Z2888,Z6767,Z2888,Z2888⟩,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4953,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,Z5366,Z999,Z999⟩,⟨Z1972,(R Z5738 u114 114),Z1972,Z1972⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6778,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z292,(R Z5078 u20 20),Z292,Z292⟩,⟨Z1196,(R (R Z5449 u36 36) u100 100),Z1196,Z1196⟩,⟨Z2220,(R Z5830 u109 109),Z2220,Z2220⟩,⟨(R (R Z3123 u92 92) u128 128),Z7104,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5187 u20 20),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1395 28),Z5544,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2459,Z6160,Z2459,Z2459⟩,⟨Z3503,Z7790,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z5278,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z6484,Z2663,Z2663⟩,Z4201⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4983 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z5385,Z1041,Z1041⟩,⟨Z2038,(R (R Z5762 u109 109) u114 114),Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5102 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1221,Z5471,Z1221,Z1221⟩,⟨Z2245,(R Z5858 u114 114),Z2245,Z2245⟩,⟨Z3318,Z7292,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z583 76),Z5213,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1484,(R Z5575 u114 114),Z1484,Z1484⟩,⟨(R Z2504 u128 128),Z6236,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3583,Z7843,Z3583,Z3583⟩⟩,⟨⟨Z811,(R Z5299 u114 114),Z811,Z811⟩,⟨Z1765,(R (R Z5658 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R Z2713 u100 100) u114 114),Z6588,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,(R Z4389 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5027,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5405 u114 114),Z1077,Z1077⟩,⟨(R u57 Z2097 57),Z5783,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5130 u20 20) u36 36) u100 100) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6004,Z2310,Z2310⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩,⟨⟨Z621,Z5233,Z621,Z621⟩,⟨(R Z1574 u23 23),Z5598,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2576,Z6304,Z2576,Z2576⟩,Z3651⟩,⟨⟨Z864,Z5322,Z864,Z864⟩,⟨Z1888,(R (R Z5676 u36 36) u100 100),Z1888,Z1888⟩,⟨Z2770,Z6668,Z2770,Z2770⟩,(R (R Z4487 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5059 u20 20),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1124 u94 94),Z5432,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,(R Z5804 u114 114),Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z6954,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5159 u20 20) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1346 28),Z5518,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2404 63),Z6076,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,Z7662,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5253 u36 36) u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5617 u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2634 u179 179),Z6404,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z3800⟩,⟨⟨(R Z915 u114 114),Z5348,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1937,Z1937⟩,⟨Z2837,Z6748,Z2837,Z2837⟩,(R Z4906 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4961,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1006,Z5371,Z1006,Z1006⟩,⟨Z1976,Z5744,Z1976,Z1976⟩,⟨Z2920,Z6811,Z2920,Z2920⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5082 u20 20) u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5455,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2230,(R Z5838 u114 114),Z2230,Z2230⟩,⟨(R u126 Z3198 126),Z7168,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z519,(R (R Z5196 u36 36) u100 100),Z519,Z519⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5551 u109 109),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6180,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3519,Z7808,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z5283,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5641 u114 114),Z1712,Z1712⟩,⟨Z2667,Z6504,Z2667,Z2667⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u23 23),(R Z5390 u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2054,(R Z5768 u114 114),Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z6880,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5111 u20 20),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨Z2271,Z5866,Z2271,Z2271⟩,⟨Z3322,Z7323,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5218,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1496 u94 94),Z5581,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7848,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z825 1),Z5305,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1790 u36 36),(R (R Z5663 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2719,Z6604,Z2719,Z2719⟩,Z4425⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5036 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5413,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),(R (R Z5790 u109 109) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6897,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5134 u20 20) u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5497 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6024,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3382,Z7544,Z3382,Z3382⟩⟩,⟨⟨Z631,Z5238,Z631,Z631⟩,⟨(R u87 Z1590 87),Z5603,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6328,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3666⟩,⟨⟨(R Z885 u20 20),(R (R Z5328 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z1897,Z1897⟩,⟨(R u126 Z2807 126),Z6700,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4505 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5064 u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5436,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2186,Z5812,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7006,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5166 u20 20) u109 109) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z5523 u36 36) u100 100),Z1358,Z1358⟩,⟨(R u63 Z2411 63),Z6092,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3445,Z7723,Z3445,Z3445⟩⟩,⟨⟨Z689,Z5259,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5621,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6424,Z2643,Z2643⟩,Z3824⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5353 u36 36) u100 100),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5700 u36 36) u100 100),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u87 Z2855 87),Z6753,(R u87 Z2855 87),(R u87 Z2855 87)⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4966,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1015,(R Z5376 u114 114),Z1015,Z1015⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u128 128),Z6834,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5086 u20 20),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1208 u20 20),Z5460,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2236,Z5843,Z2236,Z2236⟩,⟨(R u63 Z3229 63),Z7185,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z535,Z5201,Z535,Z535⟩,⟨Z1447,(R (R Z5560 u109 109) u114 114),Z1447,Z1447⟩,⟨Z2482,Z6200,Z2482,Z2482⟩,⟨Z3545,Z7817,Z3545,Z3545⟩⟩,⟨⟨(R Z779 u12 12),(R Z5288 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1734 u36 36),Z5647,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6520,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R (R Z4321 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4998 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5394 u109 109),Z1054,Z1054⟩,⟨(R (R Z2077 u100 100) u103 103),Z5772,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5117 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R (R Z5482 u109 109) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2278 76),Z5964,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,Z7372,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5223 u36 36) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1553,(R (R Z5589 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z6272,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3632⟩,⟨⟨(R u65 Z840 65),Z5314,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5667 u36 36) u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6628,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4453⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5043 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5420,Z1105,Z1105⟩,⟨Z2136,(R Z5794 u109 109),Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6902,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z447,(R Z5144 u20 20),Z447,Z447⟩,⟨(R u28 Z1302 28),Z5503,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2388 126),Z6036,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z7601,Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5244,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1612 28),Z5608,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2619,Z6352,Z2619,Z2619⟩,Z3690⟩,⟨⟨Z901,Z5338,Z901,Z901⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2821 u114 114),Z6713,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4603⟩⟩,⟨⟨⟨Z259,(R Z5068 u20 20),Z259,Z259⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5440,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2194,(R Z5820 u109 109),Z2194,Z2194⟩,⟨(R u28 Z3081 28),Z7034,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5170 u20 20) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,(R (R Z5527 u36 36) u100 100),Z1384,Z1384⟩,⟨(R u63 Z2418 63),Z6108,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3471,Z7730,Z3471,Z3471⟩⟩,⟨⟨(R Z702 u94 94),Z5265,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1677 1),(R (R Z5626 u109 109) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,Z6444,Z2651,Z2651⟩,Z3868⟩,⟨⟨Z947,(R (R (R Z5357 u36 36) u100 100) u114 114),Z947,Z947⟩,⟨Z1954,Z5715,Z1954,Z1954⟩,⟨Z2878,Z6764,Z2878,Z2878⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4975,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1021 u92 92),Z5380,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1995 7),Z5757,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z5094 u20 20) u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u87 Z1213 87),(R Z5467 u114 114),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2240,Z5850,Z2240,Z2240⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7262,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z576 76),Z5208,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5568,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2495,Z6220,Z2495,Z2495⟩,⟨Z3550,Z7830,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z796 76),Z5293,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5654 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2697,Z6572,Z2697,Z2697⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5017,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1064 87),Z5399,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2083,(R Z5777 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6888,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5123 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5486 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2287 76),Z5980,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,Z7466,Z3353,Z3353⟩⟩,⟨⟨Z606,Z5228,Z606,Z606⟩,⟨(R u63 Z1560 63),(R (R Z5593 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2548 121),Z6288,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),Z5318,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1871,Z1871⟩,⟨Z2757,Z6648,Z2757,Z2757⟩,(R (R Z4473 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5049,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1115,Z5427,Z1115,Z1115⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5799,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6932,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5151 u20 20) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5513 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6052,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,Z7627,Z3415,Z3415⟩⟩,⟨⟨Z654,(R (R Z5249 u36 36) u100 100),Z654,Z654⟩,⟨Z1640,Z5612,Z1640,Z1640⟩,⟨Z2626,Z6376,Z2626,Z2626⟩,Z3756⟩,⟨⟨Z911,(R Z5344 u109 109),Z911,Z911⟩,⟨Z1924,(R (R Z5690 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2828,Z6730,Z2828,Z2828⟩,Z4693⟩⟩,⟨⟨⟨Z269,(R Z5073 u20 20),Z269,Z269⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5445 u36 36) u100 100),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2207,(R (R Z5825 u109 109) u114 114),Z2207,Z2207⟩,⟨(R Z3118 u128 128),Z7087,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z485,(R (R Z5178 u20 20) u114 114),Z485,Z485⟩,⟨(R Z1390 u92 92),(R Z5534 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6128,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3489,Z7773,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),Z5273,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5630 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6468,Z2659,Z2659⟩,(R Z4139 u20 20)⟩,⟨⟨Z958,(R (R Z5361 u36 36) u100 100),Z958,Z958⟩,⟨Z1962,(R Z5727 u109 109),Z1962,Z1962⟩,⟨Z2897,Z6768,Z2897,Z2897⟩,(R (R Z4940 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4954 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,Z5368,Z1000,Z1000⟩,⟨Z1973,(R Z5739 u114 114),Z1973,Z1973⟩,⟨Z2910,Z6780,Z2910,Z2910⟩⟩,⟨⟨Z293,(R Z5079 u20 20),Z293,Z293⟩,⟨Z1197,(R (R Z5450 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2222,(R Z5832 u109 109),Z2222,Z2222⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7141,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5188 u20 20),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1398 28),(R Z5545 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2461,Z6168,Z2461,Z2461⟩,⟨Z3505,Z7792,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z5279 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5638 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2664,Z6488,Z2664,Z2664⟩,(R (R Z4205 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4987,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1044 u23 23),Z5386,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2044,(R Z5763 u109 109),Z2044,Z2044⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6874,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5103 u20 20) u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5473 u109 109),Z1223,Z1223⟩,⟨Z2248,(R Z5860 u114 114),Z2248,Z2248⟩,⟨Z3319,Z7299,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z585 76),(R Z5214 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1485,Z5577,Z1485,Z1485⟩,⟨(R Z2505 u128 128),Z6240,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3585,Z7844,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z814 1),(R Z5301 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),(R (R Z5659 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6592,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4405⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5030 u109 109) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5408,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z5784,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2964 121),Z6894,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5131 u20 20) u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5494 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨Z3373,Z7509,Z3373,Z3373⟩⟩,⟨⟨Z623,(R (R Z5235 u36 36) u100 100),Z623,Z623⟩,⟨Z1580,Z5599,Z1580,Z1580⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6308,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3661⟩,⟨⟨Z873,Z5323,Z873,Z873⟩,⟨Z1893,(R (R Z5677 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2771,Z6672,Z2771,Z2771⟩,(R (R (R Z4489 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5060 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1126 u94 94),Z5433,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z5807,Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z6957,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z472,(R Z5161 u20 20),Z472,Z472⟩,⟨(R u28 Z1347 28),Z5519,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2407 63),Z6080,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,Z7679,Z3427,Z3427⟩⟩,⟨⟨Z679,(R (R Z5254 u36 36) u100 100),Z679,Z679⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5618,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2635 u179 179),Z6408,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z3818⟩,⟨⟨(R Z916 u114 114),Z5349,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z5696 u36 36) u100 100) u114 114),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2839 63),Z6749,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4909 u20 20) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4962,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1008,Z5373,Z1008,Z1008⟩,⟨(R u7 Z1981 7),Z5745,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2923,Z6813,Z2923,Z2923⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5083 u20 20),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5456 u109 109),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2233,(R Z5839 u114 114),Z2233,Z2233⟩,⟨(R u126 Z3207 126),Z7170,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z522 76),Z5198,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5552,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6184,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3521,Z7810,Z3521,Z3521⟩⟩,⟨⟨Z758,(R Z5285 u109 109),Z758,Z758⟩,⟨Z1717,Z5643,Z1717,Z1717⟩,⟨Z2668,Z6508,Z2668,Z2668⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4995 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1050 87),(R (R Z5391 u109 109) u114 114),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R Z2055 u36 36),Z5769,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2952 121),Z6881,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5112 u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5477,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2272 76),Z5869,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3323,Z7362,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z594 76),Z5219,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1497 u94 94),Z5582,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2512 57),Z6260,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7849,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z827 1),Z5307,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1791,Z1791⟩,⟨Z2731,Z6608,Z2731,Z2731⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5038,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5415,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R Z5791 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5135 u20 20) u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5499,Z1288,Z1288⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6028,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z7562,Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5239 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5604,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2613,Z6332,Z2613,Z2613⟩,Z3668⟩,⟨⟨Z891,(R Z5334 u114 114),Z891,Z891⟩,⟨Z1903,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z6704,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4507 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5065 u20 20) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5437 u114 114),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2187,(R (R Z5817 u109 109) u114 114),Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z7014,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5167 u20 20) u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1359,(R (R (R Z5524 u36 36) u100 100) u109 109),Z1359,Z1359⟩,⟨(R u63 Z2413 63),Z6096,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,Z7727,Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z5262 u114 114),Z696,Z696⟩,⟨(R u1 Z1668 1),Z5622,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2645,Z6428,Z2645,Z2645⟩,Z3825⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z5354 u36 36) u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1951,(R (R Z5702 u36 36) u100 100),Z1951,Z1951⟩,⟨(R u87 Z2858 87),Z6756,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4967 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1017 u92 92),Z5377,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1990 7),(R Z5753 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2929 u128 128),Z6835,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5089 u20 20),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 Z1209 87),Z5462,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2237,Z5844,Z2237,Z2237⟩,⟨(R u63 Z3230 63),Z7202,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5204,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1459,(R Z5561 u109 109),Z1459,Z1459⟩,⟨Z2485,Z6208,Z2485,Z2485⟩,⟨Z3546,Z7822,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u12 12),(R Z5289 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1735 u36 36),Z5648,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6524,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,(R (R Z4323 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4999 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z5395 u109 109),Z1056,Z1056⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5774 u114 114),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5119 u20 20) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5483 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,Z5968,Z2280,Z2280⟩,⟨Z3328,Z7375,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5224,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1554,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1554,Z1554⟩,⟨(R u57 Z2522 57),Z6276,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩,⟨⟨(R u65 Z843 65),(R (R Z5315 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5668 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6632,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4455⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5044 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5423 u109 109),Z1106,Z1106⟩,⟨Z2145,(R Z5796 u114 114),Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z6914,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z458,(R Z5148 u20 20),Z458,Z458⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5504,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2390 126),Z6040,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5245,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1614,(R Z5609 u109 109),Z1614,Z1614⟩,⟨Z2620,Z6356,Z2620,Z2620⟩,Z3691⟩,⟨⟨Z902,(R (R Z5340 u36 36) u100 100),Z902,Z902⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z5687 u36 36) u100 100) u114 114),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2825,Z6714,Z2825,Z2825⟩,(R Z4633 u109 109)⟩⟩,⟨⟨⟨Z263,(R Z5069 u20 20),Z263,Z263⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5441,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2196,(R Z5821 u109 109),Z2196,Z2196⟩,⟨(R u28 Z3091 28),Z7060,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5172 u20 20) u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1386,(R (R Z5528 u36 36) u100 100),Z1386,Z1386⟩,⟨(R u63 Z2420 63),Z6112,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3472,Z7731,Z3472,Z3472⟩⟩,⟨⟨(R Z703 u94 94),Z5270,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1678 1),(R Z5627 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2655,Z6448,Z2655,Z2655⟩,(R Z4121 u20 20)⟩,⟨⟨(R u87 Z948 87),(R (R Z5358 u36 36) u100 100),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1957,Z5718,Z1957,Z1957⟩,⟨Z2884,Z6765,Z2884,Z2884⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1022 u92 92),(R Z5382 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1996 7),Z5758,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6861,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z5095 u20 20),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u87 Z1215 87),Z5468,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2241,(R Z5853 u114 114),Z2241,Z2241⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7264,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z577 76),Z5209,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5570,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2498,Z6224,Z2498,Z2498⟩,⟨Z3551,Z7831,Z3551,Z3551⟩⟩,⟨⟨(R u76 Z797 76),Z5294,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5655 u36 36) u100 100) u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2699,Z6576,Z2699,Z2699⟩,Z4357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5019,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,Z5400,Z1067,Z1067⟩,⟨(R u57 Z2086 57),Z5779,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6889,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5127 u20 20) u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5488 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u100 100),Z5984,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3355,Z7484,Z3355,Z3355⟩⟩,⟨⟨Z609,(R Z5229 u114 114),Z609,Z609⟩,⟨(R u63 Z1563 63),(R (R Z5594 u36 36) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2550 121),Z6292,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R u65 Z854 65),(R Z5319 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R (R Z5673 u36 36) u100 100),Z1873,Z1873⟩,⟨Z2766,Z6652,Z2766,Z2766⟩,(R (R Z4475 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5054,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1118,Z5428,Z1118,Z1118⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5800,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3032 57),Z6933,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z466 u12 12),(R Z5153 u20 20),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5515 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2396 u109 109),Z6056,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3417,Z7628,Z3417,Z3417⟩⟩,⟨⟨Z657,(R (R (R Z5250 u36 36) u100 100) u109 109),Z657,Z657⟩,⟨(R (R Z1653 u92 92) u94 94),Z5613,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2630,Z6380,Z2630,Z2630⟩,Z3793⟩,⟨⟨(R Z912 u114 114),Z5345,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1925,(R (R Z5691 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u63 Z2830 63),Z6736,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4709⟩⟩,⟨⟨⟨Z270,(R Z5075 u20 20),Z270,Z270⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2210 u171 171),(R (R Z5826 u109 109) u114 114),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7088,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z486,(R (R Z5179 u20 20) u114 114),Z486,Z486⟩,⟨(R Z1391 u92 92),(R Z5536 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6136,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3498,Z7775,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z5274,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5632 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z6472,Z2660,Z2660⟩,(R Z4175 u20 20)⟩,⟨⟨(R u87 Z961 87),Z5363,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1963,(R Z5729 u109 109),Z1963,Z1963⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6772,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4946 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4955,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z5369,Z1002,Z1002⟩,⟨Z1974,(R Z5740 u114 114),Z1974,Z1974⟩,⟨Z2911,Z6798,Z2911,Z2911⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5080 u20 20) u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1198,(R (R Z5451 u36 36) u100 100),Z1198,Z1198⟩,⟨Z2224,(R Z5833 u109 109),Z2224,Z2224⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7142,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),Z5193,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1401 28),Z5547,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2463,Z6172,Z2463,Z2463⟩,⟨Z3506,Z7795,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),Z5280,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5639 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6492,Z2665,Z2665⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4992 u36 36) u100 100),Z35,Z35⟩,⟨(R Z1046 u23 23),Z5387,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2052 u36 36),(R Z5764 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),Z6877,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5107 u20 20) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1226,Z5474,Z1226,Z1226⟩,⟨Z2254,Z5863,Z2254,Z2254⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z587 76),Z5215,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1487,Z5578,Z1487,Z1487⟩,⟨(R Z2506 u128 128),Z6244,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3587,Z7845,Z3587,Z3587⟩⟩,⟨⟨(R u1 Z817 1),Z5303,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R (R Z5660 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6596,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,(R (R Z4421 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5032 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5410,Z1082,Z1082⟩,⟨(R u57 Z2102 57),Z5786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5132 u20 20) u36 36) u100 100) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5495 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6012,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩,⟨⟨Z624,Z5236,Z624,Z624⟩,⟨(R u87 Z1581 87),Z5601,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6316,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3663⟩,⟨⟨Z882,Z5324,Z882,Z882⟩,⟨Z1894,(R (R Z5678 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u126 Z2800 126),Z6680,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R (R Z4491 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z5061 u20 20) u36 36) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1127 u94 94),Z5434,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z5809,Z2183,Z2183⟩,⟨(R u121 Z3048 121),Z6968,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z5163 u20 20),Z473,Z473⟩,⟨(R u28 Z1349 28),(R (R Z5521 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2408,Z6084,Z2408,Z2408⟩,⟨Z3428,Z7683,Z3428,Z3428⟩⟩,⟨⟨Z680,(R (R Z5255 u36 36) u100 100),Z680,Z680⟩,⟨Z1659,(R Z5619 u114 114),Z1659,Z1659⟩,⟨(R Z2637 u179 179),Z6416,(R Z2637 u179 179),(R Z2637 u179 179)⟩,Z3821⟩,⟨⟨Z917,Z5350,Z917,Z917⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5698 u36 36) u100 100),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2848 u23 23),Z6751,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4915 u20 20) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4963,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1009,(R Z5374 u109 109),Z1009,Z1009⟩,⟨(R u7 Z1984 7),Z5747,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2925 u128 128),Z6815,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z298 u69 69),(R Z5084 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5457,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2234,(R Z5840 u114 114),Z2234,Z2234⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7172,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z5199,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5557,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6188,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3522,Z7812,Z3522,Z3522⟩⟩,⟨⟨Z762,(R (R Z5286 u109 109) u114 114),Z762,Z762⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨Z2671,Z6512,Z2671,Z2671⟩,Z4313⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1051 87),(R Z5392 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2056 u36 36),Z5770,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2953 121),Z6882,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5115 u20 20) u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5479,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,Z5956,Z2274,Z2274⟩,⟨Z3324,Z7366,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5220,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1498 u94 94),(R (R Z5587 u36 36) u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2516 57),Z6264,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,Z7851,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z828 1),Z5308,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1805,(R (R Z5665 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2735,Z6612,Z2735,Z2735⟩,Z4441⟩⟩,⟨⟨⟨Z87,Z5040,Z87,Z87⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5418,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2123 121),(R Z5792 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6899,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z436,(R (R (R Z5136 u20 20) u36 36) u100 100),Z436,Z436⟩,⟨(R u28 Z1290 28),Z5500,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6030,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3385,Z7564,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5242,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨Z2616,Z6340,Z2616,Z2616⟩,Z3670⟩,⟨⟨Z892,Z5335,Z892,Z892⟩,⟨(R (R Z1918 u103 103) u109 109),(R (R (R Z5683 u36 36) u100 100) u109 109),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨(R u126 Z2813 126),Z6708,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4555⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5066 u20 20),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5438,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2188,(R Z5818 u109 109),Z2188,Z2188⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5168 u20 20) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1379,(R (R Z5525 u36 36) u100 100),Z1379,Z1379⟩,⟨(R u63 Z2415 63),Z6100,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3447,Z7728,Z3447,Z3447⟩⟩,⟨⟨(R Z699 u94 94),Z5263,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),Z5623,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z6432,Z2647,Z2647⟩,Z3854⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5355 u36 36) u100 100) u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1952,(R (R Z5703 u36 36) u100 100),Z1952,Z1952⟩,⟨(R u87 Z2864 87),Z6761,(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R (R Z4925 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4968,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1018 u92 92),Z5378,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2930 u128 128),Z6852,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5090 u20 20) u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 Z1210 87),(R Z5465 u109 109),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2238,Z5845,Z2238,Z2238⟩,⟨(R u63 Z3231 63),Z7221,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z573 76),Z5205,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,(R Z5562 u109 109),Z1461,Z1461⟩,⟨Z2487,Z6212,Z2487,Z2487⟩,⟨Z3547,Z7827,Z3547,Z3547⟩⟩,⟨⟨Z782,(R Z5290 u109 109),Z782,Z782⟩,⟨Z1743,Z5650,Z1743,Z1743⟩,⟨(R (R Z2691 u20 20) u36 36),Z6528,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4337 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5000 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R Z5397 u114 114),Z1058,Z1058⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5775 u114 114),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2957 121),Z6886,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z5120 u20 20),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5484 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2281 76),Z5972,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3351,Z7393,Z3351,Z3351⟩⟩,⟨⟨Z599,Z5225,Z599,Z599⟩,⟨Z1556,(R (R Z5591 u36 36) u100 100),Z1556,Z1556⟩,⟨(R u121 Z2544 121),Z6280,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩,⟨⟨(R u65 Z845 65),Z5316,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5669 u36 36) u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6636,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4457⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5047,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5425 u114 114),Z1108,Z1108⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6919,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z459,(R (R Z5149 u20 20) u109 109),Z459,Z459⟩,⟨Z1322,Z5506,Z1322,Z1322⟩,⟨(R u126 Z2391 126),Z6044,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩,⟨⟨Z652,(R (R Z5247 u36 36) u100 100),Z652,Z652⟩,⟨(R u28 Z1623 28),Z5610,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2622,Z6360,Z2622,Z2622⟩,Z3694⟩,⟨⟨Z904,Z5341,Z904,Z904⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5688 u36 36) u100 100),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2826,Z6715,Z2826,Z2826⟩,(R Z4635 u109 109)⟩⟩,⟨⟨⟨Z267,(R Z5070 u20 20),Z267,Z267⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5443 u36 36) u100 100),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2198,(R (R Z5823 u109 109) u114 114),Z2198,Z2198⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7065,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z483,(R Z5174 u20 20),Z483,Z483⟩,⟨(R Z1388 u92 92),(R (R Z5529 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6120,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3473,Z7732,Z3473,Z3473⟩⟩,⟨⟨(R Z704 u94 94),(R Z5271 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5628 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6452,Z2656,Z2656⟩,(R Z4123 u20 20)⟩,⟨⟨(R u87 Z950 87),(R (R Z5359 u36 36) u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1959,(R Z5719 u114 114),Z1959,Z1959⟩,⟨Z2885,Z6766,Z2885,Z2885⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4979 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5383,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6862,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5096 u20 20) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 Z1217 87),Z5469,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2242,(R Z5855 u114 114),Z2242,Z2242⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7267,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5210 u36 36) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5572 u114 114),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2501 u128 128),Z6228,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3581,Z7832,Z3581,Z3581⟩⟩,⟨⟨Z800,Z5296,Z800,Z800⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5656 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2701,Z6580,Z2701,Z2701⟩,Z4369⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5022,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),Z5401,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2089 57),Z5780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5128 u20 20) u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5490,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2306,Z5988,Z2306,Z2306⟩,⟨Z3357,Z7487,Z3357,Z3357⟩⟩,⟨⟨Z615,Z5230,Z615,Z615⟩,⟨(R u63 Z1566 63),(R (R Z5595 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2551 121),Z6296,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1879,Z1879⟩,⟨Z2767,Z6656,Z2767,Z2767⟩,(R (R (R Z4483 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5057 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1121,Z5429,Z1121,Z1121⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5802 u114 114),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3033 57),Z6938,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5155 u20 20),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5516,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2401,Z6060,Z2401,Z2401⟩,⟨Z3422,Z7630,Z3422,Z3422⟩⟩,⟨⟨Z663,(R (R Z5251 u36 36) u100 100),Z663,Z663⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5614,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2631,Z6392,Z2631,Z2631⟩,Z3795⟩,⟨⟨(R Z913 u114 114),(R Z5346 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1928,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1928,Z1928⟩,⟨(R u63 Z2833 63),Z6737,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4904 u20 20)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5076 u20 20) u36 36) u100 100),Z290,Z290⟩,⟨(R u87 Z1177 87),(R (R Z5447 u36 36) u100 100),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2212 u171 171),(R Z5828 u109 109),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7090,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z491,(R (R Z5181 u20 20) u114 114),Z491,Z491⟩,⟨(R Z1392 u92 92),Z5538,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6148,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3500,Z7781,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6476,Z2661,Z2661⟩,(R Z4179 u20 20)⟩,⟨⟨(R Z967 u67 67),Z5364,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1965,(R Z5730 u109 109),Z1965,Z1965⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6774,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41561 ok41561)
