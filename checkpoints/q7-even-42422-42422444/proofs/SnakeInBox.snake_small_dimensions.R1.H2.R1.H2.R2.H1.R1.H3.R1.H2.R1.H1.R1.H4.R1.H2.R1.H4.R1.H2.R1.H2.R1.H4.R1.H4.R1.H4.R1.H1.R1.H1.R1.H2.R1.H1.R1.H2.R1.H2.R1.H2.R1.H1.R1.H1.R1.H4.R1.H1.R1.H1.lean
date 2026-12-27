import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32748 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 8486484158687564480566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 16845832368) (lf 16040714439) (lf 16040714439)) (node (lf 24696963180) (lf 7969714098252183502870) (lf 24696963180) (lf 24696963180))) (node (node (lf 112711552966797) (lf 1008926169741606923) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505339063) (lf 109958277021768) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 127553415331848) (lf 6510288969) (lf 6510288969)) (node (lf 2105595) (lf 8781559990880253329434) (lf 2105595) (lf 2105595))) (node (node (lf 2214780937) (lf 918820091662532636) (lf 2214780937) (lf 2214780937)) (node (lf 55531042086981) (lf 136347495776340) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 936859778536783880) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 127555161341990) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 918828889097732140) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029808136231) (lf 7969885229540465754124) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 891820490707484740) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 102263641784378) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 918836584202731578) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 138002266832970) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 972874286602321942) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1035953265466703883) (lf 1695879) (lf 1695879)) (node (lf 1414163272303001642) (lf 112155958083660) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12765570287405265141786) (lf 96768029392904) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260675) (lf 936849888300892192) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 1035913683047989276) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026932878649892996) (lf 8412724223781565628506) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025179297) (lf 7453151215494289850380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293511) (lf 104465417191466) (lf 3293511) (lf 3293511))) (node (node (lf 123156108132508) (lf 8412697176895033917484) (lf 123156108132508) (lf 123156108132508)) (node (lf 42336231399437) (lf 1130511268676403222) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 7453178241490100633620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375481) (lf 972891881070067792) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 112159246434380) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 8265123232001670463546) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 138004280311896) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 127556100734998) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 6862963500321660567580) (lf 14027071633) (lf 14027071633)) (node (lf 105015844192430) (lf 981896876067078220) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321749) (lf 12752125960) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 8191246169420499304480) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 9150620974244193681436) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746396616225063072) (lf 7969687071156861091852) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375445) (lf 108864403275846) (lf 3375445) (lf 3375445))) (node (node (lf 6778363941) (lf 837769592020877366) (lf 6778363941) (lf 6778363941)) (node (lf 130305886871693) (lf 1071941381562155034) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355929156955920744490) (lf 972874286468104212) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359103) (lf 127556637933638) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155211) (lf 7114227719) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 8265060189303468556360) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106603593) (lf 882786895388639240) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775325369) (lf 8781650060673777647638) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537312389) (lf 7379535384781250838556) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 7114244180) (lf 13356277955) (lf 13356277955)) (node (lf 6510338139) (lf 130854232637448) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 104465954013220) (lf 3424553) (lf 3424553))) (node (node (lf 990879889489084564) (lf 837764095804915756) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128107668906183) (lf 138001997414408) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678076771388835266596) (lf 7969759128750899150860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3318163) (lf 972891880533196880) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298467) (lf 8043699250522946633782) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1130496976098770982) (lf 6376005711) (lf 6376005711)) (node (lf 130307430383788) (lf 7969885233938512265236) (lf 130307430383788) (lf 130307430383788)) (node (lf 1026906483658555403) (lf 7969930296323065118788) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 8486511180285328752694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 138002266718282) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 7969732112650693017622) (lf 958563) (lf 958563))) (node (node (lf 7527046286980775231620) (lf 119853881704459) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 8486484168583169130568) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034163400) (lf 101165404733448) (lf 15034163400) (lf 15034163400)) (node (lf 2105565) (lf 792724804620042272) (lf 2105565) (lf 2105565))) (node (node (lf 5972959253) (lf 8486421093999130017820) (lf 5972959253) (lf 5972959253)) (node (lf 112713432342723) (lf 119853881704534) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 999917870841004040) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 1008900880974118956) (lf 14966841503) (lf 14966841503)) (node (lf 120410416439491) (lf 1130491477332590612) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407277777063) (lf 8781650055176219508748) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539307) (lf 127556503666756) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483101701) (lf 102261695397899) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 918836585679126586) (lf 130303739125925) (lf 130303739125925)) (node (lf 941365585509941392) (lf 130854635348078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 137455464104146) (lf 104465953898518) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 7600842271574581133446) (lf 1117018060974129252) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 137451705688234) (lf 1035940071327039564) (lf 137451705688234) (lf 137451705688234)) (node (lf 122610245001371) (lf 96768163627016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 1071957877122252832) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 8486529214475047567450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 6272568601973985820684) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162443) (lf 127555698245674) (lf 3162443) (lf 3162443))) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140365) (lf 1130525562327777302) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915977) (lf 7305631310497920057364) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473785) (lf 999917876880851032) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1237127) (lf 1008918473160097803) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 8412724206189379584058) (lf 11879702695) (lf 11879702695)) (node (lf 102762974708232082422267924) (lf 96766418583560) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 7674728322658879438870) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 774704903586414620) (lf 3422724115) (lf 3422724115)) (node (lf 860289795624386718) (lf 1008918473831350348) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 114361021104136) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1044953871543894048) (lf 3490073) (lf 3490073))) (node (node (lf 51129237020685) (lf 819749695819005996) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 16845881461) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778806339) (lf 7453205258689818394636) (lf 6778806339) (lf 6778806339)) (node (lf 3490133) (lf 130854635831406) (lf 3490133) (lf 3490133))) (node (node (lf 11611185285) (lf 9150422830154240180278) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301325) (lf 138000521756704) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742821) (lf 972878684514615316) (lf 7315742821) (lf 7315742821)) (node (lf 3473791) (lf 999913479236993104) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155085) (lf 136347495596043) (lf 1155085) (lf 1155085)) (node (lf 11289668611578869858322) (lf 9150503904843137646664) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769431) (lf 127553281097736) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 7305676349792728727578) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3691241495) (lf 837755299711893532) (lf 3691241495) (lf 3691241495)) (node (lf 13624729795) (lf 1035947767908483156) (lf 13624729795) (lf 13624729795)) (node (lf 6376087639) (lf 122058542137352) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 972881984123240484) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 900814489246040108) (lf 1302559) (lf 1302559)) (node (lf 128107668971721) (lf 16846225416) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307497681061) (lf 891809492638416908) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490145) (lf 127557845778520) (lf 3490145) (lf 3490145))) (node (node (lf 1035927981061849222) (lf 981884780365381686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1130514568285077542) (lf 7449731147) (lf 7449731147)) (node (lf 909415) (lf 1044949472692011028) (lf 909415) (lf 909415)) (node (lf 1116978477548142603) (lf 1044953873959813188) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1597573) (lf 100064618512438) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 1035927976967716918) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 16846225584) (lf 6510223433) (lf 6510223433)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 1107989974287310998) (lf 8486511190180933402696) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 136354476007624) (lf 101165807435784) (lf 136354476007624) (lf 136354476007624)) (node (lf 210014640652382) (lf 101166882226208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1261056276323024904) (lf 981870486714220572) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 112713432342661) (lf 123152416637014) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517664) (lf 1071978764487606280) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506497) (lf 7674737338654227218470) (lf 3506497) (lf 3506497))) (node (node (lf 6509830173) (lf 1116987273641623596) (lf 6509830173) (lf 6509830173)) (node (lf 981896882577490058) (lf 1130491477466808342) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 127008828350631) (lf 792716007721582612) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441009) (lf 972886383511928902) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630814725) (lf 918844280247222283) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1008908577555513402) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1130525565549002822) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 936849887629803542) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 126450951569419) (lf 5435957261) (lf 5435957261)) (node (lf 499771) (lf 1008918473160179788) (lf 499771) (lf 499771)) (node (lf 9224371956933029609626) (lf 936839987327189000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 999903581619077152) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 8412724189696705167388) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007083520195) (lf 9150621008329054142554) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709622460577) (lf 7305586270103599759372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 12752191664) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 8486529189186280128556) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114897932) (lf 1130494776270176282) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 7305649324896429572116) (lf 128108541542600) (lf 128108541542600)) (node (lf 3219847) (lf 1071978769453793374) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899020805) (lf 9060401236) (lf 4899020805) (lf 4899020805)) (node (lf 12819226795) (lf 1026922976736215098) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 936825693675814920) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161204) (lf 7674737329858134196246) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161191059) (lf 774704904928591900) (lf 14161191059) (lf 14161191059)) (node (lf 2621472) (lf 9150611993433217990732) (lf 2621472) (lf 2621472)) (node (lf 14832853197) (lf 130853695766536) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 101166882258980) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 8412535047308448284716) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 137999446966280) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789603) (lf 8191102043237306908684) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 972885283463430212) (lf 3490135) (lf 3490135))) (node (node (lf 1026915284114751620) (lf 8043681236124437119030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117504253868195217548) (lf 1130512368859136032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893005) (lf 999903580813770772) (lf 893005) (lf 893005)) (node (lf 136348502523915) (lf 127557845893208) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 81000834017446539126980612) (lf 125353386082390) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12349374612) (lf 1026930672914825288) (lf 12349374612) (lf 12349374612)) (node (lf 8120901719) (lf 96767089754120) (lf 8120901719) (lf 8120901719)) (node (lf 1121531562716496056) (lf 8781415875692177211418) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 819742003734659206) (lf 900805693153017884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 1035951066443415636) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 909834881834975240) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 7969930278730879074340) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 8486403088396713525292) (lf 2080595991) (lf 2080595991)) (node (lf 1044953874766045382) (lf 1130491476795719692) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108474179749) (lf 882806691430170636) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391845) (lf 107764891713604) (lf 3391845) (lf 3391845))) (node (node (lf 19864535048) (lf 100062672355382) (lf 19864535048) (lf 19864535048)) (node (lf 14027448523) (lf 138001058709546) (lf 14027448523) (lf 14027448523)) (node (lf 7449960527) (lf 6272586621870053474326) (lf 7449960527) (lf 7449960527)) (node (lf 900814488306286603) (lf 8191327255104513048646) (lf 900814488306286603) (lf 900814488306286603))))) (node (node (node (node (lf 1204363) (lf 100064887128118) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 8412616119798322495546) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123709085573325) (lf 16846225592) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 101166882144278) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 123152416636939) (lf 1433739) (lf 1433739)) (node (lf 16644513974) (lf 9150611991234194735176) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287955625001034) (lf 936836688792256520) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018081) (lf 1071953479075741728) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 85769021194268) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 1117018059967332438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212121) (lf 792714907673067532) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342661) (lf 1044953871946547238) (lf 3342661) (lf 3342661))) (node (node (lf 123705863954589) (lf 1035922479141011500) (lf 123705863954589) (lf 123705863954589)) (node (lf 51132727140427) (lf 138000521674774) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870068535266394310) (lf 7969669061156398088212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539313) (lf 936859785516154954) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074183301) (lf 1008916276754251848) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 981886979388653626) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1130525565817438282) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1071957876451164182) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 136348502524010) (lf 10805715085) (lf 10805715085)) (node (lf 499741) (lf 1117004865827684428) (lf 499741) (lf 499741)) (node (lf 6510321755) (lf 882798990016725000) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 7969876233336327274528) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 8486529180390187106332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035937878814244998) (lf 9150612004428334268512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8302034753247350751392) (lf 6272586616372495335436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490125) (lf 118759605272664) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 1130511268944838682) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 7305658332095684329492) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441021) (lf 127556503715908) (lf 3441021) (lf 3441021)))) (node (node (node (lf 106507) (lf 123154631229524) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1116994970223198266) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 747678904554258440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956299993) (lf 8191291199919214952470) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 945840594210685075) (lf 8043600157037493141532) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 5033730115) (lf 119852807929940) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 114361557975048) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 909823892758544420) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 837764094328520748) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125765) (lf 16845832200) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 999907980739330118) (lf 3473755) (lf 3473755))) (node (node (lf 6912663591) (lf 900819988146356278) (lf 6912663591) (lf 6912663591)) (node (lf 8707854109071898083468) (lf 138001461313572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 7453367392674450538516) (lf 7315497005) (lf 7315497005)) (node (lf 918820090991050763) (lf 7674737355146901635140) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 112711552868493) (lf 7114244107) (lf 112711552868493) (lf 112711552868493)) (node (lf 1396180759362289702) (lf 981894675970048072) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526426865737) (lf 891795194289242120) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 936853186433122330) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 8486403079600620503068) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042021443) (lf 125351439925332) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269373598) (lf 936857579513495560) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277107) (lf 8781415882289246978086) (lf 3277107) (lf 3277107))) (node (node (lf 10805829783) (lf 918828887755554860) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 96766419443724) (lf 58829979623499) (lf 58829979623499)) (node (lf 1044961022799544484) (lf 891817189219811340) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3539301) (lf 118760007991384) (lf 3539301) (lf 3539301))) (node (node (lf 58827831894059) (lf 100062672371766) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1130517867088445482) (lf 13893198023) (lf 13893198023)) (node (lf 16040706222) (lf 828750302432985110) (lf 16040706222) (lf 16040706222)) (node (lf 981879282806915079) (lf 1044953874765119568) (lf 981879282806915079) (lf 981879282806915079)))))) (node (node (node (node (node (lf 548883) (lf 1035922479140667403) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 981884781439172662) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 16845881520) (lf 16040845519) (lf 16040845519)) (node (lf 202317522370640) (lf 8191075027137100775446) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 6346382602072256233604) (lf 1026940568519524363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 1117002666804428872) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 720660604922314760) (lf 8120967257) (lf 8120967257)) (node (lf 2056429) (lf 792723705108398112) (lf 2056429) (lf 2056429))) (node (node (lf 5972959255) (lf 8043699236229295472668) (lf 5972959255) (lf 5972959255)) (node (lf 55531042021381) (lf 1008926169741606998) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690051153) (lf 972891874627551240) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473723) (lf 1071953479478394918) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 1130514566540247052) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208400242012121219110) (lf 8191246158425383026700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 909834889216999492) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 102260353220619) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 8043699252721969889338) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 138002669486160) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 999895884366594070) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 125351439925255) (lf 1433759) (lf 1433759)) (node (lf 1414163272303001626) (lf 981896874993287244) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610379350171) (lf 882795691481792520) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 972878685319921696) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 85769021210652) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 8486511200076538052698) (lf 1630279) (lf 1630279)) (node (lf 141302345490641) (lf 7674512144379207122956) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 972874287944499242) (lf 3342663) (lf 3342663))) (node (node (lf 123156108132496) (lf 8486484153190006341676) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132727140421) (lf 1130512368188047382) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 792721505279803412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408249) (lf 999913478834339920) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 112155958018059) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 8486484160886587736122) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 127558247948382) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 1071961174986047510) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 7379472334386467536924) (lf 14027202705) (lf 14027202705)) (node (lf 105015844192414) (lf 9150566957436944203852) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321741) (lf 107763951239176) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 1044946174962384928) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521691) (lf 1116978477548781596) (lf 51129505521691) (lf 51129505521691)) (node (lf 48933166964805) (lf 1117018059967381604) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859683) (lf 8781343810401557757964) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 111063426531402) (lf 3391829) (lf 3391829))) (node (node (lf 11611185315) (lf 8264979114614571089974) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301381) (lf 1130534358689366042) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164155175485482) (lf 127555161194516) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3383707) (lf 972888582937837642) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 7114227723) (lf 1269899) (lf 1269899)) (node (lf 11879694480) (lf 8412634141893413404744) (lf 11879694480) (lf 11879694480)) (node (lf 66526426882133) (lf 891794094777597960) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 855771900465643546) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85771907383428) (lf 837755298235498524) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 136347495612500) (lf 13624713411) (lf 13624713411)) (node (lf 6510338135) (lf 107764890763272) (lf 6510338135) (lf 6510338135)) (node (lf 3457321) (lf 891813892295540772) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489084556) (lf 9150422824656682041388) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119311039013061) (lf 138002265882632) (lf 119311039013061) (lf 119311039013061)) (node (lf 13134604257418382180388) (lf 8191120057635816423436) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375457) (lf 127557308907600) (lf 3375457) (lf 3375457))) (node (node (lf 127005875364007) (lf 8265060179407863906358) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 138000521805862) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1044943975133790228) (lf 1957999) (lf 1957999)) (node (lf 1035913683047514123) (lf 8191291225207982391364) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 1008906379203444790) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 138002669371472) (lf 5436448841) (lf 5436448841)) (node (lf 958547) (lf 1044925283570057238) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590002182) (lf 119856096428122) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 981894677043822664) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644833497) (lf 909811792090447880) (lf 16644833497) (lf 16644833497)) (node (lf 1941725) (lf 828753601639006240) (lf 1941725) (lf 1941725))) (node (node (lf 5972860937) (lf 918820093004709916) (lf 5972860937) (lf 5972860937)) (node (lf 125907571876035) (lf 1117012562409111638) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332555735073) (lf 127557845057544) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408193) (lf 972878685722574886) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 1026915279752036396) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 138000521658388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288199) (lf 5903633724897170210836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 1071964475802632260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 102263910383674) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 9150503897146556252218) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 138004682752110) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991349) (lf 882806692101259286) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 137451705688218) (lf 112157300260940) (lf 137451705688218) (lf 137451705688218)) (node (lf 120410684874907) (lf 101166210138120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 882809991307231264) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 8486484144393913319452) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217821735768226848774) (lf 1026940568922259546) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 792716007184711692) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195211) (lf 972881984525893674) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 8486511174787770613804) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947140) (lf 1130534358420930582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 7969714097152671875092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506553) (lf 127557845844056) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1368199) (lf 1035940071326973963) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 8486511182484352008250) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 101164465094664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 7969876227838769135638) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 2621500) (lf 9150593979034708475980) (lf 2621500) (lf 2621500)) (node (lf 6241755165) (lf 118759067680776) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 1044957170078826528) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280084) (lf 819749695953223724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 137998641561608) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181492323) (lf 1044923083875680268) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 891820490170613828) (lf 3539285) (lf 3539285))) (node (node (lf 15369347237) (lf 7527172402059630149686) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323533) (lf 138001058627616) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 127555698065428) (lf 7315742797) (lf 7315742797)) (node (lf 3506559) (lf 127557309022288) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42334217805837) (lf 119855827861590) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491669) (lf 109956934828104) (lf 12416491669) (lf 12416491669)) (node (lf 6510288983) (lf 693636807732150280) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315186392) (lf 7453250302382673575962) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5838725143) (lf 9150422815860589019164) (lf 5838725143) (lf 5838725143)) (node (lf 14161600707) (lf 119853881704532) (lf 14161600707) (lf 14161600707)) (node (lf 6376054863) (lf 15570812936) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 1071961175925571620) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 8043681230626878980140) (lf 2214846491) (lf 2214846491)) (node (lf 972891882211819716) (lf 138004682096648) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 125909316706469) (lf 909823891147931660) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 1071975470382039128) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652230) (lf 1008906378532257846) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 1130517866820010022) (lf 6375989319) (lf 6375989319)) (node (lf 909391) (lf 8191327227616722354196) (lf 909391) (lf 909391)) (node (lf 819749699241558060) (lf 7969930297422576746566) (lf 819749699241558060) (lf 819749699241558060))))) (node (node (node (node (lf 1204359) (lf 100064618528822) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1116992771199942710) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 138004682637422) (lf 6510223377) (lf 6510223377)) (node (lf 974899) (lf 1044926383081701398) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 1107986675685179542) (lf 1008916274808094792) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 104464342319112) (lf 1794139) (lf 1794139)) (node (lf 25636552814) (lf 104465417109536) (lf 25636552814) (lf 25636552814))) (node (node (lf 1261056276323008520) (lf 1008892084881096732) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 125907571875973) (lf 1117015860944044118) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600452128) (lf 130857453862920) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522881) (lf 7969885243834116915238) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 981879282807259180) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 1130493676490096662) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135805726941351) (lf 828744804740546580) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457393) (lf 999907981276201030) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 109956800512011) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1026922976333430842) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1130534361642156102) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 972878684648833046) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 4094124077) (lf 1026932871938097228) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 127554489204744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 127556100816928) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 8486511165991677591580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127007486189767) (lf 1117012562409242714) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345441441) (lf 7453160222693544607756) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375437) (lf 107764488994884) (lf 3375437) (lf 3375437))) (node (node (lf 11476967587) (lf 1026915280154820652) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 1130496975293464602) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 7674584206371291693076) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375485) (lf 130857454469230) (lf 3375485) (lf 3375485)))) (node (node (node (lf 139273) (lf 5772050443) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 9150611983537613340730) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 127552744161288) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 8191246163922941165590) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 21475328032) (lf 1035940071595622476) (lf 21475328032) (lf 21475328032)) (node (lf 14832853149) (lf 12752191496) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 104465417142308) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 819749697295401004) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852041) (lf 137999849668616) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007363) (lf 1044926382410612748) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 127556503601220) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 8265042165009354391606) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1130517866417356832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892973) (lf 127556100718612) (lf 892973) (lf 892973)) (node (lf 774704900767711243) (lf 1071975471321563224) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 81000834017453136196747268) (lf 125351037157387) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1343636) (lf 1035937872303784008) (lf 1343636) (lf 1343636)) (node (lf 53332287332425) (lf 101165136265224) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 104465953931290) (lf 2056411) (lf 2056411))) (node (node (lf 86871553228934) (lf 8043681221830785957916) (lf 86871553228934) (lf 86871553228934)) (node (lf 8338874188302428700867) (lf 123152416637012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 936856480001851400) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 1044953871812329508) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 900814490588217388) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766045380) (lf 1130493675819008012) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 130307497435301) (lf 909828289194442764) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424613) (lf 108864403341382) (lf 3424613) (lf 3424613))) (node (node (lf 19864518664) (lf 1116992771199762486) (lf 19864518664) (lf 19864518664)) (node (lf 14027448519) (lf 138001461362730) (lf 14027448519) (lf 14027448519)) (node (lf 7449960495) (lf 855768601662275606) (lf 7449960495) (lf 7449960495)) (node (lf 94567060373548) (lf 1044953874094030918) (lf 94567060373548) (lf 94567060373548))))) (node (node (node (node (lf 1335435) (lf 1116992772206690358) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 8486403096093294919738) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123709085573321) (lf 138004682702958) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651122103079349665842) (lf 104465417027606) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695883) (lf 123154631311456) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 1035937872572366920) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 972865486348091400) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249009888) (lf 104465953980448) (lf 17249009888) (lf 17249009888))) (node (node (lf 50031738740763) (lf 1116978477548601372) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 126450951569494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 828743704692031500) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211591) (lf 8781623047872106397734) (lf 3211591) (lf 3211591))) (node (node (lf 123705863938193) (lf 94565114232876) (lf 123705863938193) (lf 123705863938193)) (node (lf 59928820162635) (lf 138001058545686) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266394278) (lf 1044917586854330388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359091) (lf 999910180299456586) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 1026930672914726923) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1026922976333447226) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 1130534361910591562) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 891817189890899990) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 136347495776267) (lf 11879456909) (lf 11879456909)) (node (lf 4094009373) (lf 8265123241897275113548) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 909820588183601160) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8191237162221244547104) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 1026906484061798428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177416278150) (lf 1035951066711900256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445746397716005191840) (lf 792718206208000012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178833) (lf 122058140155998) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 1116987273641803820) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 1130512368456482842) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535475786) (lf 7674593213570546450452) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473789) (lf 1071964476205285444) (lf 3473789) (lf 3473789)))) (node (node (node (lf 221195) (lf 125353386082388) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 918844280784126024) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511405016791359471638) (lf 96766955520008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956299961) (lf 8191327228716233981974) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 123151745466452) (lf 5033746499) (lf 5033746499)) (node (lf 1008927827197264028) (lf 118759604551688) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3211559) (lf 972874287541846052) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682645) (lf 837764094462738476) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147973) (lf 12751642632) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930162274341) (lf 7305676342096147333132) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490139) (lf 127556637818950) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952352403462) (lf 9150485880549023481910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1130512369127571492) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 7674728321559367811092) (lf 15906676941) (lf 15906676941)) (node (lf 85767678558219) (lf 7969885260326791331908) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 95118293049477) (lf 136348502523990) (lf 95118293049477) (lf 95118293049477)) (node (lf 1396180759362289686) (lf 1008916274136924232) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 5973385289) (lf 936831191234035720) (lf 5973385289) (lf 5973385289)) (node (lf 892989) (lf 999903581216423962) (lf 892989) (lf 892989))) (node (node (lf 2214780949) (lf 900805694495195164) (lf 2214780949) (lf 2214780949)) (node (lf 46734412161093) (lf 1117018059967332436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708908190) (lf 972886377069330440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 101166882275366) (lf 3359031) (lf 3359031))) (node (node (lf 12819112095) (lf 8043699245025388494892) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 138000521592844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062975421309026468) (lf 909831587729326092) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424615) (lf 122058542874718) (lf 3424615) (lf 3424615))) (node (node (lf 90067113590792198824411146) (lf 1116992771199778870) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1130525563669954602) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 855771900197208086) (lf 131407076245678) (lf 131407076245678)) (node (lf 981879282806915083) (lf 1044957173836922968) (lf 981879282806915083) (lf 981879282806915083)))))) (node (node (node (node (node (lf 548899) (lf 94565113888779) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 9150566945342316298294) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 138001864065092) (lf 1712209) (lf 1712209)) (node (lf 24696946768) (lf 1044923084546768918) (lf 24696946768) (lf 24696946768))) (node (node (lf 7526974222789667537028) (lf 1035947770123173978) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 765696601867108360) (lf 8120901705) (lf 8120901705)) (node (lf 2056413) (lf 7969732118148251156512) (lf 2056413) (lf 2056413))) (node (node (lf 5972877321) (lf 8265060165114212745244) (lf 5972877321) (lf 5972877321)) (node (lf 97926090784102505085681668) (lf 1026940568519524438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 999913472794427400) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 104465954029606) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 94563772039212) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 1130517865075179532) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608643271) (lf 7969903243938975268876) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457387) (lf 936856486981271620) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 981886979388424203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 8265060181606887161914) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322191048) (lf 138003609010270) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 127555161210902) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 125351439925259) (lf 1695903) (lf 1695903)) (node (lf 1414163272302936090) (lf 1008918473160163404) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610245066955) (lf 972867685371379720) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 999900283084193824) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 1116978477548617756) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687883331) (lf 1008926170412744794) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025113761) (lf 5682272791614206427148) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457353) (lf 104465954062378) (lf 3457353) (lf 3457353))) (node (node (lf 123156108116112) (lf 981879283881033772) (lf 123156108116112) (lf 123156108116112)) (node (lf 59928820162629) (lf 1130514567211335702) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835916005) (lf 828750302298767380) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424633) (lf 127557308973136) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 981896878013235276) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 981886980462428218) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 666609712007053320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 7305793441184017317910) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 1204243) (lf 1204243)) (node (lf 105015844126878) (lf 8412724216084984234060) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321693) (lf 108863462883336) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 8191291205416773091360) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 6863008545114027376684) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1117019159479009382) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040483) (lf 6272613637970259607564) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 118760007925848) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 8486340043499488362550) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 1130494776672829472) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 104465953882132) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 1071967774740168778) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1400971) (lf 9329000532) (lf 1400971) (lf 1400971)) (node (lf 11879678096) (lf 8486421118188385828936) (lf 11879678096) (lf 11879678096)) (node (lf 5973401685) (lf 936830091722391560) (lf 5973401685) (lf 5973401685)) (node (lf 141303956185273) (lf 828755800259641370) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 8043618171436002656284) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1008926169741606996) (lf 14161584323) (lf 14161584323)) (node (lf 6510338127) (lf 108864402407432) (lf 6510338127) (lf 6510338127)) (node (lf 3522857) (lf 936849888569327652) (lf 3522857) (lf 3522857))) (node (node (lf 990878240020267148) (lf 7527172396562072010796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035269) (lf 138003205521416) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474425541) (lf 104465416945676) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408225) (lf 1071971072335528016) (lf 3408225) (lf 3408225))) (node (node (lf 819750800901554310) (lf 8486421108292781178934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 138001461329958) (lf 5302214727) (lf 5302214727)) (node (lf 7449960551) (lf 7674755343157132083220) (lf 7449960551) (lf 7449960551)) (node (lf 85769020735499) (lf 1044949475913236548) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 1204357) (lf 900819990092513334) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 8486529194683838267446) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6510223437) (lf 138003608895582) (lf 6510223437) (lf 6510223437)) (node (lf 958515) (lf 792724803948953622) (lf 958515) (lf 958515))) (node (node (lf 1187979) (lf 1117012563415990362) (lf 1187979) (lf 1187979)) (node (lf 855785096552431766) (lf 9150566955237920948296) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16644776136) (lf 747685501624123400) (lf 16644776136) (lf 16644776136)) (node (lf 140754267504860) (lf 7969741125347505913888) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5972959241) (lf 9150503880653881835548) (lf 5972959241) (lf 5972959241)) (node (lf 125907840311491) (lf 1026943867054456918) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 1071975465952673800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 972881984257458214) (lf 3440961) (lf 3440961))) (node (node (lf 270367) (lf 1035922479140995116) (lf 270367) (lf 270367)) (node (lf 927853687049044106) (lf 138001461182484) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608413863) (lf 6051207677487115059220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375473) (lf 909835988728627270) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 1116994970222805003) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 102260353433658) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 1130514570432561222) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958565) (lf 891813891356016662) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 1126004372998013082) (lf 1117004865827668044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 882796790993436680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 936853186835775520) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 981870487788011548) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821735768159698950) (lf 9150612001129799385178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 828744804203675660) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244363) (lf 1071961176328224810) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 1008900881645305900) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947084) (lf 1130491477735243802) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425608) (lf 1044923084412551188) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539321) (lf 1071975470918910040) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 112157300195339) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1008908578226700346) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400518164) (lf 882782497342062600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 8191237156723686408214) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 8264916049926136627228) (lf 10134659219) (lf 10134659219)) (node (lf 21475328032) (lf 8486529206778466173004) (lf 21475328032) (lf 21475328032)) (node (lf 105180088500219139439820828) (lf 122057602613256) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195163) (lf 792724804888477732) (lf 3195163) (lf 3195163))) (node (node (lf 85837127663781805736280076) (lf 8043600165833586163756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933703852101) (lf 137998775795720) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504023779) (lf 1044925282898968588) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 909834888680128580) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565637) (lf 900819986669961270) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 138001461280800) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742765) (lf 882809990501924884) (lf 7315742765) (lf 7315742765)) (node (lf 3539327) (lf 1071971073275052112) (lf 3539327) (lf 3539327)))) (node (node (node (lf 80999653353768227677749252) (lf 123154362794070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1507492) (lf 981894675970031688) (lf 1507492) (lf 1507492)) (node (lf 66526426882121) (lf 720658405899026440) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 7674611231267590848538) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838921751) (lf 7527172387765978988572) (lf 5838921751) (lf 5838921751)) (node (lf 15235342531) (lf 1117012562409111636) (lf 15235342531) (lf 15235342531)) (node (lf 6376054815) (lf 130854635290632) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 7674737337554715590692) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 8265042159511796252716) (lf 2214846487) (lf 2214846487)) (node (lf 1044949476249747652) (lf 1130485979237498892) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307766132933) (lf 972874285931233292) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539297) (lf 1071978768916922462) (lf 3539297) (lf 3539297))) (node (node (lf 2617548809) (lf 1026920777310175286) (lf 2617548809) (lf 2617548809)) (node (lf 7449731143) (lf 1130534359494672422) (lf 7449731143) (lf 7449731143)) (node (lf 909359) (lf 1044953870738587668) (lf 909359) (lf 909359)) (node (lf 837764092583575563) (lf 8191291226307494019142) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1335431) (lf 1008906381149601846) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 900822185827434554) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553310987325458780586000) (lf 138002266783818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 792727002972241942) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 1035951066443415563) (lf 1695889) (lf 1695889)) (node (lf 1107989974220062870) (lf 9150593976835685220424) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52233044189259) (lf 882793492458504200) (lf 52233044189259) (lf 52233044189259)) (node (lf 25636552798) (lf 972874287273410592) (lf 25636552798) (lf 25636552798))) (node (node (lf 1269787) (lf 1026906483659014172) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 1035953265466703958) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738332016672) (lf 5534689831825006821388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 1008900880974135340) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 855766402504769556) (lf 131407143297191) (lf 131407143297191)) (node (lf 3482023) (lf 127556637884486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 109960223178824) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 102261695610938) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1130517869235929162) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 999900282413105174) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1117019159478976523) (lf 5435957257) (lf 5435957257)) (node (lf 4094124061) (lf 1035940071327055948) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 96768432095240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 7305793446681575456800) (lf 3326221) (lf 3326221))) (node (node (lf 8043492070650799079562) (lf 1008892085552283676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 927851487757353094) (lf 8486529217773582450784) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 141302345375905) (lf 7674521151578461880332) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391821) (lf 108864000622662) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 9150611975841031946284) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 138000521707546) (lf 121510062301387) (lf 121510062301387)) (node (lf 136355080093896) (lf 792724803814735892) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391869) (lf 891820491110137924) (lf 3391869) (lf 3391869)))) (node (node (node (lf 598025) (lf 119855827861588) (lf 598025) (lf 598025)) (node (lf 12819226791) (lf 1035930175990972474) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 675621309442588680) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307144792) (lf 7674755344256643710998) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161207443) (lf 7379517370382741323804) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 107764488110088) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 882802294994272292) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 7379535393577343860780) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101460473106039078920) (lf 11812118536) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15504007331) (lf 828755799320117260) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 936857585956028486) (lf 3391835) (lf 3391835))) (node (node (lf 3691307043) (lf 8412616117599299239990) (lf 3691307043) (lf 3691307043)) (node (lf 8707854109071898132620) (lf 1130534359092019232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 1071961174851829780) (lf 7315693645) (lf 7315693645)) (node (lf 819740897712504843) (lf 1071978769856446558) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 95118293082253) (lf 126452897726550) (lf 95118293082253) (lf 95118293082253)) (node (lf 12349374612) (lf 109958277005384) (lf 12349374612) (lf 12349374612)) (node (lf 66526963769429) (lf 104463671148552) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 909828290133966874) (lf 2056379) (lf 2056379))) (node (node (lf 100065692762246) (lf 8265042150715703230492) (lf 100065692762246) (lf 100065692762246)) (node (lf 1613893) (lf 1117015860944044116) (lf 1613893) (lf 1613893)) (node (lf 123160269373646) (lf 972885277557686280) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506477) (lf 8781623046772594769956) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 9150485875051465343020) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 1062977070778040516) (lf 936849886958714892) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457381) (lf 111063426596938) (lf 3457381) (lf 3457381))) (node (node (lf 1400875) (lf 1008906378532274230) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1130512369530224682) (lf 14966989007) (lf 14966989007)) (node (lf 16040902862) (lf 6125039690877872898070) (lf 16040902862) (lf 16040902862)) (node (lf 94563637493771) (lf 1044957172628963398) (lf 94563637493771) (lf 94563637493771))))) (node (node (node (node (lf 1597579) (lf 1116992771199516683) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 900822187169611834) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556937) (lf 138001864179780) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 891809493309505558) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 33539064422427) (lf 9150620998433449492552) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955624935450) (lf 999887084514967560) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195139) (lf 882806692772347936) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 981870486714236956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026930679425286276) (lf 1117019159478976598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179345) (lf 855765302456254476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 1071984265803972646) (lf 3227975) (lf 3227975))) (node (node (lf 88521290514576) (lf 1116987273641639980) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535388921869) (lf 104463671926806) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 6272586620770541846548) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391859) (lf 127556906319946) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 109960491778120) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1035930175722405946) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 1130525566220091472) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 972881983183716374) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 136348770959466) (lf 14026940557) (lf 14026940557)) (node (lf 105015911309487) (lf 8412697194487219961932) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 1071950177184858120) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 1044942876427452448) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 9150621011627589025888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746397716005126304) (lf 855768600991186956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211601) (lf 15570763952) (lf 3211601) (lf 3211601))) (node (node (lf 1017906985415508131) (lf 7379535399074901999670) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 130305886871749) (lf 909811794976522266) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164705535475754) (lf 891809493175287828) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506557) (lf 972886383914582086) (lf 3506557) (lf 3506557)))) (node (node (node (lf 352267) (lf 126452897726548) (lf 352267) (lf 352267)) (node (lf 11879694508) (lf 918844280918343752) (lf 11879694508) (lf 11879694508)) (node (lf 1777753) (lf 101165002031112) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 1044953870872805398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5704491029) (lf 8486322014807327686684) (lf 5704491029) (lf 5704491029)) (node (lf 5570650179) (lf 125351037157460) (lf 5570650179) (lf 5570650179)) (node (lf 1826911) (lf 122058139484168) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 127555161325604) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 8264979109117012951084) (lf 121506572181645) (lf 121506572181645)) (node (lf 119311039013063) (lf 16845881352) (lf 119311039013063) (lf 119311039013063)) (node (lf 13134604257418382426180) (lf 7453250294686092181516) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178845) (lf 127556906254410) (lf 3178845) (lf 3178845))) (node (node (lf 100617059360931) (lf 918834385179476022) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465227) (lf 1130514568150859812) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 7969876226739257507860) (lf 15906676909) (lf 15906676909)) (node (lf 981870486713761803) (lf 8191246189211708604484) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 112710479093893) (lf 136347495612427) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091751) (lf 1026930672914841672) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 972859988789870600) (lf 8120901717) (lf 8120901717)) (node (lf 761917) (lf 7674755346455666966554) (lf 761917) (lf 761917))) (node (node (lf 1543675913) (lf 9150485866255372320796) (lf 1543675913) (lf 1543675913)) (node (lf 55530505183301) (lf 126450951569492) (lf 55530505183301) (lf 55530505183301)) (node (lf 123160269275294) (lf 999907975236206600) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 891809494383247398) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 8265060173910305767468) (lf 14966595743) (lf 14966595743)) (node (lf 99740291179273090748661770) (lf 138001461116940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062977070777794724) (lf 972881982512627724) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457383) (lf 15570813112) (lf 3457383) (lf 3457383))) (node (node (lf 90068884478223274941366282) (lf 8265123229802647207990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130534359763107882) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 7231844335302459260950) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008900880973791243) (lf 1071984269159415896) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274648551468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 8412724203990356328502) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465229) (lf 138001998282822) (lf 5436465229) (lf 5436465229)) (node (lf 974965) (lf 792723704437309462) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 1035947767908483083) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669463) (lf 8412697192288196706376) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 96767358222344) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 1044925284241145888) (lf 2105581) (lf 2105581))) (node (node (lf 2214764553) (lf 8412634117704157593628) (lf 2214764553) (lf 2214764553)) (node (lf 97926681079912863791333380) (lf 1035947767908483158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 127557308121096) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 981879282807242796) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1130485979774369812) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643239) (lf 8781623033578455236620) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506539) (lf 972885284000301124) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 1035930175722176523) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 8486421110491804434490) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 16846225598) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 1071953478404653078) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 125353654567012) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 1026932871938080844) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 127554354970632) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 127555698163744) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 8265123215508996046876) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490593) (lf 6124994649384040972300) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490121) (lf 999900283755282474) (lf 3490121) (lf 3490121))) (node (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1130517865746268182) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659657) (lf 855771900062990356) (lf 128108608659657) (lf 128108608659657)) (node (lf 3449251) (lf 1071971072872398928) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 981896874993221643) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 9150566947541339553850) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 693631310173929480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 7453367393773962166294) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 774704903452196892) (lf 1812111379) (lf 1812111379)) (node (lf 105015575691422) (lf 8486511192379956658252) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820749) (lf 111062486171656) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 8191327234213792120864) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 7379517379178834346028) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852103) (lf 137998776573974) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181475939) (lf 855771899526119436) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 15570813104) (lf 3473749) (lf 3473749))) (node (node (lf 15369281699) (lf 837769593363054646) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 1130496975696117792) (lf 114912724033677) (lf 114912724033677)) (node (lf 893035) (lf 891813891221798932) (lf 893035) (lf 893035)) (node (lf 3441023) (lf 972891881472720976) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1663115) (lf 136348502523988) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 918844282260521032) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 972858889278226440) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956054201) (lf 7231889373497756303386) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3691175955) (lf 8264979100320919928860) (lf 3691175955) (lf 3691175955)) (node (lf 15235326147) (lf 1026940568519524436) (lf 15235326147) (lf 15235326147)) (node (lf 6510338079) (lf 118760007204872) (lf 6510338079) (lf 6510338079)) (node (lf 3195179) (lf 1071957877390688292) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489035404) (lf 900814489111822380) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128107668906181) (lf 138003608223752) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474425509) (lf 882802293383659532) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440993) (lf 999917876343980120) (lf 3440993) (lf 3440993))) (node (node (lf 1035923583015338118) (lf 100061330178102) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1130511269750145062) (lf 6375989323) (lf 6375989323)) (node (lf 909419) (lf 7969930269934786052116) (lf 909419) (lf 909419)) (node (lf 1116978478555529244) (lf 8191327254005001420868) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1335429) (lf 918834388602028086) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 1026920777712959542) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448785) (lf 15570698357) (lf 5436448785) (lf 5436448785)) (node (lf 974947) (lf 828753600967917590) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 1117012562409111563) (lf 1187975) (lf 1187975)) (node (lf 1107989974287311014) (lf 8412724213885960978504) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136354476007624) (lf 96767760924680) (lf 136354476007624) (lf 136354476007624)) (node (lf 7986864223) (lf 7453250305681208459296) (lf 7986864223) (lf 7986864223))) (node (node (lf 1261056276323024916) (lf 85767679016988) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 125907840344261) (lf 1035951066443415638) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 127558247759880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 1071961176059789350) (lf 3473729) (lf 3473729))) (node (node (lf 270365) (lf 94565114216492) (lf 270365) (lf 270365)) (node (lf 981897982156300426) (lf 1130488178931875862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407143526567) (lf 6124994653782087483412) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408241) (lf 936857586492899398) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 1116994971498381370) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 981886979388637242) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 1130517868967493702) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958549) (lf 909828289865531414) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 126452897759334) (lf 2214731789) (lf 2214731789)) (node (lf 137451504222362) (lf 981896874993303628) (lf 137451504222362) (lf 137451504222362)) (node (lf 9224371956933029675162) (lf 891803990382395400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 972881983854805024) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 9150566931048665137180) (lf 120409073901723) (lf 120409073901723)) (node (lf 113812943986883) (lf 1035947768177016922) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345441489) (lf 7231799293808627335180) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260747) (lf 7969903260431649685546) (lf 3260747) (lf 3260747))) (node (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 100344827939107644646129676) (lf 1130493676758532122) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080093924) (lf 792723704303091732) (lf 136355080093924) (lf 136355080093924)) (node (lf 3187075) (lf 127558248497246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73733) (lf 1117004866834595916) (lf 73733) (lf 73733)) (node (lf 11745452199) (lf 9150593969139103825978) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 909804095508938760) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264583256) (lf 1044942875756363798) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 10403094675) (lf 10403094675)) (node (lf 21475328032) (lf 1026932872340865100) (lf 21475328032) (lf 21475328032)) (node (lf 15101305051) (lf 15570698248) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 8781415881189735350308) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663780156267462668) (lf 8264961094718503436332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120437257) (lf 137999044263944) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789635) (lf 7969741114352389636108) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 936856486444400708) (lf 3424599) (lf 3424599))) (node (node (lf 15369281669) (lf 900819986804178998) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132676) (lf 1130511269347491872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893029) (lf 972881983049498644) (lf 893029) (lf 893029)) (node (lf 109960223064075) (lf 999917877283504216) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 81000833945388945089052676) (lf 123151745466379) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1507476) (lf 1008916274136907848) (lf 1507476) (lf 1507476)) (node (lf 5973401673) (lf 747680004065902600) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315055288) (lf 7969759136447480545306) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84023517546408279781031942) (lf 900805693018800156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 1026943867054456916) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 891820483057057800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 7969885242734605287460) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 8412616112101741101100) (lf 6375612447) (lf 6375612447)) (node (lf 1044953874296258756) (lf 693631316280950796) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307766132901) (lf 127555161128972) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375461) (lf 130857454403694) (lf 3375461) (lf 3375461))) (node (node (lf 19864535076) (lf 1035927976699134006) (lf 19864535076) (lf 19864535076)) (node (lf 7449862223) (lf 138000521838634) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 8781650059574266019860) (lf 7449960551) (lf 7449960551)) (node (lf 900814492534374444) (lf 1044949476047454278) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1597575) (lf 1008906378532012043) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 8265042167208377647162) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 138002669437008) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 828755799991205910) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 123154362876000) (lf 1302667) (lf 1302667)) (node (lf 16711622839) (lf 1026930673317609544) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 891800691847462920) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636487262) (lf 127555161292832) (lf 25636487262) (lf 25636487262))) (node (node (lf 50029725442067) (lf 1035913683047972892) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026932878649893058) (lf 125351439925334) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944727638820388896) (lf 5903624713299868942348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227973) (lf 1044949473899970598) (lf 3227973) (lf 3227973))) (node (node (lf 794657) (lf 1026915279752052780) (lf 794657) (lf 794657)) (node (lf 44535388921925) (lf 1130496975025029142) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805189808295) (lf 7674521155976508391444) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506545) (lf 1071965575314260038) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221601413) (lf 109960491614280) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 1116994970223018042) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933395) (lf 999910175803162698) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 127555698081814) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 1117019160754192486) (lf 5436088337) (lf 5436088337)) (node (lf 499757) (lf 112157300277324) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 101166478606344) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 7674728328156437577760) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 9150593952646429409308) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8486430125394151096454) (lf 1026943867457142880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191888) (lf 8781325796003048243212) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457357) (lf 114361558761552) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 1035922479409578028) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 138001461231642) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355080077512) (lf 828753600833699860) (lf 136355080077512) (lf 136355080077512)) (node (lf 3416479) (lf 972885284402954308) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 123154362794068) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 9150620990736868098106) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 720657306387382280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956300009) (lf 7969930271034297679894) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161240211) (lf 819740899725983772) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 1117004865827848268) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 108863999754248) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 891809494249029668) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 7527109346167288709164) (lf 121506572230805) (lf 121506572230805)) (node (lf 114912455614661) (lf 16845766664) (lf 114912455614661) (lf 114912455614661)) (node (lf 1035953273856082082) (lf 855777397084340236) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440987) (lf 972886382975057990) (lf 3440987) (lf 3440987))) (node (node (lf 3691372583) (lf 8486403093894271664182) (lf 3691372583) (lf 3691372583)) (node (lf 8707854107422429315212) (lf 138000521789476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 7305793440084505690132) (lf 7315693613) (lf 7315693613)) (node (lf 900805696441352220) (lf 130857454518382) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 112710479126669) (lf 126450683002891) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 1117002666804412488) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 882787994900283400) (lf 6510288981) (lf 6510288981)) (node (lf 958525) (lf 936849887898239002) (lf 958525) (lf 958525))) (node (node (lf 100066162565254) (lf 8412616103305648078876) (lf 100066162565254) (lf 100066162565254)) (node (lf 55530236715075) (lf 1035953265466703956) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926708908190) (lf 127556502716424) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 1071984265669754916) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 918828887621337132) (lf 10805829787) (lf 10805829787)) (node (lf 50032947060803) (lf 1130496974353940492) (lf 50032947060803) (lf 50032947060803)) (node (lf 1062977070778040484) (lf 127555697999884) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3506533) (lf 114361961480272) (lf 3506533) (lf 3506533))) (node (node (lf 58827831877675) (lf 1035927976699150390) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 1130514568553513002) (lf 16040730831) (lf 16040730831)) (node (lf 16040902830) (lf 792721505414021142) (lf 16040902830) (lf 16040902830)) (node (lf 94567060389932) (lf 8191327260602071187536) (lf 94567060389932) (lf 94567060389932))))) (node (node (node (node (lf 1335443) (lf 918836583665713163) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856010252) (lf 9150485882748046737466) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724066449) (lf 138001998397510) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 936845489583292438) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1117015860944044043) (lf 1433735) (lf 1433735)) (node (lf 32439015923739) (lf 1117002666804592712) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765561280206010400794) (lf 127554086502408) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3252619) (lf 891813892027105312) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 1026906483659030556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 136347495776342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345490649) (lf 7231790286609372577804) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260743) (lf 101166882308138) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821505680) (lf 8265123224305089069100) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928551710789) (lf 138001461198870) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076843046387410583718) (lf 855768601528057876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3252619) (lf 1071967774337515594) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 1117002667811340360) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 102261695627322) (lf 1433647) (lf 1433647)) (node (lf 119860928987282) (lf 999917872384557144) (lf 119860928987282) (lf 119860928987282)) (node (lf 974903) (lf 999903580947988502) (lf 974903) (lf 974903))) (node (node (lf 11879587985) (lf 6715389547731715719196) (lf 11879587985) (lf 11879587985)) (node (lf 105015911309471) (lf 8486484170782192386124) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869853) (lf 12349472776) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 7969885240535582031904) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 1035913683316555804) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 1117015860944126048) (lf 1646665) (lf 1646665)) (node (lf 9445746397715736690848) (lf 7453178237092054122508) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3342673) (lf 130854233178222) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 837769591886659638) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1130514567479771162) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164705535279146) (lf 936845489449074708) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539325) (lf 999907981678854214) (lf 3539325) (lf 3539325)))) (node (node (node (lf 614411) (lf 126450682986507) (lf 614411) (lf 614411)) (node (lf 97318457409680) (lf 8043699260418551283784) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348821) (lf 104463536914440) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456441) (lf 1044957169407737878) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 819740901202378780) (lf 10537312403) (lf 10537312403)) (node (lf 6644392003) (lf 126450683002964) (lf 6644392003) (lf 6644392003)) (node (lf 53332690034775) (lf 15570763784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 1071953479344177188) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 8486340038001930223660) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128107132035271) (lf 138001863180296) (lf 128107132035271) (lf 128107132035271)) (node (lf 13134604257418382426148) (lf 7674611223571009454092) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211615) (lf 1071967773800644682) (lf 3211615) (lf 3211615))) (node (node (lf 127005338427555) (lf 918834385313693750) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465223) (lf 1130534359360454692) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 7674737328758622568468) (lf 15906480301) (lf 15906480301)) (node (lf 1008892084880637963) (lf 1044943978355015748) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 112711552835717) (lf 1008926172358901850) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091735) (lf 1035937872303800392) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 999881586956746760) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711431637323710524) (lf 7969903251635556663322) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5972877333) (lf 918820091528314908) (lf 5972877333) (lf 5972877333)) (node (lf 55531042054213) (lf 1117019159478976596) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177917086) (lf 127556636950536) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 972874287676063782) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 8412634126500250615852) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385855918090) (lf 1130511268005314572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1892455) (lf 1071961174314958860) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 130854635896942) (lf 3359083) (lf 3359083))) (node (node (lf 90068884532267570048622602) (lf 8412697182392592056374) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 12349472885) (lf 14966972615) (lf 14966972615)) (node (lf 202317522370640) (lf 7305631311597431685142) (lf 202317522370640) (lf 202317522370640)) (lf 1008900883859898412))))))
set_option maxRecDepth 524288 in
private def p32748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c87f8139223e05445e6810116b9423e88b867505822edc031911f0ce6423c61281830276033c890cb8d01fa2d72847c673140613a44fc46ff8dfe1f0c84747a58f4e1e9288fcbb718622e7a864d0c3219144765c790ff170d446e3a8876b0f951d0e3db8742a23308445f9511785624424842c2cb210a1bfa88ac63d09c61a52889cc2107d230aa887c0630cea443a888c1810591443e107820d003e028c84b510d82ee42fa618c17f1861442e03186730cea033c0aa8138a213099c1514bed81722fb2883c3f70bf1433e5d985b9177d2d8e5b18b4ea13342644d34bf587ee02a2062c04317f62fd40628175219d441633a818504fe0b22881c1810589440612c85f8a1ff033c85b50a58122025c85250af8092061485750eba1d62e3c0b58b90a1fb05a45e3816b02da2ecc6188b96a1f707f404590c50dcd43e605280a7058943de3398bf720aa2fd2876c673071e43b41ca802700dd43d60d6858103b543ce3cf86dca1e3061413f80f7809203da86ac0430116435407750ef8f861bfa876c67300ce41541c78b81077230ba875c16d02e22eb2874cbe90b0230b2873c7b10d6140b63398bb1177e160482a8bba8f37186c33f902d0f35439634a87c18cfe40b43e050e3a01a1dba870c0350105437e3d886e6a1bb0ffc86650db82d60504045806f21b31adc3d786aea1af19d42f38a54a0930fc482446a58e46022c35286bc8d3f1a7c35d808aa1a7022c19486bb0f3e1c72824c0610ce64122866c67309fd42d62c08328a14f302482a8c069863018c8534c1ba0aa30c2062c0c5019642dc5d946cf8d9e300486490b504aa012c34286750ce609f485d82c903ca025c05281890302008c0d8816307262f245da8b7b17ae2fbc6068c090282125c10b88ca8d9f095402586cf0362306c866818502f6434a86ac6c10f3e1aea869cb9b16b22f2e0808bcaa19b095486650d180b601745d94bed80c2056485246cf8d9e09540258bed03c9433e22a80ee983709f40f246cf8d0609540308bdf046e2f54339800f0046433c04880a502d20624043808307260e5409e8bef003e42dc02e8c1b176a303460480cb07de125c2dc837f0d9e0472867c2550cea0b2413e8c009837095433a8c1b059209f41448b9a983706145cc4bed84fa09b25efc675036e08425eac2c318362dae33a827d05810b0e1618bdf17da07b45b542c397aa0b0c1168c12a17f054c85f4bd5858643248618bd5219e06145d5810116d5433e16190c12191433633a82c4a1971ec436650c98d0619d411c823d00ca0944863509b8122426a863c1b3042143163d886b8a18705ec860c6750e5f092c16246cf8d9e1e2c39750bf8cea19cc85ec063026d42ee33a90b982f60b1285bc181212d03c606680f085870b0c33a82c50122096c60950b58cea42ae03290aaa0930ee41c746df80ce4122351c6a30dbd42ce3e290b18f6e1e02857c27f01e142b605d825ea14f19d433990a6a157094410650a980c6429e069813aa14b00cc0414c3b8ce60fac1f38c339866415461d50a38cea0b02850c04b04aa06c40f2509f809609540d881e6a13b1f243c9c6010d531aa43c9509b81260b12807c6330d26403c327509989d2267284bc6750ce64256031813aa02318cc80842c38496304a160c2c301460b020dcc1b90c51424e2d4866a8ca7111c3a486530d571aac3d55091898a0644288508f8e120b3203bc07707b11ab63d086ad0f82423631986948d4f1e94353870d059541f60c4907d0589422e3249089852e19ba843c0db20dd421635687088ecf144431784330ece1d1422350838e121ab43e0907ea10306cc01a81d0a0ff18fc34a46fb8e121f0c37d507d814e13f283dc189058d41e628790778e861edc3b25075814e0b1a839c4d10d1941c6076827aa0df0a5c13747458f4e1d12364c6ab0d9141b601c81d0a0d71d043a9c7c30ea541a635386fd04f51d363e1874c855719d41555067803e00842ab506589b201dc0cd8162a0c706ec129820aa0c303b422c4195832a0b4a82fc24f041510be3e087c30f1910962128095085d417631f8278a0b718bc23084330889416600680210631415e15582af00ca06cc128820aa0ab019c1fc82e90725414e34c85b6855f19d4157471f868e33fa19ac04d06691b0e38f878b0d8541462c2858b0c51413e04d80a10049413633f87730f4e1ee20dac1b50c51412e02683f9066941261fd8392a08f034421f504589aa0f52821c6470ce1144e2708512a083033407141a589aa0f620d0c1a50122068281fc5df0d1940f605f8262a0771ebc39d4535849a17ea296c5350a5a1a3281bc5230a361a325b1cb63092e2d9a27cc06705c640da27ac4f9014a13d281cc17d0a4a0fd427d503787660fc41c550358cfe0b2c3da87b70e1540ce0e781c7004940c626c868ca05f12f41bc85cb093219fc3a9902d8f861eca815c253041908260db8208a05318ac328855f204f1e8c3b8c7b70ee1409610c90238cfe1bcc3ca87baa043177c80fc4d50d194076310817f03020a4280dc4bd06f2127a80cc4b90935405e06880d702c1405620d84230151404e31586330b46178c808c6510d26403e3d0900d8f861f02805c0d70269402631386210b3e166412b81e4a00f174c302500584ce0ac415050038972137c21c8498a003174c10c4fff83b207ba327c62b0c9d) (ReplayFast.packedGroup 6 0x433c04085e70bd2435c08c893e8d3f2f5461540c58ce642d482a8bcf187605cc02d804117fa2f845f982450d822e1434f80c48d832fcc1258bee818b1b040288675059209dc0628b97220a2fc25bdcb7b2092302a5c2c06700a219d405580ad016a2ea4108801501520fc46059135170943460138070a19f2dd40f68b72a16b125c85a8c210496302285ac49700a219d4816c2c5184130e61ee804105b60d241944c338afe17da60dc04107d61a7c5f34b7b815a2dea5f3c0410e3a0ca41a28c04977319d40328211002a1a0c33a8065041a084405481b317712f3e5e78be704b230925f3c0510cea0b146124bcf979e093412c8c0297a3005c0544bcf978a125c0288675184209641624bc587fa17e25dcc0bd04792ebe33a806504a60844011867307fa0e4a5d5c2530bf11e766128c2316fa125c3ce4ba997f62ddc5fc849720922fda5d1cb6b17e11af635e808a97432e841218c1f0b2a30aa5d0d10b17e52e7e3398c32972b19cc60f8c2520aa125c6104b9397e6090c6154b8787262e1c1718c1c80a344f40284b918122028c12d4b8f8b720e025c3c6bb0f3e1c7416a802300820d148a1832880a3014460186cf228230425bfc30d0af52db635b808a8f3b41246104051814a028c2fc8050818f415460f4051818e061402883e7985609145f24051818e061461580c7030a453c0288c248287306c61c4051818e06140a1805117ca028c0b4c1ed17ad01460a1913b00a22ed20a1c3ef07ce44ec0b480a5012e01043398143026e2ec43ce90d11766433c04585b920aa0e4c35d902d17760b54171879f17721c748a2479da2762e2c0f68bae8287031c0bc8185179a0fbc1f381690082016c04580510d6e1ebc35780c7030a016c05180970cea2fcc1069135042643dc5be405187de0f9c0b4804100b6022c35d879f0e3a1ae43d8872b0dce1b3435b87af0d5e031c0bc8185014a025c339814320aa0e3c1c9839505aa1e74171840520922db45bf8051170205048764b7f80b62f9c5ba802b028201ba028c05b008216041948051068a436c5bf4b6d80822f145e88bcf168f16048a2479d812e029433980c7030a05e41f781690082016c04586b90f621b34373872b02860e4c16a90550d761e7c38e879d178a2f4c5e8834921691e760638179012e19cc052818507de05a4020805b01161ae43d886cd0dce1cac0a1838f072a415435b87af0e76308c60f8509069210520a1c05b07de05a43398675179a2f9488c8b491842125c2dc8a4503fa0dfc1c0829d053e1a3c0a143e7818e05e40c280b31799031e3ce80a3012e19d45ca80c7172e08440d981ed1725031e3ce80a501462eac3ce8b950482453c5d483e7229a44ec5c7805b168e05a405180410ce619d40638ba5092e16e4522868f053a0a7c5cf90bb172202cc04586b90f621b34373872b03fa0dfc1c081438bb2000c16e82df0f36050c08e40c7a29a44ec5c7805b02d2029404b80410ce641541c98ba30042004416a82e30b022e84015834506521c6c38e87b10f3e1a7435d80070116031c05980ad170e2e445b6815901c5453e3ce8189030e2e7a8a6c0a3012e19d40d381ad04222e5a8a5c5b917e51e76080809101461e7485d914a8f3b024405182631805186e3db879d0c35452e1318bc8a293029405185f8a233028c04b8675034e06b488c51478a0213d287bc027028201b25e3c6850d02017402c805f178e2ddc5fb90f72092115429e8bf90a1221ba2cac5950bf945161a28328a28715fc0f35141814a028c2c485fca27744ec89e817702022f2261dc3ef187544fe0488262a27b02440518262a27730c40c08b9e87cf19cc1f383eb174a41545d150c5800e022c862869ca18f03341374bd78cea2f5c5f78065218d2e2e0d98b8aa273029c21647178f3e1c5a391c7070e4544de05d8262a26b018433a82230419449612685f8a1b34364045511d8d72022a81dc08b082a40ec35b510b80ca442a5c5c67500ca08841074b89897210e426f849a8dd7060439741fb80ba07ea09cc181052904de09c86eb026e2e2c5c450c98dc642fe0f7908f0f512e2e61880630c3a1a0c0bb90bf21920a548858239017e44ca371c62b224904de88e86eb1862018c09c86730cea1b8c5c4818b02ee04dc0a8826f052e26ec5cc870d0f4e1b845c54b99856e0b4a371c62b223a1bac6188063027219cc33a8b8902ee04dc0a891250f521e543718b8b8c3a07bc0e9829521862e2c07e8b98a2530ac4165511d837e1bac03186730cea2e240bb813702a209ca885c67522512f7e3e287018f6e1c025c4c6eb186204e430e867517120a441498181175b09541624b898dd604e461880630ce6187434186751712041c0808b87223a2eb45cc4b899862018c339861d0d0619d45e48b9101fa2e2487f8bada216033c14a813b049202445ef825b169f09ac11d46eb976a2d3c3758bb68ec31cfc38386b48dd719d4861824b175a0b140c28101171d1ace37587610d6544ce1248262a26302ec116825aa1c3018405d822d21c144be3d2870ca25b036c895c1bf04e544a60db824f0421449e12481e4a2431944851c67f0f461edc3da508f8f2a1b8a5d5c5f91755194e315843508fa12ec32946ab8d561d2209cd08f2146447c5db91210cea20ac09c51258c661942891c5a50b35445e3e287558f6e1d5209cc6730cea)) (q (ReplayFast.packedGroup 6 0xe641cd879a856b05cc61240c7812a44cc000c4f90001000e3159010800300a4339800107b6449488986b7018d00060008c2300a219cc0018bd31849000e0008c2301862d245f2802900b6014402086730cea05cc15a912507ce1a7c04586b90f621b34373872b0d6e307c026905518421aec054824717e606b42dc8b8f148a07f41bf800305ba0b7c14f829d0d1e176408e84cb0f351aee33980652296222a35bc69f17ca19cc311861d06461c7215ac00118462f9401486730c4618741f983f70f3e307a000c2b517ca0004028867309fe00a402d83ff08060fec60f869f1842160416d8c3916e20f8638d838f8f621caa15ac3db07be0f8c1ee9125173d050e03282470151047e033838e80031014014805b008219cc35d8001000a30945f28c1f02e64154610912507ce1a7c04586b90f621b343958a5516e1001633983e107ba050a000c6bb0052016c02086730136029c1ed8c251692307c0b99055080230841f3869f01161adc35c87af0f621abc36686e70e562dc40008003000a0b7416f811f023a0ad43ce8bf3053e16e40fe837f0d1e17641cc879a8f3b19d43ce820d16fa084c1ce807096e32e3c1bd8bf3073a1e745be4a558ce64154610802900b61a1434182d500060b6408e8c1d03da04f46138bd906b615c401e90e107aa0c6a35dc0290ce6188c30e83230d7644942d18be50dba1a7a35dc323005219cc311861d184a2f940b986bb0f3f1a7c38ec5a30dbb16042f38b2e8d77029c1ef802900b601041fe8c2105b61aec6198c388d771c6c38e87b10f3e1cac35d837b01160e741208b7d0f3a2fca062c095034500a60288675018a00a405980b50dba1cbc5e44029818a19cc028802909fd1b763398c2320722f321bbc1150cea05ac8758bcd05120b220ffc6732072430c611411b8ce6045e0338392805301440538675018a0ffc6178051014e19d406283f500520b146114029818a100c0148b7b022d00a606283fb022e00a46108b6b182900a608d80c508061a7c0148243012a029c02d86750b7207fc2f48a5483ff15fc61c871b04be1ec410986e703fd046e06283fb014e014433a902d07b6016c06284030d3e00a412180410236022c35d879f0e3a0dda08bc0c500520fec05380510cea045c81680c5080618741ff86230b461a7c05380510cea16e452a858117e1045e06284030d3e00a412183fb07b6029c02d8051008219d408d808b0d761e7c38e86dd17fa06b42c08c3903b62fac6104029818a100c014811722161b3c5f94117818a100c014869f07f60ffc1ed86230c3a168c08b811b172a435a08bc1170d3b09145f140298052442c5d18bf280530314201869f07f60ffc1fa83db00b60104311861d0b461a745c58b7500521e745f98be1218609145f390fd0d4900a65be8029218605ac5b84b758d0a1a0c034839d07aa19d4358ca290bde289a34ec0c507b6029c02d80510cea046c08c86b10d3a00a43ce82c517e500a606284030d3e0fec1ed8b7700522dd2358c0c508061a7c1fd83db17ee2fa4014c24500511a76013839d00de1ac43d8873d0d392f263398bc92072302a60bc34f08292f76033867307260b8c00b838f0d0609245d480a9017606922cac2570b292f6e12485f897a30254053825e971743a486b4b8188062f423c0c7810f6e2dce3e286908d3b19cc1a4914708290dde2f48c38822f302402d8be30082022c35d879f0e3a01443398581187213fc1fa8c0a8053019402d8041011603140288675048e2e2c3ce820d0422084c0d3811721ba30b435c87b10d3a1adc3d786af00b601045ed8b8100520dda08bc05b0082022c35c87b10d3a1adc3d786af16e600a40f68be916ea0b6c08b4b738d721ec434e86b70f5e1abc02d804117ba2dcc16d8027022f045c0364be780a219cc2c08c3917f22f4e1fa84fe97a3095c2fc4bcf880644923cec247226903160628c25018a1b0660684f980a243021bbd0d100da0ddc08bc117000d03165e78051216a13e406280b3015a02d43ce82550d821b3a062cbcf09f203145bdc6cf180503165e78c3b00b605cc06290b509f21a7c121804101161aec3cf871d0d6e1ebc39d805104922ea48678c2316d6305a5a3c09504c513e685a84f9168e02b405a879d04962dea5a3cbcf216a13e434f80670ce6029c1c982e305aa08fc82a8c3b02e6016c020808b0d761e7c38e8b470496301c60d8b958b022f8a5a3cbcf0d3e01045ca8be5168e307227cd0b500a213e405980ad016a1e745bd86c19752430c5e944f9818a2f3c34f82430ce642d482a8c3b02e6016c020808b0d6e1aec3d7879f0e7630ac60386dd0e3a019c33986c117a213e41f8839305aa17a45f34c2b979e30ec02d8173018a1a7c121804101161aec3cf86dd0e3a1adc3d7873b0ce642d482a8051175230ac867c67320aa014433a86c1185f0b1460f4c2b97a230ba5fec0510cea2fc61628be497d709dc1644ba980ce19cc5d44bd184860144020867517d6308c0d68581059209dc0ed4ba987e2030c5c2cbd107251b06020834900ce19cc27484e1064e105416a8395072103160288675018a442c5d68bf2818b03143608251048e300a360c0c5179e1a7c85a80510cea2e1436082c507cd1b0633980670cea08440118391072a06cc10682130c3a415431185a3187605cc02d804101161adc3d786af21a2) (ReplayFast.packedGroup 6 0x2d961d3806e96c70c742ed904496c30fcc19a4b5f8ae219a42db4b5d84661a325acd0ef0eb92d5e170831896a719a42474b51836a07425a6c2590bf52d2e170833c96930b5c1944a5587e60cf2521c18501e128e62e7876a91170b841ad831c8f8715c418e47bf830a03da359c0bd078e021a0d5c02d035601b435981fc8f7b03040cf47bb805219fa173c2e705ca18a23dcc259058d1ede3d887690a1d1ed633485b48be305642f840c780b2031a3d9c0b5182d1ebe26e8bc68f4f011c87a479f8cea415a3cac05921a11e2e0008b628e3f0d4c38f45618c5a1582038c05900e101ce02c807283fb01740fe411d80b60472194c047065101b602c806c86fb017c1be4327808e0c9a196c04706590cae023832a83b701140ed40ef808603ba1bdc05f06f501be02c806e889318bc224444d8c5e1132225c62f0895111e317844684030174100438180be0e02328c62b0ca119563158654888b18bc2224785856e40022b1c62d0ac51576316855c8abf18b42af477b8f4e1dea3a7c7a70e9d1bf63d386fc8dc31e9c37046c78f4e1b1a3b9c7a70ee51dae3db879e8e6b1edc39a46ef8f6e1bba369c7b70da51ca63d78b6c8e2b1ebc39447138e2a1c4a382c7150e091bde38a86f68dcb1c5437246d98e2a1b62365c7150d951da63b587688eb71dac3ad47518ed61d423a4c76b0e911ce63b587388e4f1dac39346d78ed61b5a3bfc7950f091df63ca877c8e6f1e5439b47258f2a1c923bac7950ee91cfe3e1877e8e0f1c1c39f47198e0e1c62134c78b04d119fe3df867e8f631ef433f479f8f6a19fa3aec7b30cfd1be63dd867e8d431ee433f44cd8eba1332134c6f904d1001e35080068f3b012c893479b80ca418a398c06520bd0e2e033838a81130184044408780c2021a0f2c04b03c90e36033838c8723019c1c841e9809607a20f3c04b03cd07ae02581ea84230194108420b80ca082a106c065041908260328208841f019410744af8ce612ba258c673096112ce33984b2895b19cc2564337809a0cda07cc04901f1021603080848107018404140f3809203ca156c67505590aa633a82a88e57018c805413580c604d2099c063026512d633984b48673013419c433b809a0cea38ec2e920951bce0008b668dcf00045b246dd80022d82366c00116bd1b060008b528d7700045a846b980022d3235bc00116951a7e2ed868c8d3b05e4078c04901e11a3e06680f5809203d22fec69b0d1917ce3ca86f28be302e40ce45958bbe08da27dc5df079d13e629583e98a661a3219ec04d06790f9e0be84fe87370304214439989c6264a1c9c7070e610dfe09b867504960dde89f82c4864700045ac42df8492097a164c17901510b0e0d881d0856b024404a84fe853f00045b4429d80ca40aa0ffc2530bf907e61ff85a2827700045ab413780022d72063d0d900e1014612682628003000403380510ce619d40fc813b00420e4c053829e8003000409b829d018e0a7c128825903fd0a7e33a8051058a031a0fcc1f9053b13e406341ff98122fbc2dc8c1283f300045da40c7800201443398675176e447c03180c682d302540538262818f04ec06780fd1719022e3cc80298e2a1c4c169400180a60002002d0550b4500060458001005201443398c0b000a031c60981f9180e05a41f981ff17de16e4608835f00aa2a2a0ffc251177107e63678be3182619cc311861d0d0619d419185810b462cbc52181ed03f207d42dc81f71812268c824823883f32fbc1288bd68117000404583df07ba05a633990a6811707fc00080c7000a1b3c1618c0703f2016c028804117c605a4045817321ba30320b4c6b90f621cac14e8bef04a205a214ec67320aa3024014805b0b722e3c1bf82d908163014608835b151507fe00080290ce6188c30e8323018e001436782c30b461b745f140c7818e440400241f987ce1a7416140c780a2029c33a82c5000b300c000c02900a219cc000804b0492031c1ed80050bf230ec34f83e903f2030c05485f1111507e63398c3d186a2f7427d400587b619cc1ef83e307ba00145cf84fb0b2a2f7461640c78002092402880c703f20ddc86181ff056907e6000824900a219d416281f9018e0004124804b0052014414e85f918461a7c0618ba9073602a214ecc2307e6307a0fcc001049200a402886730cea1a3c164827703f244945ea82df053a13fc36041f98d1e000402882490cea0b2414482772186031c885802900b601040fc8bd505be0a7436083f507f62fe461a8243053d0b7e347800100a2092433a82c90512031c885802900b601045d38b971752090c5d2829f81160b7c1c786b8853b016c33980cb08aa2c242f990d483f3016c34286730d02100c1fb829d0a7a2fe45d3829f0196115458481f921a90a7620183f71879031e000824900a219cc063829d06ee430c27f82b4853b0a740008051049219d4164828916d6430c1cc429d80a21a3c14e8c2521ba307a1cdc6bb18410a7602d8041018e0004124868f1742022c35c87b10e56442c01486730cea0e6c5a48bf30d3e307c82a829d18411a3e06380010492442c025802900b60104339839b1726022c35c87b10e562fcc34f82df1842019c5c3439b818e2f6c000439997962e6a16fc2db171d0b7659284e316110a7e33986751482138c51c429d8b722dc4522837f05ba0b7c14f829d0d1e))) (q (q (ReplayFast.packedGroup 6 0x51c09f8da7028a351a731d0690f8d051e0a38e62a2c710b41ea516189c2126a8afc6ab088d43ae87584449b3f18ac60b41479b3e051c69e413f827e050468e515d849e06dc0f3515b806e021a8acc5cd0bde1dac3e29144a2af17340fb875d21de0a828aac1bb0c51454e31481bb055d45463aa87650a21453e0d881e6a29b030c215432b8b020caa8a5c5070a1a34128a3c181054e04ca8a2c63b0d25450e26a83bd0d19450601080e2a27f173c458513b8ac644d681386508ac3151c2b05133807a2daa893d0c10152018c1574d1f873a0e5c68f5125856e40d288fc60122331aa43d451118e8a1e0a874d1170935436e013839d00dd34c62c08d30a19f092c16350c38ed21ec2860c06504a202a2851c25503c9404601e8024a003154c7a5c64b0c5103e60bf80d301f13a063ad87cb0eb21dfc2f385bb0c1e1a42132c2310176021a12ec265012609725e0c4d90102059a5b7d00d0d2122d615c88e28ecf19f422f8766916315142af48958866117c223485f8866217a443c51110ef1da43e5485f88be445422387450f8d209e31986528fc7033c099432186421f8c15c88269097179c3494827a1b61e1c41386d700b20c843f1805b029e0c843f180dd10bd209e19087e30992217a190c321110e016c02f805d116216fc3c3875b2001200e30e868c8643404445a867309a60c84425868d0d322254401845d16de209c095885f09822f040b1818b22221d9443b4b6f80b60174450c2b11e95200e40188a10b9e18b480888b509a619cc425868d0d32225402d805d21462dbc41382b10cfe1c141524b6f82563a02401c803202222d4269867310961a3434c88952182209c8518b6ea183404445a8699112a016c02e8f4b854a1c043858e7b832e0b325b7d011116a134c339884b0d1a1a6444a83211782016c02c812b16de017c02e8e7b219e1be2740d011116a134c339884b0d1a1a6444a832100b6016442f84c108ee2f046a04803a02222d4269867310961a3434c88950642016c02c805d0cfa0adc1588bc11006209c09581cb04da058c69c82ab052e05ec608c251058d212e02c805d0b8a212c45085dd1e96200c3c486f7056e086a425c5c500be017460885df1162212c2df87870e723a0402f8059075e0c0442f4c1190060adc401862d0b8a430c608884b21821bdc740867ea183200c2e290c0a18718b42e287890efe1bdc86186f89d03131c42f432186423a0444a90a38982217a740c3210cf2134c3399011116a1a64346885f098e212c2ef8c1110061e2437b90c28643134c339805b00ba0c843468e8102ca059c095818b104e1bfe15886ff05490c8619085c500be016402e88b10b7e1dfc42f862f21d21be442582b7075e200c18085dd11413a0680888b500be017434c88951d02200c040884b0ba2428a870c2b105493a0602c805d0ba60adc10d86f70cfe18bc42f4bc180b6017c02e81551162171c2df85e70f0e1dfc39c8c09109602044018e81070a17d45e090e09d0339ac74082530bed444e05e842aa22342c486d51058aba1dcc3c150cf8efe433a190c7330e7e436a18bc31700220c8287ec6f921ef1aa430250f5817a021a876c66b0c3e15da875c7490f6143a62e285df1822200c3bf90e1856e1be286ec6990d19436e02f805d219d436627084b90a2130362e48c0ca1af04ac15750d58e861dc42ae8615088943462638301075d128627484a0a023017c02e90110f4642c4867c8b10b7f171c2df50c38cf219f4860c05900ba086a7a5c05f00ba17147a550b5839609ca853c12b02c9428e4588c09187a16fa831c6330906193a82fc7450889415e37c877f0b81412e31385770aea00f41728318a0731cfc376502d8f461952815c4dd2119404632a847d10bd402e3d286e2a0032fe442f4f4b916216fe2f385be985b30b42234e7b8b8e22c271fc12b055537ce2698c34987b1cfc3994c3b8e86138c61cc7650a1d30d609584ae986715440124c2f89c21272616c7490f56193a43bc51109c621da615c2510589309e3d1864e984b1e9422386110c9d308e0cb8516875b10342e883ac984315442a78024980f13146034bf989762fe260fd12f059930760cd81990151306e2e2868c982f428c3274c158366082a608c5db116230344504c0980be01646044c0d80be01745fe421d8a8e17043c486f703820872605c7a50f05302620683ac980f016c02c82b903260532602c7a50c9d2ff62a385c097f310d424f4bf384a20a9c88847378e6e1b525f8c4d109652fbe170835906692fae01b808497d3047c08b82e303492f9e5f4817117cd2fa66f981751cf52f9e0b98e3e97cb135c0b34be397c23d5c1a88f4a97c30d141a58f5097bb05fc069813297b7177c1eb4bd9894e1caa29fc095012617e229cc53f0d1214e25ebc0cf02ee05440994bd5826642f406b84ac979b14bc3464bcb82f6068a5e4c0cd178f06140794bb9831213f25dbc0c304bd2ed61fa84fc975303340794ba7892613fa5d2c5570c512e8e03081649743092c13042ed85da0bac3144b9f8a5a06825cdc24b171d2e561738318972710d424c4b8f8186098a5c6c3ff06792e2e024818501512e1e29281a28df71bec16542c980920b225bec0a303392dee125903c96eb02fc0ce8b71814640f25b6c24b04c52dae173831c96d3131c33f4b67897a40d20d5c2170355) (ReplayFast.packedGroup 6 0xcfc050808f009a10b47f545a188220cfc050808f1b6610b46f4459d8b42187c2ce4db388220cfc050808f009a36cc2168dde9b67104419f80e9068a477c6ed85b7009636ec2b881ed1b65380e3e78411067e02840478e03009a104419f80a1011e0d2c2168f8e9c1338ac0808e9c9c0710b47d04dff9f1e36a61a28f848f87005c00487c2993b040475a4c6f8ada1a32449c04d009237fc07e8da8902b18cc34847cf867e1f3a406c5df01020f623e7c0e9091d1ee616d837a8d4b02740099031026903a67048c6f102a19a4074809f011e1a9413191e08d4b027c047834904c632fa195d21d19ad03a66fa809d011e068c63788150cd2027c07485a904c60cac8fc8e908657027404781a30096012419591f5032e03b44498e0e8657012c0248e8b1bf203b490840e9813a023c0d18c6f102a19a4704804d0096012401f87cf23ee203474f8e8b192237e41ef80b501d203b474d87b91d520914352832a902b380c7fa80ed193a03f40808c6f08ba3824202804d09120db417a8815241237d44085209886611248f7c7430eca467240acdf51029467626085109feb327470180fd02023fd4637845d1c121014026883510da0db442882f50982144483b844c9c0732747fa809d011e068c637845d1c12101402692091c0647dc083836d23de0bd48fa8645086646742244e03814202740248e02a413027404781a3014201249128e0389fa380a64ecc9d0092027405084fd18fd327664e80ed10da482490c4c9d813a023c0d180a1244a13f464e52259bea47e27fac09d1c12028427e8ff4a447012464051978bae465a910c34f1c89487e026921f06920d3c6eb521f809a318c1a08c60a417012490540e781d2039c862521d86920d3c7c0521b8b9e462a7fac04d1fea0d24687520f8bba1a32637d209013a023c0d1920f18de012472d81011d8d483e63792091a113236219844498df31bc0868105191937d6324829723d1323604e808f0346027c02482631bed31be6378e09080a0274047804d0092483c14b81a3191a31e463683470a1a47dc44985a906e1323604e808f0346027c0818263191d31be04e808f009601240d18df518de040c6464df580960124082810d1be9485e026804b1df93a16026804b068e0d4c65748399072117c2398834907320e4230886c9c4707b46654e09a412388a652ce09194a04047424e8d98e203fc62d4e119c2204047464c598096012462c8c6f0216363a62cc04b020a03fc62c4e5f9cbe21b424088349cbf11ac23788389c47397c7118ff7013e3d9e5c78f669c47012490b8e590092027c5c78e22912720540ec8892a42f013490b84531fda013404f8f59971e3d6290bc86d242e486604e808f032e068c64e521790da485c04e808f0092065c0d18e02a42f397c436809d011e068c0cb81051d8d4856024804d0142023c2168ff71cb23fb41a5921388a620d2908c87503b2204a907c0a1013a13f466e520d99b6040c6394e5fa412397a905cda52416317402480fb18e5482e0248c911b4b369408081071b2536966d280fd1bf14826050809d09f9481607e8e30a40704047524e5fa40a480c90280a1011e19a49038e5f085a341272fce5f02023b2a72fc0491cbd481e04e808f0345481604e80a109fa48140248e5f013a028427e92051a1e0274047810103463b2a902c66906d23e8a901d1df1f453e4e7c985811f6148065b78762a3ff41fc8fec2cb23f71c4c3e651f9832e20528fbc197107147d60cb886ca3e7027c0478262a3e3088412d51ef832e215a8f6c04d009238b466b81011d3d47ae0e5826ca3d3012c02482929d4301247188cd902023a828f3c1ed1a0d47962a6859ea3c7013466b81ed1dc547860268f34a3bf0284047842ca3bb05fc07951db87ba0e5c1bd830523b31c5c39640c5814a03128ebc2e30715129e2539094a3ab06e40f251d38172054c04151d185e218a28e7c24103b547360aa87e2a397065c60fcc1f0ca947263a2870ca38f30748dc51c58efe1d628e1c0f30529470602581e7003602a28dfc6750d1929561b78a5506e546f617f91bb8a8e15728dcc4d70a7946de0bd90c08f03171c27091b70c2a18443c085baa36f13842e38e81235546d62e784c108e646ce17f90d490bf130442f51b18f1e18128d7c68b235b058c0b08033010d46662a69198a20b173c2f38547220a16ea8d5c4b909c212628d4c5e50a9616ea8d3c5df010208e28d2c30b062600928d1c5d7056e070410f51a181b609d28cfc7730f2146763a0874d08b12d8e0338061003a002c5b183d0a337132406e9170a333169c2ba51978382158a8cac0db088d464e20585fea323019c03184d3096134d68c88d35072e34ba8c8c39d074239228c7c2410e51417e17a905ea31b026c046842ca317430c2885189883a15028c3d00d0d2546163a48444a30713641ea51818c6644828bfc06100ca41a62ee9068a2fb118c60b4d65842e35928bdc09b012e019c03184fd096144863159120984b130461251798d421e9432a4c258c5611d43d886a10e9230928bbc379093145d623b9173886a111a838c64520e145c62198465088d45be00c800b01c545b63458162a2d7151c2af51698efe1c0a3c9c7930df1459e37c87750ab9459611c9157813202341315069839608ea6a3c7c10d25051e1599156828b1be43548602827f)) (q (ReplayFast.packedGroup 6 0x20e600b8009063232e429987cf8cc61242352c04d1c8a335a291c323067e013434486a50a462dbc6e346a586461a245b78c5c8a470c8c345833f002e002418c868909a21a941dd83c3016e01241a48e311f3239dc22a849710d5109e2138cd706a23e02213c34b068633520adc7cf067e005c009800902b6135426b8319084e038c291451b8c6e193a213c0130012038c026842718c60d446eb442786960d0c630415b82b61f3c19f80a1011e109c1e1851b1cbe148e0268c671bc20d146ee451b8f9e1a14345833f02b6028404784270d123a720adc7cf016e01346878ddf10da056c291851b1dde3a12291c86d02b60cfc2918839089e2142291c04b0a460d246dd415b813a023c0ad819e90db004c00484d701c51f3e05b91f317c2343c3e78ccb10da333426e833f089e341472f486d809a13740248cf919f631e467f850508a221b4682c5370cca121443d47cf809a1f3c68283531ea934160268f5697c347cc0248d051b7a0d2c71091f31a0a36f41a58f69016e36f48f98d051d760d2c6e08455067e028404784291c9a2f826ded1f3009a012470e80b723e6341475d833f0142023c0268dbd17c63d5c2288f5b1c9a10a275dcd0523e63ce41a591e09a0b0cfc02680491d760c8c66b8c7319b60d0c66a85191a0a3bc275dd1f3199602dc7fa91f31d76333a776c09f217604da75dc04d198a023c19f80a10852113c1a18cc31c9b101428c826b078e08f43fb8e530cca21ec80391190dc5379e19f8e5e9bbf01347268de71bc20d4c6ef4de786960d246f34e4d809a3c546314d058a5a3412687c04d1a1e39341a583491f4139367c883531f1d333612f8d0b068e341a379cfdf06a23fca2d0c34506963fa212fc34b04bd148e0248c9b1a0631f4284845510d9146e26e804d0092325c67d914b18f21144436425f86923fe205bc33f013e168405b8ccd0a461bcc1a483450696146c726825f207a150212fc33f06920d141a5851b0a460004050809f011e097c214451b9b663f9c28d8fe09c9b333437985a1016e148c3e78001067e1a3428c8be08f9f0d2c1a48f608de747dc2d080b7199a148c02686f31d0a1f3c1a98e4d1f1d1f3e026833f013e3fac1a78fdb1b66150481e8f568a33028404785188de733342d080b70de6146c2918001067e028404f808f009a10a43e78be304bf40fc12f47cf811e0cfc05084290b4202dc66686f30a36148c1e280010d191bce2918001067e0284047804d1fe20d441a98fdd1fda1f3c3794523813e013475d8eed0a463d62776c04d23e63d541a98f569d77027c1a4834b1d76148c8f98f609d773d9c7fb4ccd816e01346668ebb1d8b47cc6624ebb9d763b068f98cca9d770d1c8f98cc89cb31ab43714b6f802e00245b74db3802e002426a83189a1f013466b8cdb068e3362682c1031921333619f80a1011e33342144d0199fe0d0c67b4ccd8b4202dc6668d010a46146c682809f011e343c34685df04be332a687c5230a3634146879037009a027c04785df04be3312687c09f011e0d0c34685df04be330a682c0a1013a4332680c3c50b4202dc666903719fb027c04e8675058a04da666c09f009a342467e83471a0a2e3c66647cf802e00241e183188de71a3428cc3c5085102de2d0833f0f9e02dc28e85290a5e337468786f30cd233346d9868c816f1f3c05b91f3199902de8fb85a10f9e396419f85210a32147c6808341002e002475d80b706462dbc66a4ebb8096005c00486c116de32b265ccc9d1d3902de00b8009016e32e475d83191d3a0dfc7294ebb8d9a1a3265cc08f0012327467b86690b6e176c2ee856f010e328c0168c4c816f012475d8c9d19ee31dc64a816d016e19a4038c3df007e3b0465c805d04821ca435785b70142023c00b80090bb617742b78087071a328c6268cf1042e0e740384ec1813e005410585dd0b6d3aee729837f0d19394e09d868c9a031f3c66c8e531a0d314668083a118a13ade25d91729cb31f3c0268cd719fe394e3348dff867e12323e7c5a123ee1f3c1a2834f05ea01340248dff0a3a14c472981011d8137fe026804b1bfe3c44726c26b03da3bb2722c33f009a012c1a48f951e0e1f0c8f147cfa3ee1f3c2d04c9d802e002418e85db06312dbe18e83190bb63a7244ec4290bb616da3e7c001067e01340248017002600243e7831d0632038c2ed90310a6614bc28f889d0202394c1a48e58913b3b141a48ec08f9f013402487cf06923f74722852119391f3e3e78fe31c9214840808eb68f9f14742988e4d02023aea2d0c7cf0b420cfc050809d113a0d2427e9214913b028404e91f509fa342242bc64f16de1e822d0c5a123ee482420280e9113a013442b847924223c4c7425211867e1242904d1f701d23bc490451f58b4203a48fa5209867e01340258f8f1e2233e42488eee9e2733ec7c88eef84d607b47774e85809a012c7898e851e213bbe77783531dd947e67f783531fe536c62b881ed1b6147de02a8ff4a3eb121444e4ff5813e023c1318c5a9e2b319c1a38c649de30cfc8ef45a18a021682715c5470b92157a2d0c5a1067e0284047842d1c553ad62a685769d3b004c004903101c538ae20887cf0902340a701c5b70b6a15342bd4db3813e023c2db85dd04bd16863e78db3069616847018411067e0284047804b085a36ee78a826b03da3bc26d9c4810822) (q (ReplayFast.packedGroup 6 0x129a3e7c1b303a11dee2aa80248e6318cc42b472385b20e5c1bd46b9836e1cc2352c0d709564252196c32d1df917de343903d04ba091c11d45f581a642ba28cc185058d12462fa80a70bed0c6e2f486930f8e1bf43bd82790c2e160a0a0c46508d611c457a40b78baa1572038c0a1011e012419f8141016e0c6c248834b0692395c216831b016e0504038804909220d2c28c856d820e380228cc33f09220d2c02483491cae0d1472585190d7214b2248c0490d720cfc63e8347068631ec63b85191bce36cc2488c7f089e15b486e887a8adb01242428c7c8923012435c903686370c6c02480b702820cfc2b6834923be124234fc4d902cd15b605b804923e631c218dc0b7028201c419f831b0ada0d14294852f0a62012435c868d0a32041c6fe456d8636012405b86b90d3e05040ba833f0a322f8218dc0b70d3e050419f831b0d4a488c334856d00e2050405b831b0d4a0124911833f1b661ae406d868d20a61aee2b882728d4b02dc0a08049069212468f98e1e8637012444e83450692392205bc07101fa02da0cfc31b0ca902de0a0819f108201c434f80fb016e37fa1ddc153010902de19f8669077602da0cfc07101f62104038819f092201c407e833f10821f3c0cf809f0e4513e625d84350889124619f80a1011e03f464c8519085a05d477686ba87771f3c64f431b8f4612ec21a8892833f01c407d814106920cfc420869f033e481c5a98c9e833f067c0a08349067e210434f8db307763bb4299831b0922314c1e684f8892319a4248856d8ada16da248ceed0d190c6e4208533067e36cc0a08349002e002418d86a50922314a352ceed011e002404385dd09f1124619f801700120c6c7768c6e833f0504420819f0d3d0eee1a48c4a833f01a41a4833f0142005c0048319193a067c08d83bb09221a94625d1f3191d1a9600b80a1023614cc8a14491867e1a920cfc33f193a005c0048319080a02740478c4b208a1364248819f0cd2327a625c01700120c6464e83d496bf430c28b44f7892613da449c743088921c621f8628908301c407e807101fe3b0241cc2d30a2e1f0e3b487108f17176c81846c18c420a5234fc0710d3e1b0407e80ff19b51b0634f8141009231cc1a58e328d3f01c406d920b02820cfc024869f18e60d243e792048d3f01c407e869f00e2036c9058141067e33541a087cf19b11a7e03891a100e203f419f87c319bd0fa67d88f9b0b723c9a0bac52f0a521a320a0c14123e647820a0c17502820cfc026869f0f160fa47ab83531eaa146436043e9867e1e2c0a081750d3e20e45af83e890731a7c0268f5a8f1705d40a080710f1603f40268049244239423c5c69f009a0cfc3e78be28d830284047842d009a1b7429646af9fbe0d3c7f7469f813e40f227cc4f9240d05d60a0807102ea036c449452389a20f521f4c04d242e0cb60f68ed682eb0504083807082830134038804918f20504026809f02e9056e8c786ae828303ec64b4071867e02840478071085a0154291804d0282335c66a834119b105062918055028201c441c815a8283013467f80b799ee0d04683407180aa148c0ad80b7013e01343608141065a01c464b8175a07a3312038c871067e0274024878b1082318463b8c9502ea115429883e919e617c434f8cf7189a02c4038802d194615bc2db4841989614c464f86690a5e1e2c438833f0d1a13744204c4b8682027c64c8723a07a3322196c14100aa148c0ad804d19ae335464883410a6233620a0c6c100aa148c0ad80b7067e01340b78c630646335c66a83eb06820b5c66c8529065a05046328c4a82831ad4050808f007e004c02c80af005e1af4120842919a632dc1ca806f027a05048a38c88865b013466b804918e611541f580a1013e1c8c196857f0b0217ec6704c6380aa318c0268ec498cb14bc34680a1011e0f2c2144c6382b6015405b833f0092318c22a848d0cd23202631c33f02b6148c02a869f091921c600980090a52135c0718870913b012463b834118f521c690f8c648f171374050809d0092005c00986730d72046c84b84550f1621aa420c6870d16227429e469f80260024334869918d233dc14f885101c60bfc17d84d710e21a7c4204be1867e012435c8c77068231ec64085290a5e19a45f046c180aa148c0ad833f009a012c6578cab195a0d046588cb30a5214bc334804b0d822f86346889d8142023c44e48398cd2484235bc54d0ae9148e19f801700120c64291815b067e005c00486b7193a0c7413588390aee19a42464bcd8d521c4c300867b059520e63118bcc8d6f0cfc0ad86b718c632e426a8be1107237a25f0c0b717c2056c2918c631972333422a82f508ba19a468283550e4a1ea432a887a9a0b056c291866923e60cfc2db8571009636d40f68dae999b135435b833f009220e46cb4cb998c60cfc8ef91f31b7d031e12280c698c72f841a48ff497c3148c0ad8be1009a318c6f18669009636e419f8db10b6d2f8602686dd0a46056c19f801700120c645e6ccb90cce12325b7c1f720091aae355865490db17a48a246a58d1a199c24845238d4a0cfc291832302b60284047842d107314645e647cf8a62477a352c33f00961a9466c8f091f4a1f0c0f68ee48d4b02dc352833f0a460c8c0ad84dd0692337c62e88390f9e14f4331848c8f9f0c8c64e87cf0d191a9602686a51f1d) (ReplayFast.packedGroup 6 0x4a8e95185cb0b9a260a951c9bb0bb22b5a950c5a50ce14a7e4d285d915814a761bc91a8a53747f434952998f3e15f294bc379097a1be43ae877f252b403493e529389d22052948d11f0dc54a3e2cf859b251b100419a528b83120aaa944c5db1e6d4a1e2ed9236a50b12e43ae875309c246ac30890e4a5072efc24c528189d21a4293fc115093d470e32482a905561ae40918127238549f62f385bb0c1e1a4a378c6f10e1a087c034816703160b3a93dc5f324f31c3c165527781b6062c0b0447f88fe45e28cfc45f233d49d62e989baa4db2bac9368afca4e7130425c8aeaa4e30b8c1c8526f8ba2174c4c0526d89c23bf2935c74f0ead49a62e985cf1365499e26184b91581499659284a1162142ee27090baa4c7130c25c8abca4c3192c2aa8628a4bb189c310925ca4bf0abc1558251041549760f085a2a4b713a45865259822a0aba0a7c0db029d495e3159178a4ab081411d5253857a0aa2841d0830599494657484bd1551493e2f78c98a49b42cc8a2524b8cea19243144e459c8a082a924c98709722622923d247097212fc489524795ca13144885233858e0aa289ac5c9226a46ea8d4d1a9216648ca8c2d1bb230a1dda922c435248710cc5855239899248e203bc4d900ed49060f285a2a47f0c0417f8a669c8b1544722523d89761304592523b860243aa91cc4bb0982249a91bc675206148d601e831ca46717bc31d8690a46310d4875522f86024352814c1c1205148b623a922b8c66305e15b8c16a4530adc3d852278976131c2608abaa44b02e4041522383ea2ff2910c4e30d21487e26386f8a433130446d52178a8a18d481452158c9e3a043d04c338afa15dc18a8c32a42347f47f84ec5832e2d7a3a8c7690ea21d2431e8ec4a413138c8724ec58866138c76252078c960a4a902c713173121de2718876a1d718bc8754c6f98de2ff28fcc74b0d96044a8fbc253055147d601a8088a3df0e348e8c2ef23a1478e2318475161925fe2e4897ea3c347842eb85d5130147864d985d9159d25fe2e685cb12fd477e2188446920b24148ef88ff0986244a8efc4c509962a92482c4c70982132448251dd806a02128edc1930f75473e2e585c915a1472e05e8084a37b10f409884aea3430fc41c6519f89c647bc3ca518f8cea40028bac2e907f20e328b9c0290f99459e21a84331609452e15f82a8a247118c588504d8a8e1724826855ea2330bbc06b904f022d44461f8842ca217191c2d150cd8c7a13a487250c3822e0fc41ec50bd814a0b1a85dc4e3160920fe038883ea15f091c108506b803e008410880a7022d3d6e05180a51eb5415e3e182d2a06f1d5461c500b8b9e45e2801c4110bfd3fde187880c9feb107c0544fed802e3fb27f9c18b02c52ff62e48bfc9fe318fc3494fed8142045a7f3c2f1022d3f8e2258fdf8e921dda666cccd0c12182c2e091c5093d33363ae90570ea633327eec2f105c615d27b3c1bb036615da7adc2110046045a7accefd1eaf402c3e34f5588ea11e45494f37861e4662794c5e9201d3c9e060842c9e2b44442234f1385ea112a788c5450b9e459a35bc5a50d6d3c268588f078f1e17fa77ec63b0bd21a42778c6470b313bbe2f48afc9ddb3cdc74885091e753b9627084e315b13b6621a91aa9d8b111422b83410a1d3aee82386289d3b282c27491fe9d0b10d473b8bf89d03403488a4e77a0d6111272fc4e9161d395e59f84e1166539463a987629c9b153432391229c97028c0d14e498d5a193a2e1c54b0bde170a722c1b30af521de88a8877233938c62d1859b0b520cd270fc09f0049380620e84870a6d37fe2d4859a9bfb0c3c2bd4de98bce403a6f3c03d07b1378e239845f1501377e18883d89baf16fc2f38dc78efe1f243494dbf862a07342bd4dbd82ee02a26ddc5cf0cfd36e62398475153d36d612382628faf01c43eb4d658c5a3592233c46715c136ce0db824f042136c631d81d906352f7e5ef86929acb17246b24daf8e7e16fa6b2c54720ad331e2e78b429963120c8e54c2f85b2476a379cd651da51abe20286ae8b4316843794c09897645d23c0c5e70f012d8e26a8b62978717248de4bbf8b8e3a025b2c0b116c9128621c84a0977712e46174bb38ba230223d3c2430f4d144e25c85129763134c663472387ba1c8a406c4d9101922560bc80f28ac317242b040d381a647723cac4c1112902b60568794975f016c339805f177e41545dd805d1766442c5d88baf1786188c30e8cb09b2f19cc33a90bd030204da253c183094d2f660c18bd88413093c1044d0f878208ac682ccb91a0a021a61ac11f071a008c1778c35041d341600780110416029c1c64ccd8c2a127a663c12b096132e604980950416008c1c64cb79db207b46634cb18b02168c1904bef87fe2fba657c40d0a1d32b602f887920062222651c8050bba229264ec1b103c920ee243883b060220ca64ccc952351325e377821a992b42c463fc78f0c0131ee12481ea98f306c40f44c778b9e1572637cc0b0c9d319630291190ca907fe1fe81fe98c706b48e748b5856222d25a9c4bb16a531867ce8fb30b723ca2625c5c70ba2173c5674be18ba6263a5a9c4c9098e240a54dc0c3017e14e244ec64b06711abe1a486ae912717a42f38a9a8e3f192c2a6859884bf097c683871f1a15097e12f91f890af2bfc1808ad49083467c30044a781ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e041bc8f648813489c26f862f081236e42398b33253e48ac4d244739b72138481b87a30caa2a7c83c8ad68813489c26f8d9f253e18bc55d847308122b0c915897a881311cc17d840918762c2c32a87a30f521eac3a187250ed211341aa81070a2d367e91384df0c5e13846cf847320f240dc3d186552546400a81bc4350e861d54222844722c20bd406d811525c9400e4c182b722b1367e9548a6912ca18cc23a85cd056e367a7b3caed1546261c31582b726193d96556897708ff18ac23f4ec594b6259c53b8379056e18ac9424b55a01a4a9a55dc62f151a48b44b5447f856e11fa26fc4df0cea4c5455d84d9250e176c332865704da09bc2b381c70ae21e7c0aa862922320f5a55dc4df0b4a12445aa8abb15e6179c97d4abb96aa49bc913862f1d8a2a144cf8abb056e3d8e20590fc9d8b137c9138b550c5e3b144d682b725f13b1626f8b550c5e394412e85a50922179c02a8cd09ca349bc5498a6112da30fe15b929696ab137c212922704ba16942488c3f16aa29b45518aeb0812179c7b24b55a4de09742708e511ec62aac4c7840d056e3b1402a8b549ec713842f392f32552400a728ca7514b64a745394c3f9c8a045491384df0b4a18bc61f926f260649b261fc4df0b4a489c7228115187e394415b897a9ca3137c2d292271c8a04543178c3f1ca20bec2048c3b25f93946545896b056e4c0a61fd26f086a30fc239905b22c21d5c3ac875b0e8a1aa43e58447210e4b3a61fcc3f22c13916155879f1c8a09b414b9306987f49bc3ac875b0d521f2c61f92a72552299261fd30512e5137e26f84d925a2176c8b19037061a2ac62ed8f6705520abc0c081270ea209b46198297002a48ca3a8c1c725da40ca26fc4df244e1d4496a8aa512fa2aec3178435056e4b34558875d022a13a43a9849a8ea3489c26f875125ce25dc5518a5b09c2120415b84f50912065c61f918a8ea3489c26f862f1ca24a7c4bd8a5f056e11cc3d88751155d394626f92271ca213d42448f62a2b3065c8c54f6388e613847fd4e518c5e259453385cd056e13843b584770eca065c8ce44df872a4b3408a84f50912137c7288adb13122bcc5728a6f09d210e423782b7187e40ba728c39525aa489c7288a85133e2c9417d847b056e4562728c62f072a4b5421a8e5105f611ec74290eb06f20adc4d64e51952629ec4b684e9056e40ba26fc395259a04549138f6325764b8420484811ca2137c1bc8ae0a5db37d49194e5189023b9472852e1a55229d295dcf63072a489c82d92bb0b9617644b952bb872a489c96681151ec6416c3178123024e4bb495d82b712e54aee2708435072a489c97087570eaa1d143b284f508ee122407984470a2203ec72d5233a57e009495d809f2465416e27090789ec70e549138f6314da261c0cb8409056e120441c4f63872a4a7c9138f6320b54c560709313839e09ca82dc62f12d62d7e23b82b7032e10345af4f63872a1024212825d1ec530ee2398c3b20b54bf615b8992a2b318bc95f86750f6243ac3a484310866113406d8273039e01c495a86290c8e2c1c8ac8992a0f30bec204847320f213e2976c75d0ea645823cbc7690f2d4b3e97e92cf14be272c27092eca007179c8018a5aa5fb299c97e8ad2a6234b8c987c03702c94c3653684091d894b36966925f0f3e003c01183190af14c2e2f38ff0a06f4b4426c85db206e4ad42ba530984fa0aa2936d2730ed61ec43c787c50eb649b48b0930513494c1e608809102f646ba981d26f260530461578c1105554c1680386010822224a981c76b26031e3c97fc5e70c014bf62f4900286270c4c2bc52f9a5aa4be456452ab8c92497c01192aaa5f7109412e8aa514de102c7b252f98b5643f42058a92a5ef06c42cf52f589223cfa979c78d201a1a5a94ac78f0f1a42c494a52f1a51646bc977c09509f94bb62f3863f0d212dce3b58b72a5d70fec1c64e45855e0aac1288e449db34a8c3d8875b1db22ae2974c54d0af14b6e0fa82aea2fb18dc8be5227a44e4b6a973d2e70bb2172c4c752e7955617344bb4ed986f23b62972d2cd0f3e497c2bd800f0d164b8e0b081650172021a970c43520354b7e2f385fe9c8b391410592dd801e008c18c52dba5b6130c25c8aa2a5b72a9425e8ae4a5b34b343cf8576a5af15347a5529fa53e172c2e6897aa2c310d48b052d5a5aa172c2e6897ca5ab2b242ec89aca56b15442a792b497c3171c5f052d3856e48c2968c4d90bb6004403e831521854b3e2f39002863718fc18d46ab8d561122966c55124bd4b2e26084bb164d4b0e13e92c2a5930fec27e516380c2019c046809b22c54b1e21990ea9d0b12ec7424f679ece4aea962cff91d9214247fd52ab803e10fc95552c38d720aa2960c4b915d94aee95d92b4a57f018c00d925ea06f023c0508fed085a0f3a26fcb8909be40da95ec54b0bca16f2728c4b90a1e394424e4cb1856e32c295dc09f04154ae695682ab256f05ec0b050ad848e42b2156c06300ca0ab295ac025024e497a7e4c471090a29ea756cead1f9214347584ead8a0e141475652b39d5e3f1c2848fce9747018c5d152b18aa206f2957c1a302c54ab60b081650172068a861d0c307ad2d9e9378ac916ce2c923cdc2a90f3618a2955c6750aa218a2954c3790f0149be2e3926e9d8b120476252a78bde4512952c5c70ba6269293ac5c724e9) (ReplayFast.packedGroup 6 0x1a443e287cb0ee242c43b485bb0a2a10448dd855f006230ba5c4c39925062e244cd85e70d2e1f143aa916113092e265c4875b0f964452941c399132626940cb846b0c7a179c900d2010a2149b6316905b1ca212e415b923324da2c242f3819722e61a5a936d2330c7a49cc014c2b70bce4bcc34886030f9a142c01452338972138c2818b090bce180c3cc8713245b0adc73d522b898249221ccc4e1073145662f38f6c9feb3fd426c92b901b60aac92f80230f3e19d407491590c8e192460880a502f609b419e81630cb6197c330868d07960f341b5825f2455456682d8c3a9feb03a48ac84d90556497c15781bb245a492c608817b02c6008c8a98647014a0cf40fa879f20b648cc318862d0cea1364136865b0cbe1a341e583cd06d6097c7fa92651ca225ca932c5e71b8f371c9115233a45a454c3cf866104d948b682d925f2453008c00f843ea447151c2de505ba0b62d9a8a9c67522a6497a82dc12b20b60aac15786b90f3e10ec31386212446134c07492b9091209b406d8297182240dc04880a5251605ec91b842d066a12c4332859f06ea097c914922b94e2217c53e5229a2b248a423b92c4a45329d49278a72a44729545b3520989a604ac6f984b325164b225b3c12b055e1e7c5b3826d25160a5c60851e195ba18f490451598b9249a252ac12b14aa421e3cf9079852e09b252ad07909a604ac155925f055e1e7c60880230d7209440dd826d014a4a2c0bd85f90cb6199c33284b102c638c41df8a54a0f3134c33a90370d19416e0958bf11be60e1494584fca06f134c09582ab18224a2c0bd84b10782058a801c4c109722b9a7fac4c1097229b24bec97d0c09022e04586048edb1b2c3b64fdfa00e3d9e4be82ca9ecb10141e846f1965626942b182b70ee61bc27aac54b0c8617940ec85829e6f1c2c37782189e270adc4d04ed987fa474408b4ec5882e3fd23bbc44b1fbe46ea393c6c70e190d563bb872706a93a1609592b89c8b0de418084f91d0a1d1c08a877f24460aba6cfc301258d25fe4bf91e0987719d492f82af003e30ea65cc2ed067930ee011843f22a92d7e57389870c5a39421d5c40b07551e6e33a879a88ff12042358a6a81d303a4095879f04da2d7c943925f002a11fc332869a987311ec2328a7a96bf03a409582af09a619d45af869b0d1a2d9c94592f1180b4bbc0d14b6789a612c461a8d05197202949574b5f85560abc128879f04da0a5c72282c70b5602440bd91af25b12d5642f899c964f1734914497d8d521c3a44bc62f098245e243fc4bb086a09cc2bd80db1e25137e06a80f488e718bc728419f814a10aa074c4730bb6067c79b84df01d21c944d68b3b0e63174c3a847258bce171c948447389be4b540748473182e2c92239c4df25aa03a4319847315e62b2423e865518ca194c60287a301b61d5c3a1827309f21e7c1cb811524c911ce26f92d501d211cc074863309be4b54392847d18091c962f387910c01137e26f85db033e3cdc07487250e622cbc95287518bd24a42398c4e108122bf42f484830e611c9639292a5182d1c962ed830f09b213842048be10bce4bcc3c08375079e10142ff44df81d21c94937875109be2b023a8d26f0812137c555472581d249bc60b451381f6144226fc483187503a60cf84df01d22cfc44b8af30b5618bc23f89ad056e2d9a074c4df033e03a418792d10bb63cdc3a88b451666138493a85e9213a3bf2074c4df01d22ccc2708b0115ae49cc2068477206e30e2074d27301d22bac4d2929f158218bc5af40e9833e13840748d9f131e2aac206819717321f0c28944df833e137c392899f164e21fc57285cd0b5618bc23f9227224a267a392c4df033e1c9418792d10bb63cdc3a889a716aa2cc2392c4df0e491e5e06d8272828b0adc0a24725a44e4a7c3928aa3081a179c3018ee525e51c96317929f0e4a1034728897a8e4b179c94f8477032e180c3cb851689bf067c26f872525a2176c79b897d135e2cf45aac5cd0bde2ac63008b550f1925f62ed830f0b564a642ba80630a9e2ac2392c4df25aa25f455283790e4925f631792d5244e3b14892897c9d8b10d431792d5244e0de494b928309d20adc4ca44df833e137c187928725a2176c34d87518b564a642ba857d00c6049c091854f0ea1394615b81971543481433f44df9542137c3178aa12546138425c878106f2260c80182b708be3b62550c4e1033e03a46cf8e510f020de42358aa09ca3138425c92a912ee065c28887c3173136e61fd811e9b3f4afc98a92b508ee16ac27084b9206e1d942878511080a062c6dc811522c21d5c3a28d9e9b734b6495591af012230426cfc435262a4afc2d5867509f2111c17a80db25ca15e4137812702461d441b9836d0cc20bb261fc3f1023d30ee2068c64982f179c9484abb82aa09ca239c47313111c962f392950c01137e9548aac833f137c0cf869b250d11fe2ed92d9024e4c5495f92b50aea15dc18690328813138431984751c91067e26f840925aa067c57a898915e62b94239caa50c5630fa0cfc40925aa489c26f8473033e2cfc5648a93135a3d5417d92d288e718bc542899f08fe2c9a0cfc62f08124b5491384df08e61c9431782fb157611e40cf4abb987e26ba392cacb12fa11fe3198479182d11ce3178e508813489c26f840925ce3d9c239898f14ea11fc58044739d8a)) (q (ReplayFast.packedGroup 6 0x6fc8264ff38052135c33a90dd0c5a46548e182bd057e3fcc8d4d2bf005204ac92f9065002a02a41c284f11761465681b8ff2a2f345e425d84bd155945e657684c7158529a617f8a689e270bfc8cb4e4996022b5c15b923a9b3f2c2c6cf8ac2984b10d421c8ae28ec7179410a46778842106405440e9a38a406a014c6770ec603a40148b39166e26a44c5c5cd182d1d8e33b802901d21d8c5a184831316130457c498b81d200a433b876316862be44c580e9005219dc3b18b4316be2be24c5c40916551d8e3b1898b098219dc074919515ba18cc90a498b8ec619dc0749195184a262c2e68633073239224c5c62b22f23c4c15b84091315309607486770ec6465409584d3184a17344c5899710be49dc43b5195a3c611a456e4c258ec619dc074812b0f3e09cc06d8c25232a0adc2348b5f131530963158c2523c1465615b8996a31712f4564477b8aa61dea287c5c90a1d14562f385150d21458693080249963403427486948cef19dc6588af30ec6448c4d682b7205318cc7b2c6a70c9d32c63b186330cee32c47b2847d131132c63b1867722c218cc32787a30e8617248148cb1131206fc8c3c4bb086a465413951618ec61e54319867722c145ae27486aca2c340a44cf47958c6604ac26982af03ea1e528acc02303a1446e31e80ed20fe423688d8458a10f07d48589222a05317240e08cb09ecb151c2e4902897fb18cc72447958c9e1e8c3d090b1201a2ff4846837509ba12c233bc7630f2a19da79bc2b723fd3a7631685d71ca131be2e48cb096a300f45a84897856e269a3cac4c108ea2d7c2048795134a175c15b88968f2b130423a8b5f0c66172465881bf04e6036c3ca4b5f8c6604ac3cf827301b6193c3d187a10e8640342239159211919de33b87630c6603a45af9249032e120c32792050f592d7e2418e9d0c66193c3d0900d16be138484646778ec600a433b812b055e07d43198c6f09ba3962637c4d3025612c4241837518dd30de163825904aa16723b1c0e900521d8c59c8afb0c5e2d0c4da85cd09820adc3b587c5222a2c623b1c0290ec62cfc4d79087186e4b2c8594c3780521d8c4d782b722be04ac61b4c099e6e0b2a5aac6ef0e151d8e84384c1005245ac4dd8477032e2d544d384e10ec614444c1876509b21d0c3aa8c091eca45825aac0290256134c95c80db16a945ae014915f0c5a1304728515f8bae17244dd50878052421c57a515989ba10c46f95087932248b4384900d222a2b8a3b0c7610829409e17a83d09e2b1e7c157827303ea036c78a5019a2be195210ac5d70c5a1e4c300878f0ee242c48b5821524453fce89289869d3b175c2e4898e9963193c813916a96cf0a641374aa1856e2a823cac4c108ea193c3d187430f2a111c21a92fd1849298613080bb017e058a4cac29904d919de5808cb1131d0b3e18082ff14c100a601480e90cee2bbc33b802901d20b3c5b3899516412c368c3878c932b00a40748677166e179c4d482b70b9a18bc25d8792859f00a4074867713522cdc1678b2115de0adc2e6862f097640d2167c02901d219dc4d484d9056e2cdc2e6812b161a0abc2f3863d03ea1a4c3e287cd0dde1c4c10d82cf00d23fca4bcc5e7242119de4ca80290cee00a459289ad056e2c444bc8e9c8cef04ac84389ad141604ac3cf8b110cee03b412e81c11c0d2c0e17e8a6e95670a5c2d4904294ab172417f847b2309180e2e4884122d5158631e843909d243a434a45158a8e17243e287c90ee21bbc85886a90ac2087c2dd85150c05265652a802912f240645598115133e26244a789950bce3fc421a84bb09d243a24bcc0e90c92470c14b82bf187609b41378127007225e2559c02914aa19dc80c812322b20aa40fa918b15662c0c4fe80ed04ba386a559c4bb15b613a4559518b856e172431686f90efe179c911515989ea0b1c12c824b2166462c25d8adb09d245628c5cb0313fa03b42f38e26a167172482dc62d2249406652a85c918760abc3188ffd83ea49927b2c0db022a4ae25c2c06717092ace2e485e70061295609582af0f3e2d9c55985c900522954244826d052e30447b29037014a30e491b8bab0cca179c7fe4ff58cd238927b2c989186f0b2c38582af0dde07d40e082189567134c09585c9005219f4559920916ce29543108c390bce3d92559c2b71311221e26e90e486ab01541aa91968d2f221c34a467781f203d400f925e8a1f438c8b54031a44642cc34b402981d2416c018897f0a1e498c33b84f51fea42ec55980290c5e2be4305867506f246a48d58c370eb60e4417782f10f9618a4925907f0c8e2832559cab3032e11ac8c5862f154d3fd658290bb032e11ac8c5862f15cd19de33b80289d0300e4161497981e60b0c149450f8c5a00a6074803112fe416c01484b909c239444bc898113361034287497989c212e42f3878106f225e40cb846b0c7a4802014c02912f6130c94140299ca2130c9339233155e18f4014476388ee3912287c46b0a1e3a043b1403181d226840184f65a5720abc8a980db03ea10c478acf1524452e2607e8e209343171c9344031806203a482d8ff5022a42ec4d084b917123944303860b20321d6c3e58694934342ec4d08b2b160a0adc0cb85e70c7a30be8b986908a2b01a417a83751ec900c67fa811520b649b41cc8b89098212e44c989a5032e11ac31e85470bce) (ReplayFast.packedGroup 6 0xb4c0ca818d207530be3928abb842a268413480068f2b0ffc1b8447988fa11e2134c45d00521e54658845d00521e541348b0108ca2c7a134c45d00521e5413486f19b3e11ec2328a8287070e0c822426988ba00a420e82690f2a18b428a85e71576062c29c84dd0de12aee2f38abb09762a8255dcae3056e18f42748c2e84d304ac1558269057a46a23cac69921150e0e5f483830dbd08563ca8215000e30d44c2c47d090a259a3cac215000e00a422e8abb083a11b4242847d1c891d3e23e8471130911e62388ae088db11b423c8463150111b653a846d15c11c561db868c84d300a494581990a7108564d08007186a117410a826900522aec20c84d70cea437434c90370f2a14ec09184fe84d332c46cf8e491e0d085601481991822045433a845d157614b481b8405042a1c541348e768e2b11ec232896884d31d3c2f3871504d10856014867508ba2aec2969037042a39dc783c47b08ca2a0273bcae108de29d210ac2151c9311ec23287fb139d085610a874e9c8b1fec4e64d9f95c611bc53b4c35800e1174014841d157700a426b8c350a8214e43438691182204ac27f80a707f6367c55d9044986b00a426b8199186a3044139812b02a6367c05384ff0a6e1a1c5f483d49b3f0b1c60a82a899632644232899c8d5b191421c8379097a13a4356926b09311fbe03887ee978707d45e14c3b825612ca61ac19902a230425e1c3750b812d7e0498091058d1e5601484d70cea304494581990f292c9e170833894c318f4658497f856e4482356c4e912fd0e8e325859a800f268400383a30d5a19f481446ad982e29844d286550d5a13a44cd4a69a23e1952530c2b70c5a402a4bfc43920c11e564bf816287472684003812b24be0abc007802303ea29a418f83a30f2a18cc5af864f098e1e8c37789810f0b07043c243a382561e7c15582af04a229a401484d714c21e545708aab131e18dc15b8c65038244841d18ed494d304ac3cf826d05560abc128864d23520afc14c4a55860229a24bfc4d70d1a0f2c8dc496b8ee23c1a3fdc2b712f108562f3896b04291c5638a85fe8ec7179c301474f930e186e2f3821d8382180a003c00712fe08743a7876322f21fec612862d0c36391472489ba8c37260c55c82b70c351fee44b8d9e8ec71d3c3b189bb163e2b5c21984c71c911d8e09582af0ec630443a782af03ea0aac3cf826d0502454c21885e71e2a371c263863d15711d8e01484d7014a13cc61a8bb08e9f18b45718991056e1d3c8bc90cd15d91d3e5808ae30c7a04ac7fe82ae843b00a426b86750bc24372003c00704391a46091928a88af18f48468690843b457c316821d160226ec58f82b70c36115c599461b8976433222bc9bb056e457c01484d70256497c157820703ea46a40cc816300d249ec10d421da2be087422b85150976179c3a7863d0c351d3e10a899c8a2b2c2c31e8897099b179c94d445782561e7c15582af04a246a415f8994843b457c01484d715c6264431e82b7043a2bb427481c10a29087601484d702560aac15781f504a246a427981991762058c1ba80690439001e00386750052135c4d090dd0ec6133425d8a55131e2b8427484390ff60704570863d0d2a1f143e387c90ee21d3c354856308ae0d0430247fb897629d43fd85e90ff22bf252ac5e712d7180438ac5e725e6125494a46f1a5e61802266c02909ae19d486e8763000e26842668b09134a2bac219871515160bfc37880db08921d1c3ba91968de3268401484d722561bc238ac7fb0bd21fe459744cd8052135c33a90dd0ec6133401487150bce25ac4208bc292d719f453c88878c7a4a6a38ac5e70ff513ae1c7873c899b0e54280813d099a2b6438a85e70ff629b4300878f25e64a543b884eb23760bdc1bd47fb8d32135c2438e01019205f40cd84ff014e100c1308f6a8ff3191c3fc4763825640dc1558445857a0afc8d44007800e2684222862d005225ac44386470c921fec3b18973136e0bfc2f490d518fd221e316896b086a124c61d811514aa1d8c4b9888713351d8e316876305fe4b4a3b1c763150129560148699090e42243fd496b931e1d8c570488789d20bfc73b849a888b268422280068ff710d4249869909ae107470080c909ba05f460884ff022a054c1fd849b07a2417c3ab4763856e4332222c445086a124c014869909ae1fec4b586310c8e192424885e70c361d8c4b484871c0203240be8fd320ea13fa3b1c6990c5a1d8c53f8e01056e221a4b5c445086a1fec249802918760454091896b0bce06bc10a896892d71a6426b841d1c02032427f815307f6409c8c247fb85fe46123fcc699090e424a222c4450c62191c2f3861b130a1d8c56f461b89d206bc34881150f8a421c1574445892630ec08a82698bce06bc10a8984835f18f4274843921d21a42064c699090e4622003c02909ae268434c862d05363fcc4b5827723860af415f91a9000e2c244d2863d08660adc87290eb09ba0bfc7008a8a800f18b42a3905b0ff21fec4c985e70c7a10cc34987c50e8642c430d8445088e488c18182f9019206bc134800692d700a426b867521ba40dc4d0862d12d644944d2496b805219d426b90dd206e3fcc4b590b3129925ae316896b0c2210cc97e85e71a8d25ae014869909ae2c9c4c98a55223625ac26e8e00964f18b415b8b270e92111c06d862d04e6))) (q (q (ReplayFast.packedGroup 6 0x415e82b890f08f623c282bc46f08ca23ba470c2b905622382288c19720ae1442461c2b70572230a9b8c349068233da9b7c4c909962aa29b6c71322514dae2f9821aa6d310cc231844682971ec436b814aa6cf0ac43dd53658ce6133c34653638bbe40c2826d20503ee413437653618ba644929afce9b020238a29aec06100c6057c04b808d0346135c5d1535b8132025c9ad51638872126a65ac5db22c60c3c94e4ca1996a312410b8ca0a6b748041624c338bb630ca9acc5db0ae94cfe2a6933ea0eb1a6c27e864920e94d5e48d84c1126d239626284c11229238e47284bf0976238a472c8e5099228ba882c3d907aa0bd41ba9104a6a74d4c9aac20505514d4e012813105554d461c284f10959499e33a86731489462e933918b16494d3e11d80bb01094d3618091baa697173c300513b8b9e44ea9a4c3b9017a0fc42144beb878e2faa9a3c48315e14d1632582948a1f143c4254fdd9fba0e329a1c2b120694d06850826ca67f093c2d1533d838238aa99dc2ef094a045a99cc28f0526061481d80f2a40b0acc9025337840a0aba99ac03301114cce2ee81cb1d694cc62ee8576a517102c3024f51869e3d42780c18325153b766678f0103da3b728ecc17102d631b21bec4cf09ae04d216cc2d906fa4764183532f806a43d2996c22504b945de21c9176a657179c2de532988064402993c5db0af94c9606780d1095d4c8e58e846515fd4c86310828e84a7094c10847c18b8e4c843bf85bb24fa18243e053218f921be43038692a10b0fcc19d5005a10a401298fcff123f62e6298ec537018214ea906c62f09921daa719d20d021a0404719531ba63604340808e20a63731c40818cca9c3b3884638834b1c3900b6013802d194d475e1fd84a923ad4c661708334a62f030c214530d85b60f9419453078ba6173c4b753058c7218dc4e75303812202942144187830e03da967d2cf2506316a97dc05d00b634e238cc7190d694be62ee8574a5671a642a04ead9d5a4aca956c54d0b4a15da127c1b7049e07925e6d2ad02f20582174c3f905d20cf21d4c3a9043d2d1e2f4886d0f922f343e64535849a2d1c29a47b586ce1ed2979d1f9096612bc2bc92f185c64baa977c25703d540662198463203147e631384af09660bc49754cb1a3f211323afc2b905991d3e3a78cb089df13bc08e90cb0ebd4bb63be87c8a27f21b4871913ea0e719cc8394f099e1216ea973c03d18cd444e1dc9112a5cb1a64243866aa5c3175456b52d9840600a2099c17702654b562ef825ca5a706e40f4432787ca0b6c19352cf820e04046c84e638c7a398c88a52cd8d46076a901ce2908aa3dca71ace3524063372964cf7f0b023dca742c4d31d0932be2618caea58f0d147f252c581fa03ec64f4cd79956160466b52bf8c9647a2934c5cf2139491e2e992909c03135470051c389a6470a73bc0811ced032626a80c89877134c61d52238b92488a91cd239248d36fe2ef8dbea37717248dd4bb389862eca617c4d3185d486e2ee9268912b033444a40e78086039a1e9c62d24350f461e9868b07a14aee316876aa57312f435052b58076416407152af8aa60cd2955c03b06314a8e2e385d115ad37266e48cdb01fa38ca94fc4e120fd4786031806123c14a76030806707ad4a66031806709654a5e2d08d0aa52b0a043144e4580c6018404680971c894a162be85770a9e0c62918c4bb2461387e04c8e1ea507041c07d8c708b27164c314527b886a112a93bc189058949b6325859ea4d730ac0bd818102c549a62a881c50aed499606881649c97024c725526382ee4252921cf0503da334a78cc025024e0aaa779cef31a1607b478c523b82a248ce155817b182148561438628a40b07dc10c4a239446290425e8a24944712e42618a22a403018c03282aea3c7478c57a84c31559478e26084c7159547860468097255d319e0338c669e47049c06f81649adb3c8c6b682171db52ed65da84b08a2f130428b425b811a026412d51c5817e068a8e1c0df025205928d5c621251d30be0948c2ea32b091c10650ff85020aaa5d0d09b17412d960178b649b57060484a4d9982c6059c87f813698cf0b8c012456d8ada36ac63381011b3131f60ec8af08adb46242b68c7ca31303ec07e8c9aa30b094410850b7803e42dc09b438b85de0e2a8c1c293178e0a3a8afc5e3000544ae15b82caa21310fc068826ea1fb09540f34121824205840bc80d8a1d30ac41665093869e07ca846c2b1221142261599108a10f0e1c1e7506189a610f4094906125d612ca830c4d31c9212bc1c68129209d417e612924315d93fce7f98dcea0b740cc06f826ea09b1cfc2de4fc989063f2281dc293206f035431450298aee153c2a882731b3f037c01246b38096027c6cf4037806e1aca813c25703cd3ff67bb850d1d353b967728ffca017072c11e50078102460a7f9cff31c793ff656d84e915c93fce07e8ce688ff11dc23f4f6b8dfa1f1a7abc4d721b93c5606886289e0f05f427e4e7789b22f6a724c4d3095939160d1815e9763102c5d84d9f80920274162828c986b01d40b14c2f887a12ba5d8c5d121f92aee2e884c7206920567ab881490c337cc5d8826988760e3210ac9a1000e08546178861131e11f41344861800e30bc4d08abb005214041ca847d056e218443184850dc64a443d487ad0bd617b43548713200e) (ReplayFast.packedGroup 6 0x4e9e9d387a2a7d7103430253e98b4e3ad26cacc5f020a36529f3cd2b021231560818c54a7cb079c8ae824904694f4e29d81792639222e01e857111154c7698e819d0a754e9e3a18eb6a3b713148ed53a581b21dea67cc75d21ca43bc3098cf8a6a3098c11a4dad9b5a4b1470252fb8b8e2aaa93ecaef0b922bca918d1f90af548be9e98654a457065c0c78934a443065c47a52058ba618028d5c5d5245d418e0cb9062a31318f4910517d8b8e4caa8bbc5cd24093fae25e9176970f05f45c34fdb803e3faa3dcc6271fb508562ac8214800f156400343e587ca1ee2839c5df20e542b611190aca103089c840512f899e4d42889c3f1222544661fe8baa9c031a6470050e982b24e92854c151274d2fae02c92fa82ff05fc85440bd817a2faa843c62f22f9371e2e48dc69fbf0adc7ef40318b9200c2830c5c724f905162e981449c63191c7184feb801a41827edc43b23553f662e98c649a0703fc8c44cf985620a8a679c4d1210d1bc653586f0875b130c1d64a858a0248aa53cc4ab2231141653c84e315090eee2828f76817302e41dd44a3830243020abc183019e055c25146df89521b7a677c62105250d1e6778d0306960d1c1a18cf299df3f6c6778351069a33e2677cfd906a633ba7edcfeb1fb50cae1958f8e8f6313542ed841d079f0c3c1e7449984aa07aa1cfc7b124621d6c1cf8498a0c743a489790629073064c41c53e3a7c200a29cbc4e3272d4f862ef92369963037465853df8366094a5a5c37316960dc29cbc193272d3c762e88f1c970315348f28b810b3146760cb847723394f760f081bca1ef41fc87b87c8a3f718f489491fb0d29447e88f8650a1f705bc87d522f898e48ba9edc5d323014f662ef91bea7af0ae481a53d585721a829e9d12f21d14e5e83f91fb0ebd3fae9cb8feaa7a34c742148536a79f179c2f48b44a6bf4d7c66953cd9d5238e40808ce0a79713442ed8387061a0f5a811c2bb00d6132c811821ea793134c09592e2a78f18b43178a70a78b1554108496b8b9e179c4b591ba961b2c342ff4a6b890a11c423e8a6a987311fc61c8a6f08de2b6a87dc05d21f54bb601d831c893b12f424e4ffd9ffa3de22c1c5e910da4bb42c153c38256497a0dcc291052609540dc4e0f9d16383c0808caa9feb093c15482af04aa0604163487792ce036c4b48465278621dc83c825d12d2251c34780ed1fea38629e1c69910be25b243bc9692116251c34780ed04ba3882074c37901d216ea38cc545273d01be22f8876805f00bc182871900dd4f06021804102214dee9bd859aa5df162497753bf861e4c9a723c2b705622302678ccf3073a33c270acd351c8d085e10b8e14a77b0bb419a53bb801e007c0714b7d81262df29dcc01f00464b74619831ca76f038406f877aa76b00ec5b550e3a1c646ea1ecc3d909a2045c1e847b78bce488a1cfc397073e1eda9d9c163006605829d8c039006a05929d7c1f725791dde1808776a75b16f48b482a0a2c340048b053ab9842072c9c653a9819e04d26a5cd4b07423af28e5c03323954e9e067817702694e9605c93a3806602129d0c2ed0671454621e843b2065126e25c84e122a2126a744c023041d3a0e7418c8f03da3a228f3c01f001a074278ec40d0bfd3bde17883909a273c7477b81ed1a253c5e8f38f16a17f42fc328539f860202da189c54d0b4e0c4a9cec1c9273703841394f67831e0b3438984cb0cfd307e0c78c1e9b933d9c3004483899223ca0a0c1411b9211f42418adaa68f11f49a34dc9828237245894e61883a06926e4c14108ee2b8a583cb0709c62c8a6c9c183212931766e48c5d1b26042c6394c5d820a03fc62e4def8c420a42688ce611a2203f46f753998146079a9cbcd03069e33ea9cac0d305214e4e2a782ed05c21a0c2bd53918bbe10a224ec379177e127268ac04b1a2938ce1ff8bb89b1738cc6c5538f81be42d295ec5c725794e362ee857aa717049c9c1538985ea0dd473b50318d3640c29c1c00d01be4b8a92ac1c324a94d5e9ab84c9098a2bd2965c5df00514b0696592c115e94dfe3448687079e0f5c05e8082a00f177c803537b8c3e0a3a826c5d30bca152c82651f18d12059a8adc4d107b10efe1df915a9a2b06c48084c45988a345268ec22104b9128e2518134828747cc0a141b98372079a68dc24723e13116622938296930f7c1a08b489a3310a426a842c97eb030c5fa4c45988a345668a937b1a3640f468c4c45988a346e68c824b1a39311600c8013188a4dfc0548d1d1a3609fc5af537f812a4dfa9c3c117071a134425746c3855608422cbc5910b2e18a22c9c0ef0d860c9a2c7c58f0b254e161af8b60a4bb49749305383988a03ca194c3ed0b020ca290ac0d524292fd61268bf48d471a8c6315005856240129c0d1550421345e2c681e6988b345c622537f84c6346268bcd17020234540c28d1c9a2f345c0bd8d1ca6fb02fc164537b9a2e0404622501185ce404299dc3fb26753f8625490549d47169c2ee8e029a07340c67a83491fc1340e1a083451a053826136826f1bcb00e40714d8b9d4632440828df89a570414085810d1b15085e70382171a55376e26c83ce9a47382466a4d1f9a3e376a690cd211bca0e846914d21874e0e5c6905379967e11dc58042d9872e0b629bbc30108661dda9bac03d063d20e615c84c510714dce15781810551)) (q (ReplayFast.packedGroup 6 0x22e200bc4ed004e01c4334801301de20fc2d388a90b9e027c047826306ce0da402482d10596063c967867d0fce036c4068867109e21ec9bb88b8802701c422e86550f5a1c4c16884ed00e203bc22e86550f5a1c4c8958009002a004c3f785a703a21fdc3f982730c6e10cc06d82cb0cfa30b2009c09f011e0124009800904c6005c07192ce802f027c047826300924a0c00b84ed00e2063c0b8836906ce203405080ef004e117432a83eb071a189c3d187430f4219a4963809f013a0b1461d803f10a2298442a403f9d6e00fa1f5c07101de13b401386690532192c026804b202505c604f808f04c603bc01384ed00e219a400b80090b6e1f5c2a681cb02b60c649c640ef804e13b4038866908ba2d1c4598de9115d01c6013809f009201c4077826b0ada40f40248ccb023b2e246e040ef80e23b048f986b280e3027c1f58729207a1acc04f83eb207a0124638809f07d640f40258ca9013e0fac04e87290d9640f4047819d02a204f436284ed004e01346628c8708a601c413b81d9053216a443a4071819605c40268cc500e203bc2c986bf196e432c08e84931fd91b2e04f804918b21cec81e86ca8e77042c08281ed1b191ca61f58027013e0124135903d0d96042c0828d908d97012474643eb804e0124365826b27ce0faa365d1f300960124364d31b1d051b168f98071009a012436286c918e2484c66246c999961b1601386c50d9203f4359826b1b811b260248e208d8b0414085802700921acc1358d908d67012c35981051db607b477f46b38096012470381ed1c1917ce6508d6d020a085a276c0270096027c04782631dba09ac04f808f04c6370c0248ccf01fa389222ccf0303da33421f6c5e52409057e043815e87d7012469583e598da03fc62b41a38c6a171c2f2911e82b702042ef823c821f17747ab406d8f860b42013c09f013a012c02481a31b16383c8f6845d004e01b498792bf106a2172036c1a3009201b40138d8b08ba2ff2036c0490346027c04e930f09ba009c00980090346482c07180db23da01240258e0f01420a3467791e9257e1acc3188b4d1be6194c9e68581110900fe4358845098e4da2013c1a30092362c6fa848b0346482c6fa88670fa2004c00480e30092362c22e83ed067e33f404f809d0a0221ec21980270976131c446884f083a3a8401f8e352236147c40d936323521aca01fd1ed07be01240258e0f007e11542768c731bf202cc20a873d0e760e3c39483e50bda090471793cd2232385a013cdf50092068c6c5887b23da027c04780270a3e38d422a82631c31009e0d1920b0026002407184d719fa1a346fa88670346482c06d887b22e21d0480687470be6004c00480e309ae09b436281630d92009c40d92bf10da22ca013cdf510ce068c90580db22e21d2c36587410e9a10cc31787d100260024071813d0092362c22e91ed0096383c01f82770c8a03b45f98c73021e34b422c8e1726c202cc0c6802700da0fac0ad46c980924d7a362c0690b8a06fc1198807056e087a0d1cdf5034621ec6fa81a310ce09bc06d818b0d8a03b440d92bf11661b243a491710cfa45ca364c7cb10d91b16232818b021e1b1436487430e2245c433e82d28347068c13b809d011e067413781510316027c16382ab280e03b4428882108fa48ba0d1c09d011e0674137815102b2036c0d184d703160fb46fa804b00921fac67791e9257e09b4318880f08fa11c4428480f802e193c3d187ad0e861c4c1668b990cf619f44078653089a4da443582f50fee12cc257890125d5203e0df885d0fe6485c0e5885a8fd733fc409881127fa193c21987a30f5a1d0c38993690892131c17a880f12022e643f55407809238a241ac581201d0fb66fa9407009201c404f804d106a123481e83eca80f01249b8c48d1b154c3e163935e9dcf4bb41374df59bea4c3a771cee71dc54c3e04f809d058e023c1318f309dcf160477352c7809601249a282988e2b1c5471e4fef80764c3a788c62d1e2133fe31b863910251abe3578d07258e3fba357c6af26e233faa02c0d725c5500e335861f0af117fe2f283a5874a17fa8c9c5d1232550062a881b10aed02b61ce80aca74b3a9c8ecce370202337a6dec0631b79434e37b91769d870c7418c85db1d6934fe02c805f1a7d0e2e25283fb0715046608c85608f83179c3e04d4b9a963b0a855c62d0c5e2bea7dfc05d00b2017c6ae4f419e8a114c7a04c838ba24d0a023c2d7008d1c5638a845508a23ef238acfbf08a63f3a1f6cc831e71011e02383ed21a50ed61da8714a10f113c7164e559b6608e270ac6730c52384e21e843b0049356e17790009a6b189c9d2490d9a6a385469983a71ca924062ef8e6091ff23fc486890116a6421a641cf3508a63862635cb8f014e356a0bec54102fa14da1d5c5d105fa0eaa0fec1ad048207f20b6d1d9190605b46354209841242ac14745bb8122029421643a5874a0e5c2dd40438086011470953ff8996131c47745ad8b5a3eaa9fed3fd08ca11f44fd53fd93ce11c44f953fb887a038a9fccc1105814fde26784f1096133ce1848cf29ab7030c2164a959f9211ac54a43e180ba01646ad432787ca0f84193414b8572052a8b9d17310d94fd67e48a8309022c4a71dc44f08a238ea08dc18307f6425c010811aa7e702042ef90c2a7e317443ae53efa77a168a9f6c5cf27a9) (q (ReplayFast.packedGroup 6 0x7dc5204a2fa4c607dc51784b9146149968018aeea4c749cc579525b8bce4812924c1f5037948be917892d097a242a917c4bf09962b0290cc68b0d0618a478a9404a42f050c154473b85ea1cea8efd1df0c51484e2f39188a417206c45451f3825630428eec02305d61fba189c1cf06253c0e10281bc91ff2d4c47f84cb097e2a8a48bc91709821324499491795e2131448b4909a3ba4dbc484491f923e2464263890a923f13242658aaa91ff19f45a98f0311fd245648a9369123d47b6714810519a542ee1549373058d3c6685d8f18a3d3049c012516185560aa409192d901513c46113816288d311d42348ae09cbf0a648f54dbd856e0ac44af4aa7a2c22a9a583cb0709c2397a562cdbd1e222b12553caa7122947769b78916a38f0ba41b648cf85720adc46749e38262497a4eec9dd13c6131c4f551b7941613044f849dd898613044ee51a9814209ba8d2c2b705622512869d0d313d6131446b51618992131c4834de584da09bc8f38de49b1f4bdc3f748e591ca363c57751559272132c5664f999f3208da8a8c0cf182145065e9853aa24f171c2e98972a1a7132490c43c5878a0c5a865c77b0b35431e2ee81cb0af943066198538950b2a1492484bb133d419e1869358a0b708ec11b80bb2745408e8ae9022a06f3c5407150338ba24bea816c0350072059a75ac8b909592fbe2e385d3136d2aa65548ac7098e2bc25c0d2e917020d8c75a868b0d0e4ba42a08bef0a792e0675a868b0d0e4ba42a0853b06ae2e02805c5dd201540a612e8edca047079c1248236976f09245db50158126029c2154bef97de2e02808c1e30bf10fce1f983f70e3d402606782aa9fdb15f4942803b21693eb617483d09f33477411c4f85a0ce3c527c1c47d08e22b7a484c4c712112aa626084c315513d9e2ea85c915a53c76011801103a12a9e2658aa69e33496c5904f11898e2bba781c4bd12213b5e1bf813a9dab00cc11d4ecd857a3b32097c12f057e0aaa766c2bf01513b1615b895c9d8300ec1394ea1887610f41c6813309613a5600891409d03034c1554e6384de3a041364e4784fe38f686380f29c6b4e541554e2f8b3a166c1ff92ae9c2f0ae47234e15818a0e32709c197151d290625d84c1148138361f993bc8bb317648114e078c96092c126937a9bf30aac6fac0d3052937060f0926c9b7b130c2608aa69b6b22e443a4d9f819a0a4a6c8d26d066617e26c7c8e5099224c26c6c2b9241935d63d08d73a01a212a678c0cf01c51d2e3a58cf111dd1de63bc93ff14b534b61278edc99ff179c78e4c7398e635c437187ad0e26000c3d2862b0b9e179c67f867d059533fe9ea88fa98e735cc63992011a5a33fc37187a1201a18e44258a8b0c721e84806884b20fe13a45404d738de234d48074d71800634d62f38a969a631a6c9f14d2d9a4e1bc40034d27825638fc2c98d198312304267fc9d50b9e18cc88f85e713b133f60e4802499e31d2c2628a6e99df13542a045058a0a13842748a7a996f020426c8162995f03b47314ca983ee1eda643c4e1195d1b2e2f386ca94db029468c473b89b21cea241c48314da23ba639c2c10b6e0a647be4a6d899212fc5364c719c7a339c0808eae98cf45541074c5987fe4ef2628c217020a3282626c76f0e7e488a61dc17901ed30ce04a80a50339309e2e885cf14c5308608281011d290e766108c27073a0e5c6b84c279f060e9c6b9407180e231441cb83a7189d30866ba8f9907423e121d1c3a302c9307652e80ed13952fd687a854097e74c6c74a4bdb846e44dc11d4bd585620adc4aa4bcd81f22f325c4c25d1e792d3604782949693189c9f74a9583024ada530d3bb04e5295609a93a923ce09ca004c0091b7923d60048e149173002470948b3801234d2251c009094522be0049150915300249d5488d80124ee2442c009238d1dee004877a90f700249db487580124582435c0092021219e00492e690bb00245fa485b80124d4a42ac009184121460048f18909f002481448458012319a41fc00920b519de0048676906b00247624821801230ca40dc0092349204e00491b690230024860480f8012449a403c00918391fde00490328153002405447f380124052012c00900491fbe00490088fd70ae43f3c18f05a51f5e15c8f668fa34f6410a47c38976131c52f4785860223b23bcc4c9098e23b23a5c4c9098223d23a4cbd509611d0600480a52606471a39ed1ab184d1ace23e86b28e77020473b816506ea49fa241c4bb09051b163628e2a8e53177c040823a8d971aa49a546c5a1a61de235fc1bf20f11ace8d5902c8d470ac47884089811200cc01a82728c6b29dc52a8a988b274e741e744ed952a4fd21f5c20509b202041f582e505de2f6a1f5c0091e3200941539264879f002486b8df3040a384a1d1d26302cd05de2ed81a482e305dc0a8819c81df09f412740a1801203846cf409f817e36d204ec1e10745023e81b80f280e333c4626404d9a62349a025cf911e1616047d640498b6e3b7201fc5db079d009e31a9120802f09ac2b6401581ba363a009c4651919002601384ed00e219a4077857f053209dc04f808f009a012c0048015002620fc1b385a71152098c00b880703a244ac7ef81c10e163b5476b8ecd0dde2d243c286a30e41005e276802700e219a400980ef107e169c45485cf002e1c3c35486010bce) (ReplayFast.packedGroup 6 0x347c6ec4cf79fd233dc1a8834d1a0d33de67b83531fc93af6010831c9c9f3af467b81011c9d4fd63788e22a7df15e47fcc2730aa2153c0504deb9a12396c07e8dea9fd33fa47fc834f1a154ee626c8316a58b4b14640537783d23b727e4c0d3051913b67e484eca32716dc79e4fc99f92464a7c3ccf1055d0bce31082f29d9313d47644427884e3e1a77fcfa51f120e9c6bb4edb94be13a452e4e81a1e23a02764c5051f5139767648d0b02023972711ceff1c463b6a7b0c03b206d1ef629687bc9ea33d447b0536d844e0aba6d4d0851b524e129accf351e660d1465f53278b02011a8acd15906394bde7f48d0b252e0d3c8428ff8a4ff09cc92f803b19e1499633c844d17c1477e06d91de9e7312343788f38a31b10948c6864ea43b480447a504f85da413c9de4da98b160bb2680c03b007a09d22d0c5a11a01363e31386211b1d34b62f08d2d046933667d28cdf069e3e22215c5e716190cae195842b1b5233628c9c48108de2c4a8b2c4551f2d435666f8fa506923e527c3d0d51f0d1b160e086c4a26b4ca48838538a083132425d892e885748741a08cd4818303042154de384da09bc01c90408b2316441494b118bd23eca233c467150229d422f8a9288cf119c6f184611621119e2338af2a1d72a0453a885f1525435666d83451f211db6346856f0b61145e208819100aa037428b876d022542fe31786f90eea0bfc2ae861521d5400e33984d3241d3ffe7928f751efa16e42c48f7e918b231426584bd1195231646284bf12f53fde49984bf1645219e0ad8729048e4e020d9c15b234e203480381b300ca00f4171886710a230bc8354f65883a3fda4a4c9490982253a46dc8db097e27f2762d27f0982132449a4ac9a7ea131c2608ac89a330194616c06122c9307e3b887430aba1854225473d8b9e2cda231c4630e79288675b84f90e77036c39d49f180ca018411d49538a8e44d49dc8e2a88eb4e5423a893185623b1247fc67911fd23a6932900309762c8246fc85127f20092453cb21097e24c2451c0930d8521962618a209033179c8c943af86f20eba3a6c2af26e64ea2327d0670fee208231cc1c304e5116e2ed8e03264d103e40d938c809f103c027864d27f9103e02786390ca21e8480692f681cf19344ca404f9bd2013c32a87ad0e26039c895895281cf37a402780e7138e1954203d36d0f59039e6f4804f0caa1eb438980e70fd6237a073cde9009e19543d187431032193414c826f01b627c475b8d271405013e6f4804f01ce4dec7b240e7809e18e432787ad0e2637a4073818d91d20b2a073c04f0c7237a43268299240209b413781cb0392036c60f891926b2194c49684d11a31013e31c864f0f5a1c4c6f4804f01ce258416540e78c9a0a6402786390c9e1eb43898de904da09bc3cf80db025644ac4c786531349013e326829923d618e432787ad0e260b2c6f486390c9e193414c867b0562013c26c8081031a039c528418d8c9a0a646f4818d0102177c26c82b10cfa19ec3d1877121aa46cc17a8c731cc24a74136826f037e036c9f7855e831b020426c867b26ee039e136939d1e4631940e1840527fd013e32682991bd218e4327867b0cfa1eb438987a9211e039c45288a3159e2be44538c6504da09bc0c6840f080e06fc0e180db014242fc0f98c2d05aa07540eb804f086e4312073c67d0cf618e432787a30ee2193414c80e704da09bc0df80db0abe185461640e79bd218e432787a30cf61eb438987a10e9a1ea484787710c9a0a644318865155609b41378c65037e070c050818d1ffe447c0f781f3081e101c20585630abe0b540ea81d7009e1854073804708b62b829f7c7ab0ed21e8c3a18de90c2a111c9f7540d80aa32fa0c6c18d05a1502e0e38994a813056c04f8728a15f08ec857823ca80f28842068a30a7f3049c54a93f8983f0ae460f5405a142093c15453ff901a21148034f658c723d929facaab09862bca9acd35912753e167c280e2a7df28d45798d27032e436457553e785620adc4ab53d5868a337a427d17f0bba213a9dcc1bf05ea15229dbc2b9056e231a9d5cded1a16041c764484fa62a213a0afc0f701f21a3c048817902bd4c8e15c82b7117d1d060518740a1570b0409b50a7831e4eaa703c2491c0d31ce3268c72879f46441e74593a322164a3e8c4d90fa1223600d888c9043419c410409d8aaa027283ac4d3214d3f6e1729046970f03045c34d9980423f6a342c6851b31419e2a790669a7f016c69f4f098c5642aa3bbc5d50eed13be2e38f0882e705cc27740e98b9603a2446c00f11192f360c4907491533e0c991485ba2fe22a2156c2ad10b520fe41f826c97871a3c5e645498e522f0c73b42f785ee15242ae53ab832e24c29cac2b7056225624b0c2b705622582238c2b7057211c4464537b856e0ae44685377856228d29b7c621169123a615c82b111d14d66485873d12314d4e1848e60a64b004403f803b218534660718021019e4c9468c885aa61f3f0467583451f714bee0a08faaa5ef18cc4258478a5d7094c2ce52e785ce0c7e01d831ea5b3201c0b052c78dc61b2c3d452bf87ee10a295bc2e725554a1661983e6a50703f472e527f95e6131448c52738e563042931c5e71b8d48f625c84c51251235e46b84c90976236246bc9e9097e235a503c9ed0982281a520d23d24c528be5428a2f247a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec2d386830bb61bc432a87a30e8617fc8ef84c70caa1eb438988e3131644a451445fd8d6211f42fe446d88da262c4c245fd8bfa1b8a358c2f5009e09cc06d842f04ba17fc355843102764b5a2ffc6550bfb1eb4389912912b2262c51a442f8c9a17f4238827301b61ac421785fe8d6313642ed8dfd253a3fe22ffc98d0bfe131c32a87a90d52101c35848e39bd22602358c9570d6248122ffd26f0caa1ea435487a321621d0c226844724ae18544b093e70bfe36f22fec42f286a0bd4238804f04e6036c13686550f461d0c4c68449086250ec98a80df04ba238c31482850bf9263632a87a1201a1ea4354898c91c71594a1788548bfb17f440d809723821ed471145fda32a0d9c76e447188e21534027864b0bfa490c9f445fd809e097432685fd04da233e24686f12586388a2fec64d1c2e29ac2fe845b287d17f6027847128820bd470b864b0c5619543d187ad0e861c4c13980db285a499433988e324ad11c63268bef0cea09cc9dd91cd283a497c67880332876233c23885db0bf911c6238943c919f2fbc139804f04da4eec8e6925f19e24294a1d825d1dba50740198e2306d2233c2ed915a919f19543d0900d119e50f28e6c273277649fa852d15d26112fbe2178bef0caa385ca11918097df510ca1d94410caa1e8c3a1864d1bfa188c3138bef17c23d6426e8273230e4a942689439095e42948e65443885e50ec18794419c2e50fea19926f24ad46567119195037950ee326825d0b6a50eaa1ed43324de4602a1dc48d0de23da2a1cc5c524de17f62688e610bf94dee392937a919f233c953937aa86f16d476e5435826e2e8409d524386261a0c81b82729df3133c2574ee1955a01ac4c84ecfa4863b8265ecef91d9e07b465e54338e4a247aa18c0df038602844358d5b1ced30b603291e10d1630b20cfc091033d021ea0a83a3006a021a0d1cb8f0956401a013c0271592068c5545407a06631941589406804f009c92b542f812e470604680990136470476e534785ce2e9282dc85511e9228e2ee93bb1146416c7c2d185048e1b0a451d3bb20163e149d191851145009e0139346a85b176c2a68f610af53e1611b82350bba00cc7c2535180ca0184046809926a137f62ed8dfd0aed409e2e3893a863f0b9c18f5015a02a2e3a2c7c58f204d0cb61968cc4a3b70ae48ed4c09856e30226fecdfd0b6950ae2e9911e989b3134715472ba4be506c3954ba5836a2e92a0ad3b125c54fce269812927054dd631c80249d0f18bc9b0431f863e4dd4139490f9d0e243c21c8910a47b169c99948af8c4e22bc2bd5123a3362c5a743c43508662472705d12315e5329e7438e0b0202329a00ac1d901da0052453d23d114d4f5657a830115954dfe26c93f2a48b174ca0a4cc78b8e331a7dad1d107ad112e922844a96971a1c9bf929d1f690ee61dc836a8f2b3e549ea8f888c6b1e545a542fb85f618d2a0ed3bb28394b3e84285a09bef45fc42a4da385720ac44754839881a20e2647d2cf1b46323c07e8df69fcb50a415a8fe51ba121c61738870a8534f44052931ca84f00cc0714ebb8aae3aea7e4cfc905554bee24592faa84b440c93b84ae885f19343a788a910da17a42174173832e05ca928d2510976131c55f54238f4240343d486a9131a13246f4886d127d238e70b88e328412636777920510da2632a10d421099212fc4c35421918e12ec465541f89822922970c4c7146105ce0c788cc8197032c0b94937831e065c49b4dfb992603f46fd51cfa39e4b82a0ed25f2752506e051820b26e5238e2e9876b2252238aa0cd20d0e154e7e11a8155274510be21792049fc70c047f1939ea82f03e460881850555505615b879282af3c040ab8c10a8230ac452c52eb9b664baa962c08106122402755c19d0a71347e60a90ba921b2434086810318e9243664981051bf501c668f807101fa24325cecab9098e2b8a5adcb9d020a2d6a720c1011c81373601b852d17c9338e6e68ce3020e3aaa256c2b912850ede0ba851d076e12b2690c5d30b9e26d2634cd21258a31a26e7c1071b9d4fe615b941091df1414674478591de1e1447b4eb19d2a4bb26e8c17d033a1502674cdd11d62041c6744fb5a3a20092672cfb519ca4fe27dacfb519c60d2c7db54139fca14ea672c35106863392888d11107ad46468c888b9095d021e1d18087012242528fbc0a7220247da85ec0a7217950461588962960f21b458352839dde13042f392829ddf179c77745e592c217946de42f38aa60bcc2cc540f91263f4a9a7d10706d93f2e11d815d0d1911862f38eef08c217a458d48d3856e0ae44694fc199d63f2c1a48fc085fb4d3c11b42fb85fa0bec57d5041a0822bb425f891a85f70bec17f8ad085fb0bf417f8aac9017202c0fb882ea7fb1a2433751eda3da3de27e1c5d10b9e2b422dccfc31e5616e47e94d9b9b36339a521c0f914860aaa9fccce7068a3ef294bc33d06d54a0e2f48b3a86df0cc4173836e9ea34e0411a4f4f84da070c8d442cf859e29ba664c5b7053d330e2b885b28b2340dc6f1859086a716d479e434d9ea20d341a883531e9d0d36664834d19853d467a88cca9fd3150429d80c31fcb0fd42144d0b9bda4a0c6854e11912637662488d129b5b09248ea4ca5994a07b47084d9b9f8e0d3c7db4d219b5a041c0808d9a96af097c5ab8cf68b43168494b4d1f9a42) (ReplayFast.packedGroup 6 0x17a43c94d278b5e097466d4cf980aa29da66dc49119b51b3e32586ce99b74f3c7b74c6589963d8a626cb0109822cfa5fec87b038623d2535c1e114d52c26584826f15b6070c13644ef92d64e242774bef8e52056c17a8247171e20325eec5e718990b96324866d0d0209bc43d8f4f0c524ce417782e50662078c5c0d34f05e52c265a48b0904e2479c5b9d183213e453c14880a301e52d26136826f01c2037c161918296134eec56dcadb21fa2c1e6cf918295b70a44147939917512abe8888424954f19ec84e9144953747441c84a6b8c92189c99c49018bce438c34946418b9e42fa24dc6410bd2138c5b944398872126a367d207019a460a1bbc6731b690c463258e091bc60344903829103c616242c386290cea0ddc367407f80fe0c44480498d81be4ffa4c2d1851b660a3a4bbc00b003a0c7494e4967a27e2aa203ec4d900fa379a4acc4d900fa377a234c4691c15005e00b8d8a90bb452442e8bc5200d1d060c18740922b07048124907840602a246dc8db098a12e446c484f804e213c48a890711c70ae447186e2922b2564013884f0cfa09cc31980db0ca21e8c3a182b912292566013884f154e228e2e89180909f256442782b91145256642782b90e4a1acc48c40e781ce42ba231c63708c5255e9d3865491c71eb438987e6909f213c31986e3230235d448f48a38e4a242a427c0271895101e20386e2903315648e747d789a646422fec1850bf91ed62d28ea28eef15549ee46b18396213a355c2b119f1188e26b92d88bff480469345fd9c8e1efa1f5c06507d517de26387768b973c0427e44dba2d62b82238c0df04e50e962f383a487df2b948b58ada81970fbc06542b584c60ad454d446d812a14fc5a4442f908a3ad21b2c3652045039e01980e68373189c31181b8841b192c35c820d053a319c0538b48869b13d47d48f911f42336c1a4850485fb169c5c040798b4e4ba2013c34d00f2213c326804f05fa009c21785a70de110be326834d00f2013c17e85ff004d0d968ae81dd17b50bf698a826d22fe3fe49c6938f109e19d417e85a70c9621d45ca83eb0e510bf69c685b5214a3c0c40d4027869a013c1368079262a45fc7fc938d0c9a213c17e80270b4e192c5ca8319026e4e4c13e9012804f19341a68079009e0bf4136917f1ff219543d1874304e6036c9c682f5109e1ed437383650d36483c25b844d2066501c01343658c9a01e41a6917f1ff24e34427804f04da1ed42da86e706ca09cc06d82fd05ea177426b868d085e137429c81590bee402a217c6550f461d0c40a8eef089a1aac26384331eb22ad217ed31522fe3fe49c784d90102056c6fe872928121a140b18247171e098c43a900701221a9209cc5cb0fad039e17e93a30126084203cc139069a45fc073938d04e617742a6864d0afa380c72f842f08e224043d8841d08da00cc03c845d10b60dac80483f91d9911c637187a1201a193434d9073160e3962236c34d01ce1b8c3d190b10e8610bc326917f271a09cc72f81390bba15f4701854d0a86189c480803300f2216c6789009055e3b340fa8003225e3bbc8c38f2922fa2cba217c64d069a45fc073938d0aa2153c72f81390bba1534811857d1c0647ac30f846d08ba050421782bd057e39643f984dd0a7230cc94b446d869a039c8f5864d271a15342a8854f04e6397c09c85dd0afa380c811861f0c46189c236869b241e136c2388cf1019e00cc11d9147085d11c63268e5909ba12d4245917523420daa236c34d01ce47ac37187a321621d0c9c6854d286604e42a8827301b61774811861f0a86189c2178e59000613747779019230e11b467880cf228e3b52236c2af1df207d48be8b08885f3a0414a4139869a039c9c685510c9a153430f86230bba408c1398e5f0272228c2368295019a038c019900b1f0a08ea09ccbdd02721f8a073c64d05ea09cc06d803b085e09b407380e308e215342fe830f0de219543d1874317fa000c26e8eef09f2113425b84c9237a17a449545fd8a9a50cc2fe84798006179c23c45fd8caa1e8c3a1844d0bf911c633a803b19e243fc7b0442f869a09cc01d85dd085e188c30f854d1bee154406680cf009e408c451829508db426c8c28b6d0b2910be326834d266210bc2d382731cbe298495a864b285a04dc8c2844986fe1652217c34d26621934139803b0bba37f42da82fd06ce2984678915d0c6619443d0900d085e3e14711442f90da3e0a1a6c4710c9a10bc900826d04e63fe422485790af617142ed89570b4e2654236825d0caa1e8c3a188190d62131c47184c70c9a31944c5840514ce12341a648198caa1ea4354881918ca262c555840b14e920664b389771032263a4abc471085e48047fc84490af617142ed85ff04da09cc32689950caa1e8c3a185fd0d62131c7948de915a51ac606d8eb70cea495c8ef9369050238fc97e444988e210bc9008ff904e619d422486b101ce192c17380a108da169c4ab46b1885e11c422492011ff209cc06f86b10b4e206c0738957813a07848fb8d908d631934238842f089248041398675132a097432582e7014207842468e22889311242ffc47d0bfb3bbc001444985ea11c4217827301b609b49008ff90cea19346fe80e70caa1e8c3a185fd089a3adc22484c7086210cc94a8e3f155d17f6777900e885f1934217854d009e192c13985fd25d2)) (q (ReplayFast.packedGroup 6 0x3d407b91e720424c0a042c4890b62147200ac26b09120a643308667002a03e40c380f501ee43c406a800d23ce02440bc8ef92042021409f8ce911e613a447840158af20f24244902118f214c42958c3316ba47bc00a4a5d8552092c85d45798b6209741e485790e930b047a340b9810e0b3c05c82728a3b1abc2988c688173122414c86610cce16c474a93bb274207a405c86af0a3a14a40ba863120424c0c2ab91a10c52411c3a487419dba4cb45c786c384960aa2318c5b1205115a65be903d1db90f262d88c6887374b5476e42cf810e16c414c85690aee0b3c34c81a118720f9474083c8859f0a642d882730aee18c41cd8c39059e41cc27a85051ff50b3e0d0842507ca061c8788ead19c60b3c547439ba0420e6c36183e5030e03dc98185388d870b042d88fd11876365434fc0ff021632021cdd41707ca505c63c8c3316fa0e6c85d908104524d9408f80148c6316c48f38f1d01ea0ce42d083e518662df42bc85fb0582224c6ea8e4301fa33b22bccb7d1a3d15de9678ef48ad3021c13585b11d2a0ce42d093bb03d202e21d0c2c11fa102e62d88e10810f021c14c80b9074219a433386610d621e2c12e92dd20b207a44358edc87430e8485a83a10172021c59382990d7609cc2b98f57005230e41e4825f006e109434f8461818a3c9a1d0c0b9010e0a6413583e70d620e821fac0292786506c92f815122824aca1f3c03b0cbe19943c58b948173021c14c80b90cce057c85a808701720a6433386610cd212241d081cf1c3a2e521d0c25d0741057e95a8e1d091104d661c8e22817302e485a8087053209740af81c70ae215cc09a8f6887930b04248940e826b124461c86991c3a4d9486e866b20b249bc25b8631026a385c16083c908c23f5a1e4c2c10922224c6148d46826b506c09a925e874322349bb415f84e602e62488087164e0a64135803b02be17749dd8cf101c607a406880b921da1a6432d8d131126097c75a80bd0b762e3c7a882c70d8642ea05cc03b0171057e12e826b010e0a640af86870cca196c2bb862707e9057e01d826b05324ad42ed90ed0173197c2b29036810f0a641e490b50af20e8433486670cc212249f7878b1eae135c0e781c702be50542b4921927421d0424888f50c52021c53c8d1f0126029c21484ff0d5e224c05c8edb1a210e862bc83c9216a0a642488cbd07ce42141d086990cca00a461c85a10582503a1d0c491216a1e2c212932f1eae135c0b3856f170e0e6c33585a1217a0fc431088931c921f0c7dd8d7f07423f121f3c491216a0a6477a889307ce1a6452e43e7839e42d43c583e705823f4c6ea810b19d90f9e01493c91a3e135c2a08537014e0f9a2bcc3c9053215e433486670cc24e8413981c7039e42d478d86af091205d42b48a6d1e5b0b049874f1b892242d413981c7039e224c2448f2d02ea15a45368f1a9e5b224c2488f1b216a09cc70e91f5038e073c63c94171a3e029c536854f071a0052536c62911ea1caa2bcccbd039e071c14c85791dea42142d0865f0cca159c2b7862911ea1a348049273012229b277accf7068e197c9d0457989220f2485a825d197a224c2bc8ef51e370b047eb4ef5a82e343668f8b7d07c915e60e381cf0532197c2b3862911ea1cac2bc4cbd879209ca4b2cc3912c90f2614c826b0d1e34341e4878b01be4fbc0708ff90cbe19a442d857b0c524e84345857d260643d465e8ef523e6402277ad303084a2f4c9e890bd19c932f6981825d0922224c65e91f30af132f643b889326060974248922903d2316c0a8839b182242f41078cbc98b70974364457d89220d1c449857d14bb00a461c82c11fa515f6449825d09224acc0be8151182215e61608f48879309ac14c83c90cd219842be85790bba189c12e83f5a5a63b721e4c29904d634341fa8c5b084a16ec2ed93bb0d1a0f2426893a918223a8c52e4d0d8d0e19942be4c5b87ea09ac14c94030cbe4e842488347112629747048c3903d2343477a81ed1e3529769dd8c3903d229721fac26b05321a64a01865f1e5a38741fa91cb0bba402c11d8247171d0fd634c8e1d2742097462d900f099e50a41fa842916be3392807d41d20130b046724c5b8d323874248889318b621da70ec5db203d316e9dd93351c3a133ca1483f50852024c5af820b18b53cb614c826b0d32500c74a93bb06720d1c79685dd241e4084073936502ae1d3429c820321d240f48054f2d85321a645f6826b0cbe3cb25f6cbed19de4cd2796c87704ba224c24893bb03d21a6470e84cf256637445be8b5f041632f63798cbc9c3b3a54823941d18ce0b0462dc6f31e59297612e8e2287cb15b46959057031e0f9252dcc5b01fe38724b2c1a10ad902e603880b918d11f0e52d89650c5e1f0c9b0401580e2272c4768a5b14ca005452e4f91831e48826f7c0a9059205ec6f74f85801a2daa0fcc40303f1202e12d80651e42202c45e4f8380ca318445e423998561cbc11c4f638b4a19b256dc64904de2b6c0e3826c9eb319245844f299036081495841b98c3e06e2781c2050eed3b5611d809f04793ad604980a7085a097a751c5dd215d391e8ae90fd0551382e90d8025039a2082704c5dd0aa207142bd40c181820daa6f3d0d920ee3ada2c1c63b0b05377e32486990cd936d6944841d0f620c3c8e34d9f806a48926c8c78f00d21bbc10f47938ba6) (ReplayFast.packedGroup 6 0x4d432393b509ae06f470681df08324d8c0ab83f52011077e32393b509ae077c0dec34718b214da05cc5a50172093c2c381bd18723fd4107c2c11e8906f63238629276a3d5c0de936310ee083c1e585f2841f135c677853702b24cec1e841bd837a178426b823502b201d4a0941bd89ae4acc0ac837c817304d432393b51eae135c05c9363042e10641e5820f02af008c2aa81570379083e43b83f5041e0b042be421789ae2d8c677853702fa21ec0ac81f909fe18a425283d08173191c05c81df9c1a3d5c0ef85e083cb129c8b641df8c8e4d4443d86290b4611b495f40b989ae191c959853702a2056426e92330172008c2aa81bd03f2055e5d58e3081730b0407080df0c8e413c05c887726a208d443d8253221501460438299002a191c2d293b50cca09740b49363277a014498b834680a3021c00a826b22ae21ec14c866504ba4d8c0b480db00a2093c3ce92ef03be42ec7e58023207a0b04345838d1fd230e42dc90ea80a3191c3148169277a442c2368050810f1a3c1358299010e006c0468097013206740f281570cd2057e8ab8edc82af006c04c81e5011a098c36440878d1e09ac14c8015010e19a4333815f1d62298474a848902ae085c1db8b611dba428c98743b79d2a29843578335014e079476e421782d20cd4357820b02e9057e135815f25d1055e2448e9514c24f1c0ab8b610a5205d43f785c504160f9c16783b7079621dc8148483049e085c650810115410f9e10591cb1a59082e12e8b8f018618c20abc48914c2055c10582cf2052428c7a3420b94c2082c76e824f03ca024c9d1837d846a1782105c48908ba4d94346852b02963a5a0abceb109123a54530845d0c8e1e7412e928f0ad20b3c0ab868b0a7a2f3c717415784ba4d940738ef70e9a052c8568d4b183a38120a5c18f11aa23c447688f30d5a23ea043c087002a0a64323866b0d3230e40d0868f1cb9021e14c8665002a1694135864714c23a549da8087029630e40ab862318d6388c12790a30551055e61c81a1002a0a642d28647276a09ac53086650d1e082c0ab825d17e5055e81f907302ae14147638d090202396a105cc390342082c652879d17e5082e67a8c9b031e1e120a5c299002a09ac3478665010e052c04385a50c8e4ed4530820b09aa0b3ca0d869f24be19dc98e8b7d17b218a42c38c5a84174ed474a820b26063044067837d28522e1c5ec8fe907cd082e1a3874b0b1a161419a81f92851052e1358a610532199400a868f0c8e052c10584d5059e108412e941b033a497c98e8bd907cf18a42c386c884174c0c60880cf06fa50a45c38bd91fd218a42c38e231d06063c82b414b853209ac53086650e964acc5be90bb02964f64105414b802a0a642d2874b256648cc08a826b14c22df40f2818b0cca1a342e293c701b61de41f38e230296415a3a5c4cf02ae14e4379d0a924650f9e14c866507ce2dd47f443e7899e055c3a6809f0a71021e2d28647276a3a541f38c39010e1bcc311c3470b1a0cd40b48e22810f30e40d088e1278e1d2c1608eaf1dd23edc04390a687cf169432393b51d2a0f9c31184d5207e1a7c379cb6120111a7e1a38bed0e3a0f42311d3b51d2a0b043118fe5285213c419a8ce48c473a54530868b099e411c82880e7201d0f9e53082c107ce135481f825d10ee083c31184051fbd188e5f6857d8de63c821f3c8e10ef24f1c6259034802b005404dc6752155005614c80150c464d741359157285e19a400a82990c464d741358099003a0ce400d81e901360234332826326a216c471183e70f1630e421484d70af9188e00a8299011a025c0ce801901ea002c07183e50cd231a22bcceb91d7e0d1464d45778f0a338a2adc1a1058214767578dcf19cd0f268e891a082f305e47f9439b921a329467341799b2a042c07f8c7481733cdc70d8f41139d021e2ad9034802b021c14c8015017205e41cd803d062e4d8c32d8b6a873700f48ac4179802a021c05c8273277216c414c93b5062e223432d880303d20e6a05cc015010e16c414c83c904d602e42bb866127421abc2448f570a6205e41198be482f33d5c2988be507964cba05cc087002a0f2413580b90386072428e80f9030e03dc87887d7014602940bc862311dd147600a8087079209ac05c82990a3a199c330848926c614740e481c30b623d5c26b8233045e224c24881671ade14c42bc82c10d3e3eec1d38fcc8af3237c8e880710d3d14762d885791872147400b874196e247122bcc5b11eae08bc28e40b9810e00541e4826b0b620a6412e91e7017203d428e8661091216c412e81990af21d2234fcb4714c915e678e91e723e610fc5d2451d9b86126634f8d0a87930a642d883c90a3a3d5c24c85770cc24e84357857903d6024c318c0a7272115e62d886af0e823cb228ecc3909124bda24cc3c90b620a642bb8661274218c424c930e879316c424888931a2612647eb4085849e31ec11a4015810e16c414c8015164e02141e4803d062e45645b585df0cb6198440183c304bd0f2604380150b620a6418b888d03d23b7412e82cf1872122477942cf8d32408209fc00d1d79021600a808705320c5c7588085007a48d48ac802105ce03d432d866120422592042c5b1111a021205cd1e701ea0f22042c491112607a46894015810e16c414c82cf0cce198424480b904d64e8400a86af010a))) (q (q (ReplayFast.packedGroup 6 0xd6e15a835b06fa2a0c4b48647139e06f42f18015056e174c336869914f618fc98f91ff0a122c321bec2b512d206f42f1930528550d6e15a89690ba606f42f185a515064c1488f42b583964ccc2d28027150508d65ef8b6e837b06f454082b5046a169453e832d8bce1afc3014235950608d44c58968856b2a0415a8a830462192c2a680270b3606fc0e990c8856b0a5c2f38fb2837b273c540804f15060ad42f381bd1ede0c9e5af8b6c856b2a042d28a7d04cb173c129c5e70487427498542358c9a08d40e58230846b193401385b684632a0c53e86e30f521aa49a585e71501085e0e681c5004907a627191fa808f0174121804683cb0a5c02841098212043462f41bd8bce3f5a0d5c68704ba44f40a1823a82bf19d49008874800b3b64002415780c2019c1ea414b99ba125c64441358206041464f4121a7621f3a060c54720361d5c3b98c768137117c27184c10866462422b87c50f961d0c3b4851322e1022e317921e810f021c2758722810f0f741cb87b2810b15b469580851a06042463640859a56315462b405180a21a3c13586690cca197c00a85ab0b52021c042808b2476026a042ce95277602140d0809b9fea1b22042c25d02d232e404290731d75021e02886690cca005404384d724764acc29d841b1e0247cc27f408780a219a4332865f002a16ac2d48087002a1a3c06040878e96026c9dd8e95010d03067fa826b0cd2108c02986c904ba2e6c13182030551014e0b8923280a30144347826b0cd2199432f80530029022e12e816926c632e4042d2e7202a0daa029c2c10b5616a40458053010a02e64868c70810b05640628cb901724d8c783808481734b9c06040538b5216ac0458f570b8a014c5f982c11219014e26b813d02b2014c05c835f170e021616081211c46093c6b68715010904861608e1b020a330205cc33f01364b9c1ad83952286124405c8e230582093c0f5823f1f8e16e47958ce71dd235f405a81aa817304846288c671fb6124c05c824f08ca04d205cc491058202e209ac2c11e860c9c196412189220b04042846501733bbc7a44085968e2662029c19902b2054426b833f26a24d8c04292e70922026c1af87f3079208fc69f805281370dac29b83ff1971022e160833f18f614d412e816926c632e4973836b229a2e3c7ab823f048e171411883c91f7e0e6c029c4050582062c0a88b8717ce0b040458ce71f7a3c347db8fd300a64c9a045c0b9013619f404540b9858211947778e3b1fa9026e1608b5b0136179c7758f0f03da33b204dd367147d0146347826b0cd2197c00a85ab0b524eec74a8051010f155c7b0405180a20b049dd81e903420e6a028ce9500a22e3419e93852181014616093bb03d23a5402880871e2a18a421f836b083a106c1cd8b871d41021e9dd8e950aad01469dd8e95099e3aea00ac09b0532005402880870a9a16940a58272810f014414c808726ba005432381572266048409a815f091219ac34480b882bf191c26b80b9a80a02e42aa85530c4e237c9ce941b1a3e029c9de8c370f36167209ac299002a191c0ab91330242021c028815f091219ac3448bc30269057e14c80150c8e055c8998121010e3d5c0ce874882430a643348665002a055c028808702423a04323815f1d0a30e49f18425037a0d1c9de80c50ad906f627a8c390a0a37aa0afc6471eae135c0af81bd1c1a067402a8ccb00aa296a0afcf570b8a135c0bc90bd16be2a548f984ff0a6e4f442029391042a275453e8a970c8a10aa090c6470582048461c815f026a061c07a8fcf185e14120afc2c102be366a090c4d7026a03d407b84df02410676117825c825b0f2c2a0408785320054043866902ae052c2a6812c8297191c31480b91b1e327405393bc825b055c14c80150c8e44cc04382990cd2014400a8647025a4ef40528c3301ee31a2096c0150532014404386690cce055c6c7812d1d0250142ce853f229204ce0ce8c68825b12241608f2d02964d942e281e5059e479c07a812d0a4204cc77c41e5a78e23843bc81e50f76063c2bb414b891223849e3814b09060b3c98390348297117447093c70906309c0a587ba83cb062c2958c1b0f7504b612e8c8e810f0a6400a8647010e19ac34c812c83bf33dc70685a0810f021c096c051187206842ad8e8107c9021e14c8665002a055c02880871d023434a0292010c8e07241678179217a2d7c88093bd0852168c6e8877b1166133c09684ff1d55021e14c80150b4a055c028808723ce03d409a415f9c1a3392043c2990cca00540288647059e04d407c818701ee021c26f8ef9014602443458629056a4f147cc415780a209ca09ac2c102f1021e0c393d280a30a6400a826b010e0144334866701c2191c09a815f0c524774761848925d2191c09a815f02ae38347788257220d055e32380e11eae04d47fa8157276a057c31491dd208e085c77881e504ae2f142fc81df07a1085e38e93bd07fe4fdc5eb91b883cb4774823864702be093c7ab8ef104ae178411a8bc50bf2077e0aa93f682bf189c43d809923a9055e8ab92d51b5a09241328263012a066c06181e5110904d605c815f10f502e631491dd251d01460438299002a191c028866b0d121a648f08c3910f618a48ee928f1fea0e82028c299002a021c347826b0b4a199402880b9026a163432393b51fea402209ac0b90b4a) (ReplayFast.packedGroup 6 0x91a13cc37f044612dc32491e120f241bc14b80e101be09365b982970ce621d4535837682530dfc111812900c619f418c824d0c7e09e426084cd15f109e631f80630cfa133459b424d8632088c09484b722f610bc2ff867326c619e433e824d05961c2c386870f0ee21bf435481cd0c0218142a1860f0c2e4a0c20282790c8e401c0e983870a06166a18cc223025212dc8bd842f00c6281c1118129096e45ec2178319236d10be04091c30ce6192483c8297038621ac7a783871ced0c6611181290cf2151c0e68771260107362af855d037e2fba0e2c12b266e4872094c59f158a177409489dd038a1adc6d88aa8838b167c56286450ce612dc111920f22f6073440d81c500220b9c21786570cb62f347be41cd9b32088a0e2c319255601ec83a81c48253167c56284b7044645ec09441c580f6073475141298c9216e4322863502520714318905a8c8b382490d85ab25b907160e281cd20b518d63248635038a4ec48fc88f48c6b19242dc85dd0ce618d49188b950b56486c45c92f28c6b003c318c07b1d4516e609582af1b3247e4102905b039a3fbc9c6459f8b3e12dc8bd822320f216e40df89668c47188c9708a248c47130443245b98c9241e4837803917f9167e4ee863f0cf2167c3e486a925fe2b222cfc84b1591140e3328f4e8893140c30244238b36167c2008baa86ff2a14111922700c623a433e8a410d9649e218ac5470cf219f46e386132759093618a824d10b90c560ad93df234d0b2614b8322848f26b4260898e8447088c869863f0cfa4a6c2f38ec48447088c9ab8679182e3b12111c2c9048e23943248905096e0a5c111866d1e7a1a1c7038b8f226e441476242c9852e088c188906e848f12dc91c8905196a091c186829705910c362ed86490ce61adc944854d062a18a447a94010f710b2648b85e91f6614d479e42478b4a088e5a3891681b3192414b8b08801330cc5be80090592036210bc0d50d81068e0d18217044204ea10bc1a30bba085c1bf823c842f088c09d41a383961122031c623178232dc067806327c24d8c8018dab026d018e03181cb0e51018e21186810c462f0465b80cf00c6068c10b830d23a239da0d1c623178232dc067806302b6068c9688855271a0c3401282050c61068e0ad82470c4632dc21186810256068c9c044238c462f0465b80cf00c6108c41086570b7118c689e9094884718c43118bc1196e033c0318081042e0c349e58e7708463d6c84a44238c462f0465b80cf00c6085c833865701024f2c318812308461a6a318c61f1b7e188c5e08cb7019e018c0408729234e071410b913d27fe4f2c5c786c32129188e0e594088be719d47ad90968b7302042ee81cb216a4e3c358900b0e523fe42bd80e1061e0c342da8025281205a4a0581b717561a149b78f4a87370e6c4a08aff099218bc15c8b450b13171c2b445578ba640d21cdc58916820e6c2ab8a570d361f4442b839b167a16245a0855714ae1a6c3e88ad5081a25ac5a245898736155c52b88b700521624102938f0d624c5490585b48b13155c52b839b0052177433a90b503961a6c7e5457d824e3c8c9b684708737155c52b88b707364c542be938f0d62072c8f5885b0b6a26548528f288afb26e4895870f0d524f3c90243f58c5e44921cdcb4107ea2b542ea857d03ea2d045a293cf073515f61fa8ad50aae295c157811502562cc425e856116390fd65a0855714ae16bc2be82150aae295c26b88b7273a020479185890e52469c9b981c304960fd22c4c55714ae0a9c128906504c6336a2bec55714ae2d0445b8e3f05520aac59881f50aee049c0918aff097615f44dc939d04060fd22bec5cf0c5a0adc48a4577840a08522abc8b70aae06fc2bb89410afa26e40e08b411ff22bfc3179361098e37f456a457d8afa2d042e782b105961c3c35493cf0c0115f62bb89410aae06fc15888b70bba1ac47fc8aff0af618bc2da830f0b71155e2ab89410aef0ac4165870b15fe48342e38b448aaf0ac42bb857d0b121ac42ab85b515fe3d942dccabb15a9162615882cb0e161dc42c4457d8aee0ac434d82cb0e161dc43a1857d0b132d047158b448afb22dc2ee81cb20063fe457f887f166115de4dc91290e161bbc8bb8b448adb072c7f645698cfe156e38987ea8793177c41a895927fd06460c883c88aaf18bc57f42358c7e08d221cc46b0871154e31e85e7250114f67d891651c7114ae9448fdc889f3dec7b9844f1ef1095e2c48257229d146e21a84bb0a361e8c3a1875526d21cec646452999f63afc0838de08a27121c700841d0c6913ae24984f489bf00941738b4a875319f41d444a583122042241c6472541115e2ed885516fe2142211c203040a4b441fac67727fd0f9e27481bc87cb138434b43dd852e192471a43d58c8e3d8a1e5c63f04f23dac83f43c988ee379a1dbc1cb004d0ad615a8b4715390ad64498002837b06f45a38a7e84630a5c00a41bd837a08c44e741bd856a285415881bd0bc6484215ac3b7037a08c485e9100846308c415a8a7d0b9e06f42f186010f1e1e343b8900d0d26183c35f855e876f0ad453e85cf037a178c1548a8103ea0e6e64a87b684630ad4118435b8bae180215ac1bd0bc620dc1ad82b512d20e6c9238a828737192c2a685a5052e09741368c011ec6071c0e792d70d0e23d42ba8fdb20dd0df632586751729)) (q (ReplayFast.packedGroup 6 0x3b3490b414382d244f40618b8f0286494a1f6c169262d039e1f780e714920fb42428a4e87db0fbc02740e78caa0fb42ee83b70396293c2d586b1243642d49df80e68cab000c4ae89310ba607142aec62f20690fbe1f78a4f0aba29241db895d1262174c335455d87de293c37187a90d524d2c2f38a4c87df0fb414b83ef04de41e40df855d0b523cf489e874117524e922aeca49227e292a1f7c3ed052e47ac2d58b8887db0fb4527800307de009c0e5895d12624f6a1f6c55d142e19544ae8721149601540f986e50f320fb45264721942e01541f785a50caa097466747158b4a4cca32ac55d07de285c02a81f30dca423c3cc870f0fd6239c0318a250ba24a2a2aec1bf07de009c52790790aba2d1c5254545997e19a466743ef94920fbc38a84858aba15121f7ca17149e121432a87a3090a29240e2800307de46ca38ac297142e29240e282ff00aa3354361c2970c920c8c6808b6a8d7f13a488d455d949a179c35f8a490d8629342a385c90c0618040df878f0ee242c42c1855d05720bd44738549144a4d340e246c392621afc2c18a488d7f1694999825d0e911a161608cd28b07173c31686848a8b270c52581d90a8a160a35bc0b104991ab66a681ed9aa607b462946a783ee302234fc01f13c51a06327831c8bdf07b4771459f84060f22104c5e709b2177c104414783ee167c0a34421888a38fa03bc42100ed09e65e8827888ff4d6c40543ef9342171c2e885cf159e171c2e78af907de11f432a87a30e86171c2e7867908fe036c8b88b1688ff2f040c587ad0e2619ec1694469886a28821f7c5cf0b8e2be433c847d08d219543d1874307de111a234c5cf01ba409a1f7c4330b8e173c58b4329865216049668720873b346c52e437789aa43721a6c46926f10b9632491eb038a0b241728b0909120d3433842e5a3d63d6413783770b520b946f181a127490dde616916e869b09b40e481c304de0c4406f8c2d28620ddc43a91a9084a0bac23f8489069908be66b8ce0838b1a044c481c507de0a5c8f58aef04da070c324885900061a7c1178169044208b418f82b1057228c448986750552494c8d48ecd171e47441738077073a2a9218fc5cf06374aec38582ca838b27ac1f786811312071457785dd03964ab418d41c58d02262400185cf0c5a4d0c51881c5063e088452e431f8006173c31693431462071489e8273063e290c3a090cf0a1f33ac7208eb2863f44f41f7826d04e619a45218741219e02e20e2c6811312000c2e7862d268628c433a855907de21642878af327ae244c0ad939d0bde09cc5528af110f6191c0e2831f15ca2a6c1bc8f5d1e9a16a4581450f837e1a7c340898903962bbc4f5863f0a1e2bca34fc3ef0d4e0a5c1f78f3d0b521a7a18dcaf118fa0c6a353cb4715e11a7ea068a6e87df1a7c518868113122bd400183b724fa1b8c8c082b9122604a41f7469f95ea1a044c4800305620edc93e91808d1318b49b04685800640d2340c68113d61fec57946818d02000c2abc2970aad1a062e98af5056e19ae00191808aaf0adc109825d17fe155a32fc5e7110d17be57985ef24d24a9c5794643856e4a6a31ac5c70ba626b2318cf4b23a916e601393cf1bb113be0e5825c899b15fc24843a7854e461218cc3c3062d0c36071803904d909e65c88142848f3bec1238e8b16f63c12123c247195500be1d3802e848f062c0868f0b020e36dc7078279048e378c0c280a3019a09b418680f509161924147430d8316135c0b191311df5091e0c5824684f3062c0698e0e849b0e9c3b08b64848f383c0838ba91b6d088e31685cf0eb908768509001213d08262a38081220a101427740038006082410e87fb0c61087610482670446000c109802904ee013c25b867d0582401416581f7145e1c2c3868c4d0e021bf431f91ff2536423482e825d09ba178c941811503a63cc42578647002a189c6ff42098412088c0018213005216e4160825d236e07dc2f38f21053a3d22104c0030426097410e80030426088c0148a41145e1c9410492c0843b09341118003042600a412e82790c621c942f38247043a13342d28491052e3cfa13cc24d0006084c111831904f22d1c3248635052e16945a4424d8006084c12e86430c62000c111824d042600a425b917b0e4a179c123821d099a0c342488f6e8c87000c109825d063209e414b8f3c8633000c111824d042600a4339825d03ee082434d878b00061b1439283188413192414b82091e3d09e631884071899093612682788c471b8c3d687132255093633e824d037e41e44ee82cb0e161c04321424d8006489c1098223096e19e433e93f323c209344ee82cb18121c2c0fa86ef0e02087c03490d70c46423408a816504ba0b04322ced304d63cc2126c649052e09b413780390499190e0018213044600a45648b6f0c45183e32185e92535167e2f386790cfa0a849d687050c1e167a31acb3b09822bf2318c2230006084c0148a35098229322dcc9bf0982270a2cfc7cd1095140e1c380a0899b507c51941299cb213742c940038252000c13cc2790f4240348f18ac90c66212a13cc6e323c5000e09480030bbe088c13c867d085f1a9c371437f8bbe40c218ccafb09822ce213cd2c10ce640c2123ca370982293a001c12904f2000c2f3824684f3264426089ae825304a413c89490cfa0b2c384900d2616) (q (ReplayFast.packedGroup 6 0x17c02c805d075a30f42df421d843a0e6c06c821d073641e48378649052e071c7238b06843b08743118725136d0876428846302521b8c42b821d0e4a2bf210ec7a3097611f410e4463876e118c58a83b708c62ad43598ade88c71b8c326846310a204a4454851b10af1c94597451b8f42403428d8eef2525214637187ad0e261c943f5893e88c7118c4288939159a455415c88a290a31b8c42c81bf0f461dc442b44638dc6084c094864d22d62ba455f846310a12166139884f01b604a4928916b20322ba242bcf671c56158c569830115f921461cd89b102522ca241bc41d19dd20d631f842a904f030c21285df155d1fbe99b80248b6716cc14f41359cba04d43f74821998e4a8c0319274830f30ec0c3853a849f0d7c7d64237849e31ec11b43b98612008426c838707720e8a405c09322711fbe640810d1c091f5e2b8913289031204548847714e50f9e1f38a8c8f97388407e8cca8f870a5c972801486530914194430d819e054418647b995b603623dac5e716751ece0e0870b0e1a1dc43709093232d1e7612d8f688f3718b451c46b18b561ac23c2c4110b9e46d48d847798276068c12e4761898e2ec239dc5d50ee2131c180873a847b070c11e4757858208c479846a7839641e22e6c5cd0d4d0b9614b82e48903120423d81c48e9b08c4337474b8ee21cee60f912d0ac51cae2d585128e431a1c76a91f08c8718fc32145f38ce617ca289c7f90a25064606e8190816302c486d456d856e15b2372c4bb172515562aa8dc08d5f12ec93d43a58b8e0e9228bc4810a2d1ab6312936e8cab17449f5456d8ba6086a2b2c4c71fc510ae2e3842a8a6348048b04485995e186488d446d8cda0a5c3fc8014888b173c17943ef8b92254a1bed20123d2497a185c649052e2d22179c30b13aa0bcc547837d20fe1f2c3b4919d14e10df61798a8f06a7138c0de42f3861631cc54c82f30cea0d4c47b8a71278e13249eb85c506ee309a1a9ca71061631cc54c869913aa0bcc1a9896f0ff62a5a1a9c9d50c7e19d481085ff152e298c543930b06f21f146eb875503ea49645fc430b85e619d4185864906fa1a641f78f570b8a0a5c8379079169229c406c8229088a0abc0a88352888b19d425d84c7150e298c71f936308890fbe185837d07b30a5c6ef826f062203621bec30b151e384c14b826f01b629c48cf81bc861735c454c42f394320c2c1794353a78e192c9a18a1906a635c454c8699052e41bc83c866d17921b3c12b8d3527990d4e6b883dd15310c2e2e38a9685e70ac454b82d58bce3722156cbbf1fd50a2e303929a843b1d0c3aa8468818f0c2c8cc40718a621182024ce25199e03f46e14005806609bc14c8273240219d42db85b50ae215bc0e581c725ae22bc395803304e616dc0e39313240209bc14c86750b6a4b5c2b3848d0ae215bc45781cb04de19d4740864b04e64b0c3cf80291bea001406b82bd209e168c88391351bb60d1c8e980710f8500ce017837d006638fc024826d132a09f4156404986fa00cc0958e3f01c2480433a826b0f3e070c2ff8f4f1172031c10e828a806700bc024800d007600e401982d502b6402c42782fb0b6e3d4a16ac049001a0c3414c8039005e233a156c48d27e901261be802f27f6012434f82ad04d60b54a0b8d1f16fa3a4465f81011c310b561be93fb00921a7c156826b005e480433a887506a50ab69008675055a21d44ca404986fa4fec1ec826d05320ab48c78048855b09b4179829880930f64136829906fa4fec0178675055a09f416a92d700910f66017826b0396464a1bec04306fa0a6432583d90b6e19d496b80d10a9a21c41f74457a2560adc64b870a87df010c13583d90b6e0df433a829925ae00bc3da86f124523a04246925f1c42332c8548c2087b300bc021826b1dba0a6413e82ab21520a0c378848d1cb9056e2ef815b284e08f21bec043053209ac179c02f0b6a429476e42d5805e50da145d2070b6a08ee378816d891a3eaa063c0bf0bfa3f2205fc289051638d2021cf39005f480412e913d02d2010c137826d01b600e411682210396070c15482af14ba16dc76680cf028635dc05580251f4a0b5405f80c7275204f418b8f891dfe336417d802f104e297a063c26f019e04ac18640bf84de0abc067826d038600e49ff830c80870974900913d02d20a641f780bb008641a42db80bf055209fc063826b18d1031e0b49201227a0a641f7809304ba02ec2fc80430476177c1578273019e41a42db82a904fe09f414080bf02860c5c063884f273a11b486586af07b20cda063c31705f6393a021c29904ba48041128221040a09cc02182ab019e031c2db8e030b6a00ec1be845701c5031e12e8225044209cc02182ab019e05a4900913d05320fbc10280bb0286031c0b6831705e6028442782fb1f710bce900825d044a088413980430556033c06381690532050c89e83ef017608140b68317012617e433a80111d2a38fc08f83d908da0a1472382ed05e511b668988930c96432a1ecc011091a2d5a0b6c27302da00449ff8e9482db4bb41ec40c78ada419c705404382d2480489e829907de024c12e85f90442081411280bb017e02ac0a1828104fa09fc1d3846d04ba084c0b480430b364abc2ce40439bb2224c356802d00aa010c6838cb302da0f8c20580c688db19d42db8e030aca16d4236862887df) (ReplayFast.packedGroup 6 0x2940918d39196e204c155407d81fe022c026811b09b24b2c02d805900ba01f469c8cb702ca080c99283eb02060b1c69e4103a49603147f3407d809a4f8c07f805900ba01f415391a71aaa47142fa86671a8a34a40818d6080fb4d5403e8093014e14c203ec12701fe022c02693e3259604b440693ff00fa00ec390412d80ae049c1e48675023613649f180590766209c9bf91d10cae35ba08dc05f00b201746ae8d3f040a0e9c6bd404d809a046a092c05900ba355a08dc0ff00b2017c02e8d5d1a7e0a9c6bd404d8cea022c08f8ef707220bbc92590bd0556022c026811a811703fc269808b0256058c0628057025634fc02d805d00b234e4102812510c2134c7838162824b140c83a408b811603fc09284d300ae32dc0b28d3f28120e1c096412580ae19cc8e185df26c6049411c815309560e1c7a7865b10ce06d467e415380be01646bd408b89a603fc02d805900ba022c69c926b1a79022e045800300b6017442480e7038a174415890e10c5e2d62096c26b1e9d03fe07f8081025a22040aa84e910dd04b602f812d108e1e0442640ff81fe0204269815302e2134c03d808100b6017c02e816702fa39f47368e7904a230aca1280a504d105f602d805d081a207c87087050f9a44544214171a226067c5da416789a6015c6cc91f90fde10ec92585fe82a7134c07f807b0102017c02e88490ba2054c0b383cf23f222641c585e70b7e492c3bf88170f923fc20b3c05b00be01740b3415380ae016c02f8bbd096612c421e843b09ba000c3f786ab01cd03fe02d805f00ba054c09580ff02cf226407385bf22d2438207fc12b010203fa0aac05b1092226424e888082a7020402d81531092226444085e7097a06bc437415381020136026812d80be01641d684630e661d4c656408b809a04ac045411b80b6017c02e88990b7e1e243bf87050f92438498580e7102e04ac087c649153503fe026808b80b6017c02c805d075a1ccc877846321c220a2026c05b00be017442685bf0f021e2442387050256438440f403780b6017c02e869909ae00dc0458f57009a2d7411580ff1cd605540a98e8f021e3cbc0868cba821f121c118827481ff022c7ab822b0d324d8c26b810f00b601748ba811b1b7249c408f8c3f072203fc05285370042054c07984871cd2399c0968df082371a64045936322ea3d5c115810f00b601746cc811b09524bc427980f31be239a402e805b1cce04b43fc8487092239bc73884531dde21cc4218879088611042fb412d80b601749a48e6d068232144188105107639ba08dc6990116135c5ae80ff033217c413940ff89ae1a6429d91b9090e4d22026c69901164d8c26b810f00be016402e804d17d63efc8ba83e101fe04ac2548d6301a634a422a8873104621e415887c10bce0c5207fcfbf22ea0f8434c805900ba36e49388c3f1ab2357c29b8341090e20ec418404d80b2017c026808b1eae08946b5404d81163d5c112805b00b234ec0458f5704521a649b184d7009a04ac6dc811f187e2a6c04a8537237219840b88274809b1a640459363021e36cc07081250952446461580d301fe2f5c8dc83f1009903fe34c808b26c644646d9810f009a029c31c8210809b45d402c838d05e2442c19080ff023604b40268d36825b016422a8d78823721cc411884310a60c0426386a281ff35446c485811b0503867ad906b2129022e02f805900ba19d43398baf01162ddc28d8b8281172ebc85b910d01160e9c09b408b975e30c402f805d172e2fdc3d7811b17f500de34c805f00b2017401b8baf221e2ddc5fb910d2092046c8dc4037806e022c118826e806f022c26b8699090e038407f9311025a059c01b81530a81059e26b805f00b201740b3819b1aba09e46b5412d890e1a648eb82e3234214da07fc7f901c20c84243808b20de3d5c26b805900ba04b40b28c4501f205f407f8d610d7207fc8ba8d4f1b0e16046c040ff8b8a01640c180ff1a5d060e02c805d0886115c3fa417d80be01646c280ff1a6504b6243805b00ba05f40a9812d1a1e3674737810b190905f624384d72566121c83790f5001a03d4042412d80b6017c0be40e1890e022c7ab84d70d32016c02f878b083a20dc70092d50c461f44070812d02a60f040bece7f1916042c6d0412d82ca0f447f083b90dbd038602f8059077a0f346b5408b9eae1a6404580e1090e060c0968837077a054469f40e1811603847ab869900be016402e817d062e0c741de83cd0c4635743e88e8882fb15cc0acc23104d9022e7ab85c502fa056412781550116097402f80591ace35ac624834522ea35a2045c05900ba1fc44198831056e4dac045424f89ae016c02c805d049e058c69c819b04f234ea127c17d1eae08c402d805d049e343c732424f80b6017c73a415982fa037c7ab869900b6017c3c592d50c461f441188159049e0f0473a415982a205540698159076a46e42548d9282b3017c02c8d49189e0404699412d89ae0564096424f80b6016469d417d89ae1a643fc84870306107441b851302fa0dac2f8824e83071a64243908b09ae0384428869d02a2150429d8801030612a45e94851a1d22fd234ec05b00b2058c6a08c470d3a0414692480180be01646c28d49021a313a311c05f00b2017440088a50ada40e42df45f396aa2e6228dd06b0be513166cb8bae8987131426187d888c7))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc247400d8c9e10a2004c183003e067c00482e11dae2274827803d1d8100261708009113a003498c8b27014e025487c82950522345c14b831d0de2123499982df1ed1067e0c1800905c222740cf81b501aa4c6431490f9026d067e0c18b27036a153409f401f8306007c0cf81b5a6320294079419fa6320024170889d21f20a540f08338801319d4170889d001206d40cf941b24be1a7c06b80cf024e18a4139856b14a906d60da931908020b8404e8338801f007c007868125b906d6002888b20f1002617081b5001106e60e18f0280130b849008675113a06e415482af03be09bc13990b50c7209fc43580d7024e4d1c004905118d1077e170803324020a5c83786a71e9e3ac20dcc2e1240219d444e8205033e00340ef862903fe0a5c83791a91bc616440dc41ff85c22274102819f006642d409f41df8cea034485a8f84833f480433a802510d63b020c1c19f00420074175801103be04dc43a908505da19240c1848d19ed060e0cf81df026e060c17641df833e0bac0088021003a077c19182ed10ea42140c18cd883bf0a0476b82ec833f07fc0cf80a50669067e0cf8b6119ee077c14b8335014e001416241df913a0cd419c8137014a07fc0ef858d0b0a2d320ffc19f03e30a5c246419f96c2067a0dac0950669067e19c8cd90646227482885850b1a40ec9908bc7240d060e324858b0b6905f663c823682e342f45dc416785822d7c1ce415589c213a44fa4153832e267a0a7d381245208420a6cb290ff22c82096c545199504965ff80030ed5043e1d992aa81c308a43e7407ba662103c2da405f80be000c1728557130d017e34c8487211501762f3894280b718bc5b440599eaa1df43e492a680af0c043a5878f0ca901363178cf88083011402081f0806f038401b8125109a015c3d1873500f6218a01bc0e1006e013401b864d00b6016402e86e30f461b4c37787010ada438440288290bbe017c44c869b180e48dc3f2405f806e016c02e86e30f461c04870882900b21bbc2b688050eaa017c08787e5025a054a087c0370dc61e8c07085cf1b1a218a070c037024a229437187a30dde03841db88048207171c3b5407b80be01642ea90d080eb192c78a8d5b0049015e3718036809b1b8c6058c0c806f015c02680370572016c02c818f0ebe1c2c369814d09921fd202bc0370572016c02c805d00ae17cc10d8679029a1b5c3888b9880af063c01bc037009a1f4c02c805d0ba6115a026c07500f6016c02f8057110201343688753094221ba026c07500ae01ec0818881097e0ae402d80590099015e02b8699020601ec02d805f00ba053c3c487870e0a1d6c0aa810f02ce12fc15c85c71999059e03d805b00be017444182b921c2359441284b709964f64423410f80f6040c02b8699029e1e2436c8037098a059c0878e1d108d059e03d8103029e1e1c3ad81550e7e016c02f84bf093e182c15c85c70eb9053e03d805f00ba053c2df815580b6017c0a9c889094221e20a7c05f00ba1d4c0a785bf00f6222445282b9097e088a0a7c75300ae1a6403d8037098a053c44482b9097e387442688630c5e4fc20a7c05700be01742e1814e820700dc02f805d02061d643bf85bf0fc9040e03d80370fba016c02f84a10fb501d603d803700b6017c03a87dd1776040c3ac87d50efe015c01b86a70fc230343f2414f8e2a0c82045c62d1b7501ee1098057006e131403d808b024a1f9442688990572132c2e884cf21ba0c6c651412580be01742e385bf0bce3252087c05b00b20ae4265804c8117130c08785c708c6022c3ec410f8fca213460387371765022e02f805d0572301c36a86d90efe022a03dc05709a200dc26285df21ba01ec001805f00ba16fc2f3877f0f92043c15c87df23121f6a087c05f0f8101ee3f2889900eb0ae40c98c070dae1c441694057806e1fa402b84c910d1015e01b87e90572016c02c805d00ae20242b686f50dae013202bc8bb006e1fa415c805f00ba171c02b8daf0eb9015e02f805d006e1fa415c8d651156171c02d80590c1217043c490b50db2053a026c18f029900de02686ed0e7e00dc0aa404d806e01340708808809b00dc02d805900ba043c092812b1176013469c8d3f2232179c6a1404d806e043c09288bb02a61dfc3e4804d00ae01ec03a83cf09ba13c4279907f015220741019252824b00dc44781250eb21dfc0aac8bb02a7017c02e85be825b020402b812b20ca32dc69f8beb03320e14483410f806e20b401b810f00ba1c0c3bf805f0b7e22ea092c03700b6017c250887c821f016c02e90e0809b00dc0268809113e015c02d805d032e043c447811b0dfe20b208dd0d7273a081445c9208821f00dc44f819700b610e443e404d806e0adc44f805900ba39ec38586ef0ad900de01b804c8207016c02f8bbb222e4a7a026c04d0052013402d805d02061ff445087ec8207017c02c805d020615b4376900d0e7e4184414410380b6017415982a50e0203fe385912881c3016402e856c81171704304867e80fb191c6ff404d811603fc03e8d3f00b2017c02e8d5d009a35ec84d84a28117013407f807d00b2017c0538d3f220635ea03ec07d01fe2fac02c805d16ee013404580e10dd60b048d3810e81c303fc092407d809a022c03e8c2b01c203fc02d80591a7901f6026808b1eb5013607f804d00fa016c02c805d0122) (ReplayFast.packedGroup 6 0xb5c799404d8b62003a01ec02f213643e40048017003e0bcc324827712aa00f40df8f1d22521c2c38687710dc238ac0f781d3052606145c58c2b047e096478f8f3f03fa06b437490f303b61e9c2bf83371e6900f6004887704e100be00b86491cc60a3a00fd35b04b63cc200bc00f0b4a2b6a007c009002e003c37187250f5a1c4c3f588fa802f005c007c01f007a003c026826b005e012413f8f46805f135c14f825d033a44f4116802f0d1a2f9439785331ba633ac0858fd0809b08ec01ec649052e060c3384017807a002400b88fc807b002400f81bf027a005c15c818f05a600f4385870d0e260bcc37786e1039607cc12e8b8912ea013413585d3043e19fc0a48dc2807b002409e80170076132453b4017852e377c00b403b8b9e18b49eb401f8012007c83c82b4803f41e4136848d0de23bcc14181e3026a40f47b4401b953e25d42e68a1e802f002414b81a11f223a9a007c48f09da3eac1358e451a164eac72580c526fa3da2006c64b24da40442cc4009801e07c4007800d052e005c00486f119e9002600680090b420d1c0078297003609ac701820b17c5006e139800d0012168400782970b6e006c00b800d001216841a3803b003e15bc042852d0696026401e401b802e003400485a1068e00ec00f800f052e006c2db826b0ade14b4378803d19ea02660838ddc802f003400485a1068e00ec00f800f052e005c04c82730b6e15bc29686f10a5102160428346813316841a3826b003602161f68be31989005e00680090b420d1c0078297068a0d0c00b826b00360fb466540178686003400485a1068e00ec00f800f052e09cc04284d50b6e00142da90b5039e071c2b785671c3a192c296929d11ea005c0bf921502c2137a042c00f001a00242d083470076007c14b808509ae2e8c2db80050b6a4c0c85a81cf038e15bc2b3864b25ae4b8c29688f5202e4252042c00f001a00242d0834700760a5c2db85b5260615bc2b3864b0f7a023c00b403b801a002436e86cd00760d0c373403b83e2003a00fc00f052e123c0078297003e13b4373401f801e0a5c00680090076007c13583470b42101404281a109da00f449b85b7216a3f640b9408580760034004800f003e0d1c14b84250b4216dc2b79030807b00340048578803f00ec0068009068e003c14b803b001a002400f85a08077003c14b848e803f109400dc45b0b6d003e007800d00120cac5c79358801f0034004842706560c8c04980a7001e202c0ba9391085200340048427065614bc1918e1d1bc9003e0538093001a0024195842d014e024c0068009084e0cac1918175272210a40068009084e0cac29783230f160c2c2db8794801b0034004801f0c96003c2a6801b052e09fc14191e5026e15c41738027000a00ec95b8f6100c611fc050820d0eed00ee007801f0012192c006801b05061aec8f2401b8a9a192c191826f05ce47ac7b0826d107e15c412d8f3c801f007c325800f003600ec19193b504e100ee01d800e8037006c01dc2970b6d006e32583230fad003e00f8009001a1b0c3258cc905ce3b9c141926d25da003c899801a801f189c007401f803e036401d8273003e0034042828700790216137803b803e16c4004803b1f2a337c1a5848d0b5900ee006801f0b620a7c14393b4803f003400f803b010a0a0c04c826b0b71026600f800d010a0a0c85a825d013215ac76e4099803e0214139800d053e485414381c710d6025c07940858012007c006803b1f2a337c1a5816c8077002414b8ddf21aa4634066906e803f16d42b89078801f2d44139400d801a0a5c00785b5001e007c00680090c9602141398099268a07842c3803b26a223d409b8f1510e1026614b864b04fa00142db90f90a9a44042d1408584ba0214004800d003e003c04c864b052e04ec17393b5004e001423f80a124ba0a743bb40998076192c75892b501c615343bc8f14801f007c007864b053e0b9c139803b1d85006e99993b504e5003e0da801f001a0a5c007827d0035003e00f800d052e003c00dc6f11de5003e04c81e70036008c0074099a2ba003404290a5050a00ec004825f003e0a5c04c80a3014e09240ee813705ce028401280bd0fc64bb45ca86f1021e03449f28bf1004e35b427f90991ff5021600f827280e3387c0f3401f801a0a5c004826b003e18743258cc3027e01c412f808508c20f142964071801a0a5c004826b003e192c1408cc318d2330c0388fc0827f072c2b9800d052e007c3258cc30c3a09ac00481b504be04fc6e69031084906d60f8800c827f002412f8b9f0269007e0068297003e330c09f856b036a04fc0e381df26b6003400f8297198615cc13580090c4a412c435848d0de2035c12f83c3078e05945cf801683bf003400f8297198612343788fd0836b0a7c314413f803e003414b803d8b6644ca00fc03d001a0a5c00f8cc916d5007e2b580090ae216642b580090ae249b40f1800d052e123412f83f30bf10036191800d0c96481c148935b04da345400f813f0fae120c0c1cddf0911007e32583230fae08ea006c00903060a44146864904da00f4661914f0362435404c8093014e007c161800d004246a45be9370833f11e47d541838306067c2da41838306067e3248293213e41e20c1c0430012426c87c801f17423cf200fd0d5064647ac9c883190d1a3e5466f834b1f56)) (q (ReplayFast.packedGroup 6 0x2b44e980b3017a023c15c82b111aa26f438a85ff05e627644e892a90412272a05ec9d3032e000c05889cd0c5e1eea059c25d128e0adc4e980b1245a1c2c04c81248163449c05684450e2a023a056c003168e275c05682f30c5a2a4431f868912e2173c8ed903511f20ac450d85ff1512065c24083e4815b2d1c54881bd09c6023c4eb82311e6e47ac4b840a18cea3d5c01440938cea4372021c043012616c404c826d033a3cf204cc231011d024e0218099011e024c118809da40209bc136887b007203847c340938126023c3238099000a3fd43418629013a19a4137826d037e067432290bd22021ab204ec08f0c8e1a1c3a64093811e191c34382310cd9010e0218099000a3fd434586870d06023c90789d912e6190c2f18e4d1125010e002868b0d0e1a0c2e2808f0bce024c179920f1562010c4eb87fb12e1010e34380428127179c04c8005011e02743c7877121624cf47159223037e07d413990bb14ba0abc43b80930b2a4e7a04ec5e70b8a180204cc00501321774179862d0bbe171404e85e7143a299c9a184c714e902763008dc90f1a0ac48068ff11379026612e80050eae023a04bc005009d023e002804f011d02362f3808c811f001404782b712ea265454f81bf0396179c30182f2811f00144ed8979153d02363e38692810b13544bb841d02ad01c61738fb480cb00144ca406180c2019458a81cb076e0e6c56f862f02b2019458a8061076e0e6c0288ab50d62248409c8b1a80a3019458a80610346072c1db90b5073647ac353823100a24efa032c5cf00ca44a451e821d13ee094c58d40658b9e1c3c35486010bce2c6a030c99900c22c540e0912b0e161dc47158b1a80c301844cc85d304ba01945878adf00d7000c23940658ba60adc895871300ca06f4118940c80cb1cac56f805b156901861cd8725163501362e78750808f1a64021c23107a900f62a580e8806f179c575402fa5120012007c00f0a9a192c3268027000a0edc0e383130b4e002c135848b028237b43ce8c4106de009490a8498801f003c2a6864b000a169c005827d22be166a007c0050b4e0a7c1db8027006e0014005826b0b4e4a2418981c70a9a192c007802f11ea023404b808f026500be32688ff230200bc70b4037800a4a24937400fa5ae0014005826b25120c4c0e3854d0c96135ca0a8ba301ae034c3fb88f510e21b04175800e805f4b0c6fc401f931648ba00ec0372189006e01b86bc802f00dc88e400f83c6169c9a7871e801709b42d3800f0016005c1fb854d0019005e2d3800f1f2a15540058371002e0db2007c5a700160ccc79e8e070bf1002e00585a70a9a192c2cd871f013a078c007835725f22edc79e400f8b4e3e942a6859b251245d400d8359001d006e2d38f9d2512153497c85751f121ae4343839718c20f5456b400f8a9a169c2cd8c1920860dcc7c186311036035478a8c5c8017002c007854d004e169c2aa926d1f2a078c23c8fab269e005e2d38cdf06c615cc7d280171f3a0ff4295401787be0cfc2bf930d05b61c6c1c790e70b4e30642a6864b25ae005c40d887100c2124c6bb837b015a01ac05840179832035478a8e3701fa372a007c5a70016178c2a684791f560d642ba85c514d1002e2a685a725120cfc2ac864b1f66166c38f83330662002c66f8fa507c611e47d5835925f23e2435c838d0056318416c8f9c80170d740cf4009a2565082002c00f00160a5c0028009076e16da004c017001206f4002863700160a5c00785b50c9616dc12e9127223e009c2a685e3039e071c00d85a302764ef4827905121f2085a002c00900160a5c0078a9f000a06f450f80198562197a00bc00b052e0014007400b84da002c01c826e8017003c00b85b50012003c00f81b100160c8c32585870c5223d488480170086006400f81e324ee192c19191d10012003c12b81b10016161c47a81bf002e461400d826f23d6036c179801d07ce0fa454f401d837a18dc23c8c6f14ea255c545401b837e074c864801a8033192c00f8009001e06c4005858711ea192c148800f003e0c8c3eb81e30b1a15fc12b800904de225405f832302fe053c6698e9b1e4a39cc7bf8f731ee205ac0598046801701940058019003a019c9ad80711ffe20f200fc26f002e003c36785b4802f19241378b07002e09b400491eb05e609bc324800f04ae0c8c00f93b5005e0b3c1ee83d90bfa3d5c11482af061a4f3469185e7247e29d2017c649005e1224337402f802e007c900826d038619240078e470b0e0024137803911ea095c8f590530cc613d42828ec91f62179c233401f802e09b4191800f04ae070c137803923d61924004801f0d0e414c3318d190b62161c47a8075130a3b2427a850507d2119a00fc01704da0c8c1378649001e007c04b80a3012202948a785870c5237bc80e802f046645b4188402f8012005c191801f04de44f48f582f31caa1a3425b815d11c20c7a00fc6491c7a2eb4148401784ba002400b82f3001e09dc00f829b04da09bc0df80390f9e074416181a7048e16c42bf8f1f18c6090436d90df03f6080471587710f1e496a00fc009002e0bcc01e81c1005e19247688cbf003e0a4c12a82c3217200e46d2401f802e0024179803d03823b448f3802f21360c8c87c801f0c920a240c28b8b048e30ac12c8f1f035a01349de8f3f04ee3cd492e832910d6) (q (ReplayFast.packedGroup 6 0x1dc400484d907de02042e7804d273a2cbc9a586052252178c2028a4524ce401c4068f2320aa49744224079802601e40df802700f2004c3928b2b0382269203cc013254a1b8c3d687130f521aa43d186ef001204f404780290a0218cc03c8097067e4a4430287250bd62cac4d291a322760adc0ca824c80f301e4047c0130dc61eb438987252252291203cc013009e4a9406640778c7e41fc83890890d26032c13d401380f22cb403b8ac315da004c1398b3301b6151c82f8564802706fc03c8b2d00ee2b0c576830122f22c2c00987470eea01dc5618079165a17542b1407980ee2b0c448800900f22bb48bc85d10c5e01949a18a4680cb072c7fc938f0bba09b4032923d081e081495890a502f901e628a8b3280ef002403c8b2d00c601dc1878b330bce269c902878d201a4c2c0028a0480ef2ccc0048079165a4b4403189a70bb6136403b854f0aa21534861837d073601a452393af03ee1e2437b856c80ef002403c8b2d1666018c4d385db0af601dc0538c15011e291c0fb8095014e43e41308f20811f01dc03c8b2d0bb615ec0df8b330bce002403189a70ba600a420c889702ee3644902407780f22cb42ed857b037e2ccc2f3800900c6269c2e984d9011e00a403b8897240a1e3c3c686ef201a087c10c930b00d207d450283d724a6452c5c2408f9666179c0048079165a018c4d38a47011e08d4502408f948e001403c8b2d0bb615ec0df8b330012018c4d39289209a0e6a03cc079011e291a03cc079216200245998ca90412269a03cc07901fe291a03cc78f001201e4040821480f302fc03c8687001213648828b32817f173c20292df1665023e004821500120824599407980121f449438b2c80b31fec5974009811e002403c87f9000602fc2e7862d00b240d203cc08f00f202fc06b800900b203642f4810f0222380494280c8822336c446d410f8b9e1e6c63f40d9817e173c03c862d01ae023c0048059125628048ff903523b613747008ff680f3023c03c80d9011e02fc00480590ff2160a05fc08f001201e402c89290222043c2bf87f9017e0534453845d1e321442087cb471651035e047800900f2035c4948abd021e04464ff8111022736c459441118afe05349cb8b04821f03642bf80bf029a117441c40d78c5a016408785cf2069023e06b892f00f22cb4820803a8013035c0218005001224bc14c8055031e023c64886f304dd03760e081f28013010c03c800912522b9c0c7805508f6037408987270ebd00260218055000a002446c88d713d2063c17f847b1961002600280430222065c0c7892712221a6417f847b024a12dc5a98009026740fc9ec90aa8013508400487b306a9049602c86408223010c02a8059059a1c343638125122211ec08880ed12390496021812508f611bc56c412580b20b3438686c700860154089811101ba03b456c40fd84da0056002801480f301e40e580d700b203f4092923d277e16ac8208aed279e2ccc31781030b8e31fa092c079039609b400281250e2a0a62092c05901ae01e407e81250086068c2ee813306ee2d1c4958517164504ce0028e5e824b001409a40fd80f2035c02c810f01fa010c0028133024a04d657689e90e2a183c57441258c5e01643b587c500f2049438a813510da2afa09ac62f0ec1049606b8059125e319456140fd826603f409241338b8e1744560412581ae24440928aec81fb043c02c855c80f3035c02c80fd0266269c49785d320822bb431786a10f261d141cd9289158617640df807905ea1e5c225413381fa01642d58133251236d4952800309ea04d43178ee5188504d609a80610f26264a09ac76b0f8a04d45919213165d04d624d8793133d04ce0878059026625ec4818aa30ba650643f5413381fa01642e881330aba2442099c5d1024a156c02d412580be2b644f49397168e07143fc8ae8821f2d4c55184cb122102260448b7881fb035c07e904100b203f4002810f11ae50843fd860f165d043e023800281fb097400280d7021e049407e829917fd049612e898726c22d1c60785a515d1043e3178e8711964a949eb40fda6c2269a06bc6e30c6635d437187ad0e261fac49640d58e4a2caa066c751001e087202cc2b900b224bc392892c80b30ae433d8059052e2364129892c80b3016415c892904da06fc3b1892c80b3016415c892c80b3033406a80590e2a0ae4497405985720354066892b125e1a9c02c88d881ab0ae415b88ca819b18cc1db86510f461d0c066898b1195033615d89872336264a062c5af25f502fe55980048167179c58040b18bce2962056c0810bbe1074803838317d243e40b481b28133134c2ef8081070e0c241eb408f8086001402a8684808702cc002808f015a1a640218099037a4d9405886470cde117405f890f11e61afc46a40bf8132023c05880bf05e602b434c804306461a3425b803a816306f40598b4711f202c453940b3800a02b4021808f1eae02cc85540bf815a011c04740b389ae024a058c18f233647243af40ad800a02b2045c2d30e26022a056c08f015a02fc05980c50162000c892896d0e2a0bcc1328a92818b18bc0e240bf8166065c05f8353210502fe05f88c300522f5205fc0ad01660ae4047871505e602fc13288fa817f023c056871505e602cc158819705a21c3c38486cb201a4a7c50e85ff151502f6224879a8167) (ReplayFast.packedGroup 6 0x1e00886e30f461c94003893b15f21d0c00391228023004437187ad0e26001c392912b1365004637187ad0e2600b40949129002100b600380090dc645ac3928b168023001c3928a50800f013c008855918961b8c3d18771005a101c02c855f037e213c3598007009a12ec004935101921c94514404d800e00442ac8c4b0dc61e8c3b8802d080e01642af81bf109e1acc3a1939d04e64d4423880db08fa111c75b8431001219cc0648875009a289a02cc6b30022156462586e30f46001c2a38a291b1a242c094800922d62ada016c02d002218cc37187a5011a2aaa016c02d00e6001c90080590192002202cc6e30f521aa43d1805909b501ce21786e30f521aa43d182b100b228d2016c0110b9e1b8c3d187710c56213c0df8e2b005a247c3b5402d916a00442e786e30f461dc442781bf0abe150c4588e2b0f4a001c31581c903860874325921d00124ae415c89188023013c01680970c9a1564003801100fe1b8c3d1877121620c2403987ad0e26177c04284d5083a33cc27d905505de03640c6918f0b5d0216003804f0dc61e8c3b890b1012e00b418480730c9a156400880a100ff0c2401085df09b2020496280991cee01fc13590310cea0e8a03fc3231ab60312008c0110042008c2ef827302b63a544c68081028642ba039c5c90a8e38ac0df82730a923a52016d2c7009e021404b80070dc61e84806864d005a024c03980a100fe0024056916b124502b625f803a81431b8c3d28003000e193434d90730012028449a8409123101fe268807f004a40ac8de40738c9a001c02786e3012e021401687ad0e260632016c33f0bbe0e541098559027a13640408f4f273a0374280841d208a03fc056867320e6470c1c29375004a09ac11e8729281206ac89e8db302c602ac35280f324c216bc6538f1703da00b403986b50e0e10541f18dd881ff49542be802481bb3b5c1bf4085800e1b8c3d187710bbe156490089f1010a06fc715882b20c6226a06cc41d06d9001e37187ad0e26001c16540d78e4a2342003c00701ae01346de40d7800e4e5423e8e17009e1b8c3d1873b27ce136431987430ee219f406b82732736036c06f8653088e00242188673253221d206bc1bf1c562582003d37b0c9a001c15b874e81ab158458f40b7816e2c640048b43198e03362a985e72139032e15b8d21206902fe37d9070806700140198b66816f02dc49e818f198e02dc49e80bf0e16363457d40bf816e1d7c49e40b7915a02fc05b80c989a604ac86b8e3f0bfe164c101811b09e2201c61a8ecc817f02fc26988ad016e04ac86b80c9024210844ca40b794a602dc89440c98102470c2ef85ff21ae4954002812f0b3d02fe4da80bf1e124d8205fcad1098e2bea05ec43509820e7a05bcb430e124034425863d163102be9298bda814318b49f6409383862982047c26f061a48ca035c97d0595017e1a3836b0085016685887710a8e0e948dd40578ff2018202ac32f06d9005e324866c80270cac02140098026005c02b80590afe017c4ff80090ff205345738b0522ce3c6422f911a8013005c02f80090086004c573825d00aa11ec09640098086005c02b805f13fe18fc009800900d6024c55e8b2b081610aa03cc6470d3211b2035c01700be015c4ff863f164210442158b2a80bf004c02c804700be18fc001871500d602fc4cf406b80063cdc7438ee480bf015c0098059008e27f438a894d0ba601ac4f440478ff2011a02cc05700b22d1c50040598026017c0048db100b2268c03186b1157e010c2058835165d01666d8805880bf015c00b811313fd015e004801320de037c14b800520f219245b9800b00260a5c00280570b523d6202bc017002641bc06d800500be0a5c32492e50ce23c64590800308ba2c1428881970ecd005e00b80050026002402f807920f20b243248297011e028456084c70b9e06fc89f8b2f00ae1fe459240a180260cb400bc0790012005c50185c90bce082430089e10f1e1dc49a689e880f3005c050894d0bae0adc03c40a18012004c2ac830a811f13642ef8081011e01c48f08f4e80f30b5450140378bd60adc165870b0dde468c38786a90e1a1b843b880bd232e3f7c06e834f0d6d005e01b80170b9e004c13b85590012178405082c104ba300c7ab80af00f2179c4d240798c5a07048928c09231607dc03c4037802e173c01b8253134900de31680130b9e190c79b912b224a00dc26e870b000638043b88f13008502be2e780408127177c26c86990126032200bc017002609dc00480af09ae02da057c5cf015e010c02085e715d61e1459240af8b9e005c5a380410bc6179c59780af1582173c00481cd0ede403416e907e816f1a6409980b681930b0409b903e816f173c1298ac0802f175400b84c7006e010200bc5d50082005c1808036802f2d1c2ea80410bce2cbc2f180170086004c32385a925ca02bc05b87710f1e195459240af8026191c2d492e50a86185c03e81d305ba0f2a020d09d1fe1005e2ea863f1202102c9458b0d21ee1e3c3c887990bda17ac3b887350dc21c4c17b83ab07620104168838102de02bc1c78016817f14044c9839902a611ac34b408f8102177c700841d070501e60148a228027004c03c83b70026035404787250025023e04780130dc61e8c560873b15d5023e009863300f2013c37187ad0e261ea435487a32162)))) (q (q (ReplayFast.packedGroup 6 0x58406d811100d2019409a8077016e0abc00381f50a8e4cac3c187870e8a1ce4357810f097a0eba088c07109ae058406d80ff00ee480403280b70282044415e82af000e1fcc0fa87b70a72498c3c1845d0c7a1d1475b81168223304407fc07103320afc03884d702c60abc1138994810319d4038920109ae01943108627055e07d41018205010245240cc82bf2766405c3f780c105da4902040c007055e01dc038920100ca02042f380b7000e151c08d81f50b7a1e0c3bf87730f92154c06e934d022d030600380b702ae04b431d8dc681030abc10184d70bbe02041f586771fde069203bc0712402135c155939d0afa0abc3f78203016604ac00481190312201c61a880e80e334c403880ad018a1a6c8df82ab00ca02dc09f8071015a031433a80770456058c919817b0182301407a40c1800e0dd492781570c96474470a4077818a0aba038c0710182001c03b80d70106044203bc00700ca02dc2a392a901ba01dc3e290b125b645f2060c0ff022a1a6c9f08065016e035c0a681c5086a030400340ff89c2045407f849d000d03fe25c84e1022a34c406e8077222e458a07ac0c5015a04c2038d2010cea177c26c808127c24e74791925501fe4ffc03880f5082e107c298817d0152204412591a682fb048c9b98813196d03d6002869b0cb2196c07a84611b1505de04084d90bbe15f49ce9255004a4d4c0194173821e020c08b416f88d6138c242416d82ba3e920b5c33f060d059619f830480870d14021415d8692010a0a3c34b008504f61a7804282770d440214139892610fa08fc493023d00262578008826312c4004412b89660022094c4b5001104661c4800881b313c400440d582620022062c12b001102ce21d8008815b134c004409d899e0022032d20100c902662a6809c812f0d746d440938bd22a9a041c37909d20ab203fd29b0c0e184c0a34077a426001a02ec05d0cf219f46e4405d80ba13240594007800e048403b815d000d01de0b58007815a001c0628d8d0e1604e43f34037825a4bd2003c007015a18bc04b8083006e0284049807f2686130413382b7027a0b2c385870d0e121c0437e900d00ed024e01b80a10c7e025c04182b7000e002426980ad0256024c26380d9042a02dc307929b23fe055c2f184dd251237cc25882af0c421c7499f4093812e020c1fa80ac806f025c04180ad0c5e449404b8083000e002405684c701b2108403f813d056e0b2c384900d10da055c38786a9000a4a2404980b723f600dc1ad4097800e002426980ad012e026403f813b01aa131c06c85df00c6020416580b70e161dc4380806b039a101430b852305460a841c3811503ea3d3c5a7816481ab02b404c807f019318bc9a14099800e002404b80c8800f02b43178097092612ec0038099025203540cb8191069a46749b380c50eca01fc3a187550052019427c8469016e0c0406c40d58cf6124c003812901320564062819305a61c443b4834d2121001e0038121000e020c15b80ad097618bc8668092800f02b406a807f023205ac25d862f27ae031426b8995000e045415792331e2105ae72f811a823304640aec11b000a48f40adcb4702ad046606a807f015a12ec3178119018a04e42b44119812e019405b84d70afa4e740028b4702ae06e401292c50126036431e84e908ca46ac3e2869481ab02b425d862f01aa03140ac934281ab02b425d81190125001e00380d48167001c05940cb800e032a05bc007016d02c600380b080bb001c02e4159800e20820abc0070735054e0038ee0829f001c693414d800e4f520a4c0071b45050e00388d28283001c17d413f800e206209dc007282104e600384ac826b001c7e14133800e2e72097c00727f104b600393ce8253001c72b4125800e3092090c00724e9046e0038cc6822f001c5714113800e27ea088c0071625043e0038aac81e7001c4c140dd800e2ae206cc00715ad035e0038aca818b001c4a140ad800e2c02050c007142502660038b3e812f001c45e4093800e2c7a046c00713e5021600389908107001c4dd407f800e2962039c0071455019e003896280b3001c4e44051800e28da027c007105d013600388ea807f001c4ce4035800e2492016c0071235009e00392a2803f001c10a9287016d004600385e71375003e33a8628800f003c00885c50cd6001c00885db076e1b8c3d486a9001e009c014893112c233fc9f340118022001c007801f096e0edc9379181000e003c00f83b70dc61eac3b480270052134c49893e708ea321c0044027800e0edc9bd401f896e0edc37187a30c5613642688009003e4dec3b5401f8c6a10245f04011800e0edc007864d0d360974729400f8c66003c013802d002249bc026801f118900460168027000e097400785db09aa004404b830f1cc2107401f80351b3e020c0488095022e008474a80f3191d00b6013800f26f650f4471802c809b4dec8904027876e001a007c007076e001c0268027037e49bc028804f001e1b8c3d486a90c0a1cc44c587a30dde18cc56983a912fd0146026800724de1c940278751001e26da026c097027a001c031802d00121ec4944830f083a0dd482a804d09d20dac22e80511bd21cc44cd404d8dc61e8c3aa88150dca3bba016c007012e1ec4033838700224a243fb802d102a1374617924701ad00b600387f70d3e17942174011804e) (ReplayFast.packedGroup 6 0x1c13686990646004400980071efa197466987d71ee2010c09e8f73012e3dda009c0070cde191c6698f79028e04ec7b98b271ee10046003800f1e62121c89e80f723d9003e00386992116121c002400d800e001411880fd001e00347ca8f3d006a030c1ce400f802a001c136826f007200340028ff52402003c323833b012a0e7479e400f8cea0bb49d093bd251a02948a890ca801b001c007866904da09bc01c86750cba1f5c0028011001a006431490510132004c67881750b763042006c0070022169400786690cea09b4137865d001a198c0028ff5240221ec314801f0d1a02cc85d82a9014e09643564011800e003c334826d0cc619d4008876d003f135c2444011801e00442d840198c4e40da008c0070cd209b413780390cba19d42b39036801f0014a0b80151b160036002808e800f003c00c8007001a017408785e7002200c404290b30c8602dc046802f004d0066003800f0bce00440188085001a00b41ca815300ba097404480188023003401682b900ba017c028828b2685003e003800d00ba18bc0078011029216240264011800e017c00685e700ba18bc0188143020631fa007c62f001a017402f9342801b0044006805f001e00fc00f812f05624e740288073009e00dc0ab85e90c021e3c3b890b10e3202dc9c785dd039637dc003807b06ca492495e4037800a48f405b8007016221049a6401f80be01946e4400f856e001c2f3800f0022221c099400f801a00f400740198bce4912007c00d000e0adc00885e700fe084c00c85e10d0e1a0c007805f00a201cc002862f00b6097401b81450e261e4c72884051732055c073818b0c964b5c17e91b904d6129ca0a4019856e004403880070bce01fc02880730c5e131c922401180b2003402f8005000e00440ab812d0922006412e814f1826007c1ba8c988033018c10480b68023001c0028019251202dc1048007025e1b140088dc880b300340028019000e056c94480b70c360824033401f8bb61ec48184019803e01c2006c05f0032003402c80070162090a032c5e7000d006603280a10032044a032c2b112f2001a02fc5c7000d01562748060806b05b466f4033a4562f748534031806602dc003811b0062179c02a80350c7a4d2c6b9878c806b0ae401a40558c5a00c402e86cb0df100ce8f582990396001c2ee8005015e48f40fa8157025a493495e400d801a00ca01ec00d000900260628008804f04b409080071562055a011ce9b19a64d7c08380f11b89003e26c8027001e00f401184d7015a1a2c03884d900e6039c028862f08ee02f2007c03d004602b426c84b700aa003c30391fd0d290156064810e801f12dc8728611001d00f601184d7015a136425b84e101ae071431785d12069008e345807109ae008c26c80ad056201cc954800680470ac4073400fa05e001a006c03100e2007c04180290122001c34585c524024c5403b825d006e4b0c00680c505564e0c3cf82bd0502215400780a901b203d41ba9175178a168c034400f833614fc17e812d0101003604180710062480403b825d006e4c5400f868b001a0aac9c1925f050221540118139001d00360698055010604949009315024e215408a8071006201dc12e801f0cea047c032803d25ae192c2d3800d05da04e201ec00702ae1244096803d1eda3d7c24a805e80ab049c041807100ee00c4900825d006e4b0c014841b00aa15bc2d38273092204b40a88cd11c4e040474c40559dba15cc02a87f680ef020c018807104ba26542b782991e7900de005803680e301c403b84bb0c5e4d8401f40918122066409191ae816740b40704083810600c405940838062020c2f08070810702dc01f85d70c5a020c15b90350976043a041c4bd016e18b401f80310195007e3438031003d00fe01f800680cb3c045d3403f806200fc07985c70bce085455880b702ae4a24019403f807e0e5403284d70062020c6089233012246b2041c031022a031425e80ba807f00c45a381570c96001400380c1018a020c01f40c1800e00c43cf925f055e454c13981bb036e10c404280db0846169c2fb80b68177158401f407780620214038807702ae17a4902878d201a3bf4274811680ef00cc03284d70062021403892010176043c25e8077018e4fa49c587f6817700c494480b3842a02da03bcf09019501c60629201006201c4313861f22a501c603280710cea02b4346803100ee03d4293816305560abc3cf84a5017600c435c8675015a1a34293851f0bfa1b22040c4591dbd01de03280710cea02b4346803100ee0024348852702c60abc682906510220aaa03bc06500e202b401880b3055e1e7c92f838d040e15dc8328807016e058c1df857a80e319d401880a501b203d41ba83f907fa3044003815924be4974034d24f02ad01960148031800e019405b85470b9200c4062811500e248040bb81250bce03a406680dc80bf03742f381ae80630aac0348065000e062499480770062188431382af03ea2e9c06081f901de179c0b48f3e806301c4034805f09ae15f4018405f8312480426b93b31fde066c290852518223b341ff805e80630194034818909ba02dc608800702be0abc0fa812d006101a6038920102ee03fc040807700d2062c0888173000d04460388065026a01dc26b80b70c5a12ec3dd939d0afa30440af809302ad01a603884d702c6)) (q (ReplayFast.packedGroup 6 0x3c0cb87bb26ce0ae400d88bf0052251200dc19708ee173c31f869705a200bc27284e70e161c3438484130ee21d0c36386fd201a113422393c11fe20c0c17c86150c3210dc2f6855f20ba06a400e40198c5e00644a889a902de265a00cc00326c1002e12e800f0012071400589ed02de2b72005c1c5032e000c007800b1d2e3a7404588c71b8601140a882ab27290026009825d001e012c00d85d30012009c4bc860f0032000c81a862f15c1009e4f380270006131c01b89de804f279c31785d30066394400c89f48013006c025825d001e00240134033981e1e4a013c63d05964a6c38587090bd2179c3a1900d222a00cc01391708067071402189ee804f000c0218a108013183c8ff80bf09ba13a43069361096e000c0138033006e010c01681870c42014c00489088037012c12e800f0036252c30792110e9201842f180170a9a00f200dc00f04ba012c31e874900a20b2c94d87130bce015400d804880ab4efc937898f00b62602029c2c101da386a025c25d001e014c02582b1056e0ae49db88c126462324466846500a203b40168e208097015401b8043004e00cc26b880300ae012c02ccb470031015e15882b7168e257a025c67d0122012c6084055856200a4073405385620adc280819700a600a48d2816f12b5014e15b82b9276e01bc464403980363b72017c19700da308a006c039002e00342f485e30bce28440268023005e282c2ce89f909c6065c19985cb1d9500e62f485e70026283c2e7862d058228444e3804d004600bc9a182b114163acc285806a800b00e40024035806a0012028ce81000900960128004803f007c002404f8b8e1cf2026c04d0046004a026c0070e82003c0228f46809704542b080c4808f1374274809d004e14ea022cb5f179500ae0158004800f01e40034043808e001a01fc715000d00f603e800680731f0c00340378e56001a01ac1e5000d00ce972800680633d5c003402f8ff2001a016c487000d00ae3328006804f1a6400340258cc2001a011c5a9000d00862d58006803f19a4003401b84d6001200cc057000d005e0078ff4802b347452e4013802a0012008c9e712f22b82007c007052e0012005c1930572022a004c0ad00110016136800700221ee40038011000a16a47be8007002200142d480170d0e004c0d8800b20de41b468c803903c60c8c324800f0ef63454012807506622e02007c007002200142d48013036241bc191800f0042033c06f80d10b2e163c00c907d25d643e49c380070022003c00281a10b5231849158ea68033001c008800f000a06842d4800b037e0abc0fa80331d4d004e00380110c920a4c14781851c79004613680070036006400885a902ce3cf2008c01f0026006c00c8011001e42f4163907b02ce17ec0bd8f3d1e7e0da477687b4803f004c00d8519058e05ec6c5401b803e004c00d81eb1d9d007e00f826f00461a3c714402380360044030826f01da036c42f89ee803f006c008801303d6091c022800f141207540eb800f1e622e3c29a913d02d2098c81e825d04423ddc7bf84fd01563a6c1098f2507c6179c87d8f7a8037001c0118019805a334c00980191ee23cc45c781691eee4c640134019805a334c009813d1eee2e3c7984011802200b4009857f03d63df42d88ecf09de3cc2008c57f0026007c00d80110bf642f42018401089d004600d801f001e0064008817107fe3c1c7bc8e9b021a334a008c0070afe007c00d801905d2004c00880f90a3239cc7ba8f7b092e04a4098862127f9004600f801b003215fc0088f791c5211447bd4011802607ac12382e9001e42f4163833d030205ec175812900223ea47cd8ea5021a052a00cc0130afe07ac123800f259214640b880188037007c009857f03d6091c007845d000600c40178037006a2c441b38369045e00f426e84eb17720f6c1fd826f01b6006c71c8f971f163e9c7cf83250056021c1cb87230e5a1c5c080816502d61d9c1e9401b808a09142c08e2d1f1e3e047c680b50e460e4c075801a807b004c2bf81eb048e14f42c085ef02ce3cd201bc247006a4b22018c01f002615fc01885fb014a100c20080f724063dea018c0130afe00c200fc4cd003d00c685e85fa803f007c017c68f04dd007e009857f03d6091c007802f003e00dc7bf8e391c6600c201bc2470b0200dc7168031845e04040184037801e38cc1b08f7c803f004c2bf81eb048e003c0b8801f25920ffc7be8f0706be3ff2017c57f001e00bc01a801f006e00f47d48faf0a1a0d7c7d1403d8a0e14247d5835f1f4100de01b835f007a3dec1dd8f78807b004c5af82c704c605ec776403780263df4753817b058d00d61b091d91efa3a9c5bd8f3c805f004c2bf81eb048e003c5888f93003e4b240178369006214247c785811f4d00c696480311d3e2dec79a40318b023aa45bd8f3e805f091c0258507058e05ec74f85811d510066123804b1f26114484340138032028c00982c104da09bc60880d500720314071402d801a0b02013c15d1ee5008e2d48f7c8033003c0518018803f01846d889f48027028c00780130033392c0114013800e00640099341048e0b04006824b03b23cf42d480548027028c053800f09ee004a00cc0a3014e003c27b815500273dec1258f3a802301540ec8154801f001c00780110f7e0b045af826f001a121c0298d8a8023) (q (ReplayFast.packedGroup 4 0xd40bc4007801e006c160801908ba001409b8c75006a30ec003401b803219d4002803504e600440288e8c8033006400f80048033339c665800f064d002e0058012802b00543e84017a6c6005601580048017008400240078a3a04246d3810b1925001600380050016036c0078c3b0091002e0028007001e002ca0b8e97000a001c07d8e2480170b04749810719810016002800f000e0c9c89e80f700290016007800701b61d045ba80051876009430e800b04e500566fd80fb020e31d2008c00f0029002e018819d0013036c3e5810b1d19001e004800700220aa4101800f282e005c005903d0a1d00460078327000e005c00540078026003c00880070032006c232805880370b042488eef1fad0066008802d001e0e82008c01101ce00240e2862f00062d1c00c8c832666431c1878ac6803307143178003009e4d0a008c019001e00444df816f1459004600782b103d2004200cc197233e000c00782c10012065c007801913822d1c00d8061007e28ea00cc2b122e601840268eb2801700e46e140098026003c12e8009005a370c7b4868f1c4a041466740098006003c004800b0c5e00642e791250012004c007800b003209742e7862f0006003c00e894f0ffe40d401d8041012624c46e188cd0bc626ac00b887b007900762e7862f0006) (ReplayFast.packedGroup 3 0x260004011800480032d1c000800b001100065a380610026002c00380010006001401a800f08661194317802d168e003450680110992131c46e801713c9004600785cf26862714a0b827300220472006c013000e00040018005006a003c016911b008e30ec08e83270039000e0058b470006002657b85cf001e27bc77780408007002c002801f00062d1c317800d166a173c01d93431266039c0078015282e2b1c00c800926360b441808c1f0e15005e002801f002e005412e820e801b002c5a3800f00c205bc006809a8033003c1938a5d013e02e2003c00f00360b0400c845d000a001c072801d826e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32748 : (runProg 6 (evenMask 217) (s32748,get4 s32748 0) p32748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h31 h32 h52 h56 h63 h64 h68 h76 h84 h89 h90 h94 h96 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32748 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z5483,Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R (R Z6496 u24 24) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),Z7198,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z293,Z4623,Z293,Z293⟩,⟨Z1374,(R (R Z5676 u107 107) u117 117),Z1374,Z1374⟩,⟨(R u12 Z2260 12),(R (R Z6762 u52 52) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3195 126),Z7387,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5003 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1729,(R (R Z5784 u106 106) u117 117),Z1729,Z1729⟩,⟨Z2454,(R Z6869 u68 68),Z2454,Z2454⟩,⟨Z3591,(R (R Z7586 u24 24) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R Z5264 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨Z2632,Z7018,Z2632,Z2632⟩,⟨Z3803,(R Z7741 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4386 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5532 u106 106),Z1103,Z1103⟩,⟨Z2071,(R Z6580 u31 31),Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R Z7244 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4675,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5708 u106 106) u107 107),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2321 u61 61),(R (R Z6795 u24 24) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3323,(R Z7448 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z626,(R Z5024 u107 107),Z626,Z626⟩,⟨(R Z1764 u106 106),Z5817,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2487,Z6895,Z2487,Z2487⟩,⟨Z3649,(R (R Z7634 u24 24) u31 31),Z3649,Z3649⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5286,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1931,Z6204,Z1931,Z1931⟩,⟨Z2664,Z7062,Z2664,Z2664⟩,⟨Z3858,(R Z7759 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5559,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,(R Z6696 u52 52),Z2138,Z2138⟩,⟨(R u57 Z3032 57),(R (R Z7263 u31 31) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4923,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5728 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2360 62),(R (R (R Z6830 u24 24) u31 31) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7471,Z3425,Z3425⟩⟩,⟨⟨Z654,Z5049,Z654,Z654⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,⟨Z2506,Z6928,Z2506,Z2506⟩,⟨Z3707,(R (R Z7698 u24 24) u31 31),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z877 20),(R Z5422 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1960,Z6289,Z1960,Z1960⟩,⟨(R Z2744 u61 61),(R Z7124 u24 24),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3880,(R (R Z7780 u31 31) u52 52),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4573 u106 106) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5656,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2244,(R Z6740 u68 68),Z2244,Z2244⟩,⟨Z3107,Z7291,Z3107,Z3107⟩⟩,⟨⟨(R u90 Z483 90),Z4967,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1689 65),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2404 63),(R (R Z6847 u28 28) u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,(R (R Z7522 u28 28) u31 31),Z3510,Z3510⟩⟩,⟨⟨(R Z701 u94 94),(R Z5231 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1852,(R Z6004 u68 68),Z1852,Z1852⟩,⟨Z2585,Z6978,Z2585,Z2585⟩,⟨Z3756,(R Z7723 u24 24),Z3756,Z3756⟩⟩,⟨⟨Z958,Z5456,Z958,Z958⟩,⟨(R u7 Z1986 7),Z6404,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7154,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4099,Z7808,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,Z5489,Z1070,Z1070⟩,⟨Z2041,(R Z6512 u24 24),Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z7211,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z298,(R Z4635 u117 117),Z298,Z298⟩,⟨Z1384,Z5682,Z1384,Z1384⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6769 u28 28) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3202 126),(R Z7412 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z559 12),Z5007,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1739,(R (R Z5792 u107 107) u117 117),Z1739,Z1739⟩,⟨Z2463,(R Z6878 u68 68),Z2463,Z2463⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R Z5270 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1908,Z6112,Z1908,Z1908⟩,⟨Z2646,Z7035,Z2646,Z2646⟩,⟨Z3809,(R (R Z7746 u28 28) u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4407 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,(R Z5538 u117 117),Z1109,Z1109⟩,⟨(R Z2079 u120 120),(R Z6597 u31 31),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z7248 u28 28) u31 31),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4686,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5712 u106 106),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2336,(R (R Z6807 u24 24) u68 68),Z2336,Z2336⟩,⟨Z3335,(R Z7452 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨Z1788,Z5823,Z1788,Z1788⟩,⟨Z2491,Z6905,Z2491,Z2491⟩,⟨Z3661,(R (R Z7650 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1939,Z6224,Z1939,Z1939⟩,⟨Z2700,Z7075,Z2700,Z2700⟩,⟨Z3862,(R Z7763 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4527,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5566,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2160,(R (R Z6720 u24 24) u68 68),Z2160,Z2160⟩,⟨(R u121 Z3048 121),Z7267,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4928 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1605 u127 127),(R Z5734 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2367 62),(R (R Z6834 u24 24) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,(R Z7484 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z670,(R Z5212 u106 106),Z670,Z670⟩,⟨Z1825,(R Z5918 u31 31),Z1825,Z1825⟩,⟨(R u57 Z2515 57),Z6940,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3713,(R (R Z7704 u24 24) u31 31),Z3713,Z3713⟩⟩,⟨⟨(R u90 Z907 90),Z5429,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1965,(R Z6308 u24 24),Z1965,Z1965⟩,⟨(R u62 Z2777 62),(R Z7133 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3884,(R Z7788 u31 31),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z247,(R Z4583 u106 106),Z247,Z247⟩,⟨(R Z1256 u26 26),Z5661,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2248,(R (R Z6746 u52 52) u68 68),Z2248,Z2248⟩,⟨Z3117,Z7336,Z3117,Z3117⟩⟩,⟨⟨(R u12 Z499 12),(R Z4975 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1698 65),(R Z5763 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2413 63),(R (R Z6853 u31 31) u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3521,(R Z7535 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z5249 u107 107),Z705,Z705⟩,⟨Z1861,(R (R Z6024 u52 52) u68 68),Z1861,Z1861⟩,⟨Z2593,(R Z6985 u24 24),Z2593,Z2593⟩,⟨Z3762,(R (R Z7728 u24 24) u52 52),Z3762,Z3762⟩⟩,⟨⟨(R Z967 u84 84),(R Z5465 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z6428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7165 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z4115,(R Z7813 u52 52),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4330 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),(R Z5499 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2047 56),(R (R Z6528 u24 24) u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1390 u89 89),Z5688,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6783 u28 28) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7434 u24 24) u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5013 u106 106),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1751,(R (R Z5798 u107 107) u117 117),Z1751,Z1751⟩,⟨(R Z2477 u64 64),(R Z6882 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3618,Z7613,Z3618,Z3618⟩⟩,⟨⟨(R u12 Z771 12),(R Z5275 u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1922 u117 117),Z6176,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2655,(R Z7042 u24 24),Z2655,Z2655⟩,⟨Z3828,(R Z7750 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R Z5544 u106 106),Z1118,Z1118⟩,⟨Z2083,Z6644,Z2083,Z2083⟩,⟨Z3018,(R Z7252 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4695 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5718 u107 107),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2345,(R Z6813 u68 68),Z2345,Z2345⟩,⟨Z3373,(R Z7458 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z644,Z5036,Z644,Z644⟩,⟨Z1794,Z5830,Z1794,Z1794⟩,⟨Z2498,Z6910,Z2498,Z2498⟩,⟨Z3670,(R (R (R Z7688 u24 24) u28 28) u31 31),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),Z5298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1950,Z6244,Z1950,Z1950⟩,⟨(R (R Z2715 u84 84) u120 120),Z7088,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3868,(R Z7767 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4554 u106 106) u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u71 Z1169 71),(R Z5573 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z6726 u68 68),Z2196,Z2196⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7273,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4933 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),Z5741,(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64)⟩,⟨(R u126 Z2382 126),(R (R Z6838 u24 24) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,(R (R Z7512 u24 24) u28 28),Z3451,Z3451⟩⟩,⟨⟨Z679,Z5216,Z679,Z679⟩,⟨Z1833,(R Z5972 u68 68),Z1833,Z1833⟩,⟨(R u121 Z2542 121),Z6968,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,(R Z7708 u24 24),Z3722,Z3722⟩⟩,⟨⟨(R Z913 u84 84),Z5446,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1972,Z6324,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7142 u31 31),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3967,(R (R Z7792 u31 31) u52 52),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z270,(R Z4598 u107 107),Z270,Z270⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5666 u106 106),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u12 Z2252 12),(R (R Z6753 u24 24) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3121 u122 122),Z7342,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4993 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5769 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,(R Z6857 u68 68),Z2429,Z2429⟩,⟨Z3530,Z7557,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),Z5253,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1869 u68 68),Z6044,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2602,(R Z6993 u28 28),Z2602,Z2602⟩,⟨Z3776,(R (R Z7733 u28 28) u31 31),Z3776,Z3776⟩⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R Z5469 u106 106) u117 117),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z6456 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2839 63),Z7176,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4207,Z7827,Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4356 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u24 24),Z5526,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2058,(R (R Z6564 u28 28) u52 52),Z2058,Z2058⟩,⟨(R u57 Z2947 57),(R (R Z7238 u24 24) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4659 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5696,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2316 u61 61),(R Z6788 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7443 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,(R (R Z5017 u106 106) u117 117),Z609,Z609⟩,⟨(R Z1760 u106 106),(R Z5805 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2481,(R Z6890 u24 24),Z2481,Z2481⟩,⟨Z3641,(R Z7628 u52 52),Z3641,Z3641⟩⟩,⟨⟨Z788,(R Z5280 u107 107),Z788,Z788⟩,⟨Z1926,(R Z6192 u24 24),Z1926,Z1926⟩,⟨Z2660,Z7049,Z2660,Z2660⟩,⟨Z3832,(R Z7754 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4486,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R Z5551 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z6664,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z7256 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4714 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5723 u107 107),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2351 62),(R Z6821 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z7464,Z3384,Z3384⟩⟩,⟨⟨Z650,Z5042,Z650,Z650⟩,⟨(R Z1815 u107 107),Z5841,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2502,Z6920,Z2502,Z2502⟩,⟨Z3677,(R (R Z7693 u24 24) u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,Z6264,Z1954,Z1954⟩,⟨Z2735,Z7100,Z2735,Z2735⟩,⟨Z3876,(R (R Z7774 u31 31) u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4564 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5582 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z6735 u68 68),Z2212,Z2212⟩,⟨Z3103,Z7284,Z3103,Z3103⟩⟩,⟨⟨(R Z436 u89 89),Z4958,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u1 Z1666 1),(R (R Z5753 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z7516 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z5225 u106 106),Z689,Z689⟩,⟨Z1846,(R (R Z5992 u28 28) u68 68),Z1846,Z1846⟩,⟨Z2560,Z6974,Z2560,Z2560⟩,⟨Z3738,(R Z7715 u24 24),Z3738,Z3738⟩⟩,⟨⟨(R u20 Z926 20),(R Z5450 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1976,(R Z6368 u31 31),Z1976,Z1976⟩,⟨(R u62 Z2792 62),Z7146,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4079,Z7798,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4607 u107 107) u117 117),Z289,Z289⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5672 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2256,(R Z6757 u68 68),Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z7365 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4997,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1720,(R (R Z5775 u106 106) u117 117),Z1720,Z1720⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6864 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3559,Z7577,Z3559,Z3559⟩⟩,⟨⟨(R u71 Z736 71),(R Z5259 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,(R Z6057 u24 24),Z1879,Z1879⟩,⟨(R Z2610 u122 122),(R Z7002 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3783,(R (R Z7737 u28 28) u31 31),Z3783,Z3783⟩⟩,⟨⟨Z1038,(R (R Z5477 u107 107) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2016 71),Z6476,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7192 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4221,(R Z7844 u52 52),Z4221,Z4221⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4235,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R Z5484 u117 117),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R (R Z6500 u24 24) u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7199,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z294,Z4627,Z294,Z294⟩,⟨Z1375,(R Z5678 u107 107),Z1375,Z1375⟩,⟨(R u12 Z2261 12),(R Z6764 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3197 126),(R Z7400 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z553 12),Z5004,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1732,(R Z5789 u107 107),Z1732,Z1732⟩,⟨Z2456,(R Z6874 u68 68),Z2456,Z2456⟩,⟨Z3594,(R Z7587 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,Z6080,Z1898,Z1898⟩,⟨(R Z2635 u52 52),Z7019,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,(R Z7742 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4387 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5534,Z1105,Z1105⟩,⟨Z2074,(R Z6584 u31 31),Z2074,Z2074⟩,⟨(R u121 Z2958 121),(R Z7245 u24 24),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4677 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5709 u106 106),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2325,(R Z6798 u68 68),Z2325,Z2325⟩,⟨Z3326,(R Z7449 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z628,(R (R Z5025 u107 107) u117 117),Z628,Z628⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨Z2488,Z6896,Z2488,Z2488⟩,⟨Z3651,(R Z7639 u24 24),Z3651,Z3651⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5287,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1935,Z6208,Z1935,Z1935⟩,⟨Z2665,(R Z7071 u24 24),Z2665,Z2665⟩,⟨Z3859,(R Z7760 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4519 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5561,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R Z6701 u52 52),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z7264 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4925,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5730,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),(R (R Z6831 u24 24) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,(R Z7477 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z656,(R Z5052 u117 117),Z656,Z656⟩,⟨Z1820,(R Z5858 u117 117),Z1820,Z1820⟩,⟨Z2507,Z6931,Z2507,Z2507⟩,⟨Z3708,(R (R Z7699 u24 24) u31 31),Z3708,Z3708⟩⟩,⟨⟨(R u90 Z895 90),Z5424,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1961,Z6292,Z1961,Z1961⟩,⟨(R Z2745 u61 61),(R (R Z7126 u24 24) u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3881,(R Z7783 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4575 u106 106) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5657,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2245,(R Z6741 u68 68),Z2245,Z2245⟩,⟨Z3114,(R Z7298 u31 31),Z3114,Z3114⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4969 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1692 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2407 63),(R (R Z6848 u31 31) u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3512,(R Z7524 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z702 u94 94),Z5233,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1855,(R Z6008 u68 68),Z1855,Z1855⟩,⟨(R Z2586 u52 52),Z6979,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3758,(R (R Z7725 u24 24) u52 52),Z3758,Z3758⟩⟩,⟨⟨Z961,Z5457,Z961,Z961⟩,⟨(R u7 Z1987 7),(R Z6408 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,(R Z7156 u52 52),Z2825,Z2825⟩,⟨Z4103,Z7809,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R Z5490 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2042 56),(R Z6516 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2936 57),(R Z7213 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4636 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1387,(R Z5683 u117 117),Z1387,Z1387⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6773 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R Z7413 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5008 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1741,(R Z5794 u107 107),Z1741,Z1741⟩,⟨Z2469,(R (R Z6879 u52 52) u68 68),Z2469,Z2469⟩,⟨Z3615,(R Z7593 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z758,(R Z5271 u106 106),Z758,Z758⟩,⟨Z1919,(R Z6128 u24 24),Z1919,Z1919⟩,⟨Z2647,Z7038,Z2647,Z2647⟩,⟨Z3823,(R Z7747 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z5540,Z1112,Z1112⟩,⟨(R Z2080 u120 120),(R Z6600 u31 31),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7249 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5713 u106 106) u117 117),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2339,(R (R Z6808 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3337,(R Z7453 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z635,Z5031,Z635,Z635⟩,⟨Z1790,(R Z5824 u117 117),Z1790,Z1790⟩,⟨Z2493,(R Z6906 u24 24),Z2493,Z2493⟩,⟨Z3663,(R Z7656 u31 31),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),Z5293,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1945,Z6232,Z1945,Z1945⟩,⟨Z2706,Z7078,Z2706,Z2706⟩,⟨Z3863,(R (R Z7764 u28 28) u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4535,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5567,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,(R (R Z6721 u28 28) u68 68),Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z7268,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64),Z5736,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64)⟩,⟨(R u62 Z2368 62),(R (R Z6835 u24 24) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,(R Z7486 u52 52),Z3439,Z3439⟩⟩,⟨⟨Z675,(R Z5213 u107 107),Z675,Z675⟩,⟨Z1827,(R Z5960 u68 68),Z1827,Z1827⟩,⟨(R u57 Z2518 57),(R Z6944 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,(R Z7705 u24 24),Z3715,Z3715⟩⟩,⟨⟨(R u90 Z908 90),Z5443,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1966,(R Z6312 u28 28),Z1966,Z1966⟩,⟨(R u62 Z2780 62),(R (R Z7135 u28 28) u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3885,(R (R Z7789 u31 31) u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z267,(R Z4590 u107 107),Z267,Z267⟩,⟨(R u90 Z1328 90),(R (R Z5663 u106 106) u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u12 Z2249 12),(R Z6748 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3118 u122 122),Z7337,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z500 12),Z4977,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1700 65),(R (R Z5764 u106 106) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2418 63),(R (R (R Z6854 u31 31) u52 52) u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3524,(R Z7538 u31 31),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),Z5250,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1866 u68 68),(R Z6028 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2596,(R Z6986 u24 24),Z2596,Z2596⟩,⟨Z3763,(R Z7729 u24 24),Z3763,Z3763⟩⟩,⟨⟨(R Z968 u84 84),(R Z5466 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z6432,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7167,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z4194,Z7823,Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4334 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z5504 u117 117),Z1076,Z1076⟩,⟨(R u56 Z2050 56),(R Z6532 u24 24),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2941 57),(R Z7225 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1391 u89 89),(R Z5689 u117 117),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2295,(R (R Z6784 u31 31) u68 68),Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7435 u24 24) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5014 u106 106),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1754,(R Z5800 u107 107),Z1754,Z1754⟩,⟨(R Z2478 u64 64),(R (R Z6883 u52 52) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3619,Z7614,Z3619,Z3619⟩⟩,⟨⟨(R u32 Z774 32),(R Z5277 u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1923 u117 117),Z6180,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2657,(R Z7043 u28 28),Z2657,Z2657⟩,⟨Z3829,(R Z7751 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4475 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5545 u106 106),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z6652,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7253 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1509 62),(R Z5719 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,(R (R Z6816 u52 52) u68 68),Z2346,Z2346⟩,⟨Z3378,(R (R Z7459 u31 31) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z646,Z5037,Z646,Z646⟩,⟨Z1797,(R Z5833 u117 117),Z1797,Z1797⟩,⟨Z2499,Z6911,Z2499,Z2499⟩,⟨Z3671,(R (R Z7689 u24 24) u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z843 65),(R Z5299 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z6248,Z1951,Z1951⟩,⟨(R Z2716 u84 84),Z7090,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3873,(R (R Z7768 u28 28) u52 52),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4555 u106 106) u107 107),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1171 71),Z5575,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R (R Z6729 u52 52) u68 68),Z2198,Z2198⟩,⟨(R (R Z3094 u28 28) u64 64),Z7275,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z5743 u117 117),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨(R u126 Z2384 126),(R (R (R Z6839 u28 28) u31 31) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R (R Z7513 u24 24) u31 31),Z3452,Z3452⟩⟩,⟨⟨Z680,(R Z5218 u117 117),Z680,Z680⟩,⟨Z1836,(R Z5980 u68 68),Z1836,Z1836⟩,⟨(R u121 Z2547 121),(R Z6969 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,(R (R Z7710 u24 24) u52 52),Z3733,Z3733⟩⟩,⟨⟨Z917,Z5447,Z917,Z917⟩,⟨Z1973,Z6332,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7143 u31 31) u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z4055,(R Z7793 u31 31),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z272,(R Z4599 u107 107),Z272,Z272⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5667 u106 106),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2253,(R (R Z6754 u28 28) u68 68),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7353 u28 28) u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4994,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1706,(R (R Z5770 u106 106) u117 117),Z1706,Z1706⟩,⟨Z2431,(R Z6858 u68 68),Z2431,Z2431⟩,⟨Z3531,(R Z7562 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5254 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1870 u68 68),Z6048,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2605,(R Z6995 u28 28),Z2605,Z2605⟩,⟨Z3778,(R (R Z7734 u28 28) u31 31),Z3778,Z3778⟩⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5471 u106 106),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z6460 u31 31),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2840 63),(R Z7179 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4214 u106 106),(R Z7828 u52 52),(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4362,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u24 24),Z5527,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2061,(R Z6568 u28 28),Z2061,Z2061⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7239 u24 24) u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4660 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,(R Z5698 u117 117),Z1447,Z1447⟩,⟨(R Z2318 u61 61),(R Z6789 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z7444 u28 28) u31 31),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z615,(R Z5019 u106 106),Z615,Z615⟩,⟨Z1761,(R (R Z5807 u107 107) u117 117),Z1761,Z1761⟩,⟨Z2482,(R Z6891 u28 28),Z2482,Z2482⟩,⟨Z3644,Z7629,Z3644,Z3644⟩⟩,⟨⟨Z799,(R (R Z5281 u107 107) u117 117),Z799,Z799⟩,⟨Z1927,(R Z6196 u28 28),Z1927,Z1927⟩,⟨Z2661,(R Z7051 u52 52),Z2661,Z2661⟩,⟨Z3833,(R Z7756 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R Z5553 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z6672,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7258 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4715 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1520 62),Z5725,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),(R Z6823 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z7465,Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z5043 u117 117),Z651,Z651⟩,⟨(R Z1816 u107 107),(R Z5843 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2503,(R Z6921 u24 24),Z2503,Z2503⟩,⟨Z3689,(R (R Z7694 u24 24) u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R Z5308 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,Z6268,Z1955,Z1955⟩,⟨(R Z2740 u61 61),Z7102,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3877,(R Z7775 u31 31),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4566 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5653 u106 106),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2213,(R (R Z6737 u24 24) u68 68),Z2213,Z2213⟩,⟨Z3104,Z7287,Z3104,Z3104⟩⟩,⟨⟨Z440,Z4959,Z440,Z440⟩,⟨(R u1 Z1672 1),(R (R Z5754 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u106 106),(R (R Z6844 u28 28) u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3500,(R Z7518 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z691,(R Z5226 u107 107),Z691,Z691⟩,⟨Z1847,(R (R Z5993 u31 31) u68 68),Z1847,Z1847⟩,⟨Z2579,Z6975,Z2579,Z2579⟩,⟨Z3739,(R (R Z7716 u24 24) u52 52),Z3739,Z3739⟩⟩,⟨⟨Z943,Z5452,Z943,Z943⟩,⟨Z1977,Z6376,Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z7147,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4087 u107 107),Z7799,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨Z290,(R Z4614 u107 107),Z290,Z290⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5673 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u12 Z2257 12),(R Z6759 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u62 Z3192 62),(R Z7367 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4998 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1723,(R Z5777 u106 106),Z1723,Z1723⟩,⟨(R Z2451 u127 127),(R Z6865 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R (R Z7578 u24 24) u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z739 71),Z5260,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z6060 u24 24),Z1893,Z1893⟩,⟨(R Z2611 u122 122),(R Z7003 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3787,(R (R Z7738 u28 28) u31 31),Z3787,Z3787⟩⟩,⟨⟨Z1044,(R Z5479 u107 107),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6484,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7193 u31 31),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4223,(R Z7849 u52 52),Z4223,Z4223⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4239 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,Z5486,Z1054,Z1054⟩,⟨Z2030,(R Z6504 u24 24),Z2030,Z2030⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z7200 u52 52),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z295,Z4630,Z295,Z295⟩,⟨Z1376,Z5680,Z1376,Z1376⟩,⟨(R u12 Z2262 12),(R Z6767 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3198 126),Z7407,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z555 12),Z5005,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1734,(R Z5790 u107 107),Z1734,Z1734⟩,⟨Z2459,(R Z6875 u68 68),Z2459,Z2459⟩,⟨Z3596,(R (R Z7588 u28 28) u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5268 u106 106) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,Z6084,Z1899,Z1899⟩,⟨Z2642,Z7023,Z2642,Z2642⟩,⟨Z3806,(R Z7743 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4391,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,Z5535,Z1106,Z1106⟩,⟨(R Z2077 u120 120),(R Z6592 u31 31),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2959 121),(R (R Z7246 u24 24) u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4679 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5710 u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2332,(R Z6802 u68 68),Z2332,Z2332⟩,⟨Z3328,(R Z7450 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z629,(R Z5027 u107 107),Z629,Z629⟩,⟨Z1779,(R Z5819 u117 117),Z1779,Z1779⟩,⟨Z2489,Z6901,Z2489,Z2489⟩,⟨Z3656,(R (R Z7643 u28 28) u31 31),Z3656,Z3656⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5288 u117 117),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,⟨Z2694,(R Z7072 u28 28),Z2694,Z2694⟩,⟨Z3860,(R (R Z7761 u28 28) u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4522,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5562 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z6713 u68 68),Z2157,Z2157⟩,⟨(R u57 Z3034 57),Z7265,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨(R (R Z1603 u96 96) u127 127),Z5732,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2364 62),(R (R Z6832 u24 24) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3433,Z7480,Z3433,Z3433⟩⟩,⟨⟨Z657,Z5208,Z657,Z657⟩,⟨Z1822,(R Z5864 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2509 57),Z6934,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R (R Z7701 u24 24) u31 31),Z3710,Z3710⟩⟩,⟨⟨Z897,Z5426,Z897,Z897⟩,⟨Z1962,Z6300,Z1962,Z1962⟩,⟨Z2772,(R (R Z7128 u28 28) u31 31),Z2772,Z2772⟩,⟨Z3882,(R Z7786 u31 31),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4576 u106 106) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5658,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u12 Z2246 12),(R Z6743 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3115,(R Z7333 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z493,Z4971,Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5761 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2409 63),(R (R Z6849 u31 31) u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3515,(R Z7526 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z703 u94 94),Z5247,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1856,(R Z6016 u68 68),Z1856,Z1856⟩,⟨Z2589,(R (R Z6983 u24 24) u31 31),Z2589,Z2589⟩,⟨Z3759,(R Z7726 u24 24),Z3759,Z3759⟩⟩,⟨⟨(R Z964 u84 84),Z5459,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6416 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2826 56),Z7158,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4107 u117 117),(R Z7810 u52 52),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),Z5494,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2044 56),(R Z6524 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2937 57),(R Z7216 u24 24),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4642,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1388 u89 89),Z5685,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6780 u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7419,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u12 Z564 12),Z5010,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1744,(R Z5796 u107 107),Z1744,Z1744⟩,⟨Z2472,(R Z6880 u68 68),Z2472,Z2472⟩,⟨Z3616,(R Z7601 u31 31),Z3616,Z3616⟩⟩,⟨⟨(R u32 (R u12 Z764 12) 32),(R Z5272 u106 106),(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨(R Z1920 u117 117),(R Z6136 u31 31),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2649,Z7039,Z2649,Z2649⟩,⟨Z3826,(R Z7748 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5542 u106 106) u107 107),Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z6632,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1497 u94 94),(R Z5715 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,(R Z6810 u68 68),Z2342,Z2342⟩,⟨Z3341,(R Z7456 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z637,(R Z5032 u117 117),Z637,Z637⟩,⟨Z1791,Z5826,Z1791,Z1791⟩,⟨Z2495,(R Z6907 u28 28),Z2495,Z2495⟩,⟨Z3665,(R Z7659 u31 31),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R Z5294 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1948,Z6236,Z1948,Z1948⟩,⟨(R Z2713 u120 120),(R Z7080 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3864,(R Z7765 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5568 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2162,(R Z6723 u68 68),Z2162,Z2162⟩,⟨Z3071,Z7269,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4930,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z5738,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨Z2370,(R (R Z6836 u24 24) u68 68),Z2370,Z2370⟩,⟨Z3443,(R Z7490 u24 24),Z3443,Z3443⟩⟩,⟨⟨Z676,Z5214,Z676,Z676⟩,⟨Z1829,(R Z5964 u68 68),Z1829,Z1829⟩,⟨(R u121 Z2535 121),(R Z6957 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z7706 u24 24),Z3716,Z3716⟩⟩,⟨⟨Z909,(R Z5444 u106 106),Z909,Z909⟩,⟨Z1969,(R Z6316 u31 31),Z1969,Z1969⟩,⟨(R u62 Z2781 62),(R Z7137 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3886,(R Z7790 u31 31),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z268,(R Z4594 u107 107),Z268,Z268⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5664 u106 106),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2250,(R Z6749 u68 68),Z2250,Z2250⟩,⟨(R Z3119 u122 122),Z7338,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z503 12),Z4991,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1701 65),(R Z5766 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2420 63),(R (R Z6855 u31 31) u68 68),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3527,Z7547,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),Z5251,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1867 u68 68),Z6036,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2598,(R Z6988 u24 24),Z2598,Z2598⟩,⟨Z3764,(R Z7731 u24 24),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z973 20),(R Z5467 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1996 7),Z6448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7168 u52 52),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z4199,Z7824,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1081,(R Z5523 u107 107),Z1081,Z1081⟩,⟨Z2052,(R Z6548 u28 28),Z2052,Z2052⟩,⟨(R u57 Z2945 57),(R Z7227 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4655,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1393 u89 89),Z5691,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2297,(R Z6785 u68 68),Z2297,Z2297⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7440 u24 24),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z5015 u106 106),Z599,Z599⟩,⟨Z1757,(R Z5802 u107 107),Z1757,Z1757⟩,⟨(R Z2479 u64 64),Z6884,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z5278 u107 107),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨Z2658,(R Z7044 u31 31),Z2658,Z2658⟩,⟨Z3830,(R (R Z7752 u28 28) u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4478 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5547 u106 106) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z6656,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7254 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4703,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1510 62),(R Z5720 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,(R (R Z6818 u24 24) u68 68),Z2347,Z2347⟩,⟨Z3380,Z7461,Z3380,Z3380⟩⟩,⟨⟨Z647,(R Z5038 u117 117),Z647,Z647⟩,⟨(R Z1813 u107 107),Z5838,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2500,Z6912,Z2500,Z2500⟩,⟨Z3672,(R (R Z7690 u24 24) u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),Z5301,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,(R Z6252 u24 24),Z1952,Z1952⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7096 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3874,(R Z7769 u31 31),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4558 u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1172 71),(R Z5577 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z6731 u68 68),Z2207,Z2207⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7278,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4954,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨(R u126 Z2388 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,(R Z7514 u24 24),Z3455,Z3455⟩⟩,⟨⟨Z683,Z5223,Z683,Z683⟩,⟨(R Z1844 u52 52),(R (R Z5985 u24 24) u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2548 121),(R Z6972 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,(R Z7713 u24 24),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z919 20),Z5448,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1974,Z6348,Z1974,Z1974⟩,⟨(R u62 Z2789 62),(R Z7144 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z4063,(R Z7795 u31 31),Z4063,Z4063⟩⟩⟩,⟨⟨⟨Z287,(R Z4602 u107 107),Z287,Z287⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5668 u106 106) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2254,(R (R Z6755 u31 31) u68 68),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4995,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1712,(R Z5772 u106 106),Z1712,Z1712⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6859 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3533,Z7563,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),Z5256,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R Z2607 u122 122),(R Z6996 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3780,(R (R Z7735 u28 28) u31 31),Z3780,Z3780⟩⟩,⟨⟨Z1023,(R Z5474 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6468,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7189,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4215 u106 106),(R Z7830 u52 52),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4363,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5528 u117 117),Z1101,Z1101⟩,⟨Z2067,(R Z6572 u31 31),Z2067,Z2067⟩,⟨(R u121 Z2954 121),(R Z7241 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1455,Z5700,Z1455,Z1455⟩,⟨(R Z2319 u61 61),(R Z6790 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3319,(R Z7445 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z621,(R Z5021 u107 107),Z621,Z621⟩,⟨(R Z1762 u106 106),(R Z5809 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2485,(R Z6892 u31 31),Z2485,Z2485⟩,⟨Z3645,(R Z7632 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5283 u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1928,(R Z6197 u31 31),Z1928,Z1928⟩,⟨Z2662,Z7056,Z2662,Z2662⟩,⟨Z3835,(R (R Z7757 u28 28) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4500 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5554 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),Z6680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7261 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4716 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1590,Z5726,Z1590,Z1590⟩,⟨(R u62 Z2356 62),(R Z6828 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z7466 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨(R Z1817 u107 107),Z5845,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2504,(R Z6923 u31 31),Z2504,Z2504⟩,⟨Z3690,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z859 u89 89),Z5419,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1956,Z6269,Z1956,Z1956⟩,⟨(R Z2741 u61 61),(R Z7121 u24 24),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3878,(R Z7778 u31 31),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4570 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5654 u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2242,(R (R Z6738 u28 28) u68 68),Z2242,Z2242⟩,⟨Z3105,(R Z7288 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z453 12),Z4961,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1677 1),(R (R Z5755 u106 106) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2401,(R (R Z6845 u28 28) u68 68),Z2401,Z2401⟩,⟨Z3501,(R (R Z7520 u24 24) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z696,Z5228,Z696,Z696⟩,⟨Z1849,(R (R Z5996 u31 31) u68 68),Z1849,Z1849⟩,⟨(R Z2581 u52 52),Z6976,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3742,(R (R Z7721 u24 24) u52 52),Z3742,Z3742⟩⟩,⟨⟨Z954,(R Z5454 u106 106),Z954,Z954⟩,⟨(R u7 Z1981 7),Z6380,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z7148,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4091,Z7800,Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z291,(R Z4615 u107 107),Z291,Z291⟩,⟨Z1372,(R Z5674 u107 107),Z1372,Z1372⟩,⟨(R u12 Z2258 12),(R Z6760 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3193 62),Z7383,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z548 12),Z5000,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1724,(R (R Z5779 u106 106) u117 117),Z1724,Z1724⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6866 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,(R Z7581 u24 24),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),Z5261,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1894,(R Z6068 u31 31),Z1894,Z1894⟩,⟨(R Z2612 u122 122),(R Z7005 u31 31),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3789,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3789,Z3789⟩⟩,⟨⟨Z1046,Z5481,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6492,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7194,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4227,(R Z7851 u52 52),Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4246,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,Z5488,Z1060,Z1060⟩,⟨(R u56 Z2033 56),(R Z6508 u24 24),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2933 57),(R Z7204 u24 24),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z296,Z4631,Z296,Z296⟩,⟨Z1377,Z5681,Z1377,Z1377⟩,⟨Z2285,(R (R Z6768 u24 24) u68 68),Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R Z7409 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z557 12),Z5006,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1735,(R Z5791 u107 107),Z1735,Z1735⟩,⟨Z2461,(R (R Z6876 u52 52) u68 68),Z2461,Z2461⟩,⟨Z3613,(R Z7590 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R Z5269 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,Z6104,Z1902,Z1902⟩,⟨Z2643,Z7033,Z2643,Z2643⟩,⟨Z3808,(R Z7744 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5537,Z1108,Z1108⟩,⟨Z2078,(R (R Z6596 u31 31) u52 52),Z2078,Z2078⟩,⟨(R u121 Z2961 121),(R Z7247 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4680 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,(R Z5711 u106 106),Z1487,Z1487⟩,⟨Z2334,(R (R Z6804 u52 52) u68 68),Z2334,Z2334⟩,⟨Z3333,(R (R Z7451 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z631,Z5029,Z631,Z631⟩,⟨Z1787,Z5821,Z1787,Z1787⟩,⟨Z2490,Z6904,Z2490,Z2490⟩,⟨Z3658,(R Z7649 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z811,Z5290,Z811,Z811⟩,⟨Z1937,Z6216,Z1937,Z1937⟩,⟨Z2695,(R Z7073 u31 31),Z2695,Z2695⟩,⟨Z3861,(R Z7762 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4523,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5564,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,(R Z6715 u68 68),Z2159,Z2159⟩,⟨(R u121 Z3046 121),Z7266,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4927 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5733,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2365 62),(R (R Z6833 u24 24) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3434,Z7483,Z3434,Z3434⟩⟩,⟨⟨Z663,Z5210,Z663,Z663⟩,⟨Z1823,Z5886,Z1823,Z1823⟩,⟨(R u57 Z2512 57),(R Z6937 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,(R (R (R Z7703 u24 24) u31 31) u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u90 Z899 90),(R Z5427 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1963,Z6304,Z1963,Z1963⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7130 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3883,(R Z7787 u31 31),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4582 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5659 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z6744 u68 68),Z2247,Z2247⟩,⟨Z3116,Z7335,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z496 12),Z4972,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1695 65),(R Z5762 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2411 63),(R (R Z6852 u31 31) u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3519,(R Z7530 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z704 u94 94),(R Z5248 u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1858,(R Z6020 u68 68),Z1858,Z1858⟩,⟨Z2590,(R Z6984 u24 24),Z2590,Z2590⟩,⟨Z3760,(R Z7727 u24 24),Z3760,Z3760⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5464 u106 106) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7163,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z4114,Z7812,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),(R Z5495 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2046 56),(R (R Z6525 u24 24) u52 52),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2939 57),(R Z7217 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4643,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1389 u89 89),Z5687,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6782 u24 24) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u63 Z3228 63),Z7428,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5012 u106 106) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1750,(R Z5797 u107 107),Z1750,Z1750⟩,⟨(R Z2475 u64 64),(R (R Z6881 u52 52) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3617,(R Z7604 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5273 u106 106) u117 117),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R Z1921 u117 117),Z6172,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2652,Z7040,Z2652,Z2652⟩,⟨Z3827,(R Z7749 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R Z5543 u106 106),Z1115,Z1115⟩,⟨(R Z2082 u120 120),Z6636,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7251 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4694 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5717 u107 107),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2344,(R Z6811 u68 68),Z2344,Z2344⟩,⟨Z3372,(R Z7457 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z641,Z5034,Z641,Z641⟩,⟨Z1792,(R Z5828 u117 117),Z1792,Z1792⟩,⟨Z2497,Z6909,Z2497,Z2497⟩,⟨Z3666,Z7674,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1949,Z6240,Z1949,Z1949⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7084 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3866,(R (R Z7766 u28 28) u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4546,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1167 71),Z5570,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z6725 u68 68),Z2194,Z2194⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7270 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4932,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R Z5739 u117 117),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64)⟩,⟨(R u126 Z2377 126),(R (R (R Z6837 u24 24) u52 52) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z7511,Z3446,Z3446⟩⟩,⟨⟨Z677,Z5215,Z677,Z677⟩,⟨Z1831,(R Z5968 u68 68),Z1831,Z1831⟩,⟨(R u121 Z2541 121),Z6967,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,(R Z7707 u24 24),Z3719,Z3719⟩⟩,⟨⟨(R u90 Z910 90),(R Z5445 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1971,Z6320,Z1971,Z1971⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7141 u31 31),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3927,(R Z7791 u31 31),Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z269,(R Z4595 u107 107),Z269,Z269⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5665 u106 106),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u12 Z2251 12),(R Z6751 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3120 u122 122),Z7339,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z519,(R Z4992 u106 106),Z519,Z519⟩,⟨(R u65 Z1703 65),(R Z5768 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,(R Z6856 u68 68),Z2423,Z2423⟩,⟨Z3528,Z7548,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),Z5252,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1868 u68 68),Z6037,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2599,(R (R Z6990 u24 24) u52 52),Z2599,Z2599⟩,⟨Z3775,(R (R Z7732 u24 24) u52 52),Z3775,Z3775⟩⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5468 u106 106),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z6452 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2836 63),Z7171,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4206,(R Z7825 u52 52),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4343,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5525,Z1082,Z1082⟩,⟨Z2057,(R Z6552 u28 28),Z2057,Z2057⟩,⟨(R u57 Z2946 57),(R Z7228 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4658 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1424 90),(R Z5694 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,(R Z6786 u68 68),Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7442 u24 24) u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,(R Z5016 u106 106),Z606,Z606⟩,⟨(R Z1759 u106 106),(R (R Z5803 u107 107) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2480 u64 64),Z6886,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3635,(R Z7625 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R Z5279 u107 107),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1925,Z6188,Z1925,Z1925⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,⟨Z3831,(R Z7753 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4480 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5549 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2093 57),Z6661,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),(R (R Z7255 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4704,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5721 u107 107) u117 117),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2348,(R (R Z6819 u28 28) u68 68),Z2348,Z2348⟩,⟨Z3382,Z7463,Z3382,Z3382⟩⟩,⟨⟨Z649,Z5040,Z649,Z649⟩,⟨Z1814,(R Z5839 u117 117),Z1814,Z1814⟩,⟨Z2501,Z6916,Z2501,Z2501⟩,⟨Z3675,(R (R Z7692 u24 24) u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z5303 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R Z6260 u31 31),Z1953,Z1953⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7097 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3875,(R Z7772 u31 31),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z194,(R Z4562 u106 106),Z194,Z194⟩,⟨(R u71 Z1174 71),Z5579,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z6733 u68 68),Z2210,Z2210⟩,⟨Z3102,Z7283,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z431 65),(R Z4956 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R Z5748 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z7515 u24 24),Z3456,Z3456⟩⟩,⟨⟨Z685,Z5224,Z685,Z685⟩,⟨Z1845,(R (R Z5988 u24 24) u68 68),Z1845,Z1845⟩,⟨(R Z2556 u117 117),(R Z6973 u31 31),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3737,(R Z7714 u24 24),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z922 20),Z5449,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1975,(R Z6360 u24 24),Z1975,Z1975⟩,⟨(R u62 Z2790 62),Z7145,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4074,(R (R Z7796 u31 31) u52 52),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z288,(R Z4603 u107 107),Z288,Z288⟩,⟨Z1341,(R Z5670 u106 106),Z1341,Z1341⟩,⟨(R u12 Z2255 12),(R Z6756 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 Z3190 62),(R Z7357 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4996,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1715,(R Z5774 u106 106),Z1715,Z1715⟩,⟨(R Z2449 u107 107),(R (R Z6861 u52 52) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3534,(R Z7566 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R Z5258 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1876,Z6056,Z1876,Z1876⟩,⟨(R Z2608 u122 122),(R (R Z6999 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3782,(R (R Z7736 u28 28) u31 31),Z3782,Z3782⟩⟩,⟨⟨Z1032,(R Z5476 u107 107),Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z6472,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7191 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4218 u107 107),Z7843,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4379,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u24 24),Z5530,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2069,(R Z6576 u31 31),Z2069,Z2069⟩,⟨(R u121 Z2955 121),(R Z7243 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4667,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1464,(R Z5703 u117 117),Z1464,Z1464⟩,⟨(R Z2320 u61 61),(R (R Z6791 u52 52) u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3322,(R Z7446 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z5023 u107 107),Z625,Z625⟩,⟨(R Z1763 u106 106),(R (R Z5812 u107 107) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2486,Z6893,Z2486,Z2486⟩,⟨Z3647,(R (R Z7633 u24 24) u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z806 u76 76),Z5285,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1930,(R Z6200 u31 31),Z1930,Z1930⟩,⟨Z2663,(R Z7059 u31 31),Z2663,Z2663⟩,⟨Z3854,(R Z7758 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨Z1129,(R (R Z5555 u107 107) u117 117),Z1129,Z1129⟩,⟨(R (R Z2131 u106 106) u107 107),Z6689,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7262 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4922,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1591,Z5727,Z1591,Z1591⟩,⟨(R u62 Z2358 62),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z7470,Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z5047 u117 117),Z653,Z653⟩,⟨Z1818,(R Z5848 u117 117),Z1818,Z1818⟩,⟨Z2505,Z6926,Z2505,Z2505⟩,⟨Z3696,(R (R Z7696 u24 24) u28 28),Z3696,Z3696⟩⟩,⟨⟨Z864,(R Z5421 u106 106),Z864,Z864⟩,⟨Z1957,Z6272,Z1957,Z1957⟩,⟨(R Z2743 u61 61),(R Z7123 u24 24),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3879,(R Z7779 u31 31),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4571 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5655,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2243,(R (R Z6739 u31 31) u68 68),Z2243,Z2243⟩,⟨Z3106,(R Z7290 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z472 90),(R Z4962 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1678 1),(R (R Z5756 u106 106) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2402,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2402,Z2402⟩,⟨Z3505,(R Z7521 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u94 94),Z5230,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1850,(R Z6000 u68 68),Z1850,Z1850⟩,⟨(R Z2582 u52 52),Z6977,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3752,(R Z7722 u24 24),Z3752,Z3752⟩⟩,⟨⟨Z956,(R Z5455 u107 107),Z956,Z956⟩,⟨(R u7 Z1984 7),Z6400,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z7153,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4095,(R Z7801 u52 52),Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z292,Z4622,Z292,Z292⟩,⟨Z1373,(R Z5675 u107 107),Z1373,Z1373⟩,⟨Z2259,(R Z6761 u68 68),Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7384,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5002 u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1726,(R Z5781 u106 106),Z1726,Z1726⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6867 u52 52) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3589,(R Z7584 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),Z5262,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1895,Z6072,Z1895,Z1895⟩,⟨Z2613,(R Z7008 u31 31),Z2613,Z2613⟩,⟨Z3801,(R (R Z7740 u28 28) u31 31),Z3801,Z3801⟩⟩,⟨⟨Z1047,Z5482,Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R (R Z6493 u24 24) u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7195,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32748 ok32748)
