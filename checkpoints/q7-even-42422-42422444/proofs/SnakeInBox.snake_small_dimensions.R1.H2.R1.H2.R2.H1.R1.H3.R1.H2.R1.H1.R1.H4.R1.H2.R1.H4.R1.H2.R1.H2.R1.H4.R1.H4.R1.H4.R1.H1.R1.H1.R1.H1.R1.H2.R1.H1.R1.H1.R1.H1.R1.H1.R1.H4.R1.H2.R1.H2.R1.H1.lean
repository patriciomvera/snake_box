import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s14806 : Store4 := (node (node (node (node (node (lf 155653) (lf 102816351084699) (lf 15906480301) (lf 123159530176596)) (node (lf 10134659219) (lf 126457663258818) (lf 3252619) (lf 9150620998433449492552)) (node (lf 103364630364300) (lf 1728659) (lf 3522881) (lf 1130534358420930582)) (node (lf 102266125508770) (lf 12986944728738600517712) (lf 94568200896536) (lf 693636811892932630))) (node (node (lf 4630683653) (lf 4228341807) (lf 2023603) (lf 9150485875051465343020)) (node (lf 117108525670547) (lf 1679437) (lf 3211535) (lf 8486529211176512684116)) (node (lf 12819095703) (lf 1827027) (lf 3391845) (lf 1130507971080994852)) (node (lf 1433647) (lf 59930162520101) (lf 1277980) (lf 1433647))) (node (node (lf 112710479126669) (lf 5033730115) (lf 25233924200) (lf 7822284280641524072506)) (node (lf 13745439023113) (lf 1695823) (lf 3211553) (lf 138000520839176)) (node (lf 2885984291) (lf 6376104019) (lf 3408249) (lf 138000118513706)) (node (lf 12819226795) (lf 16040927463) (lf 9150449837458353291292) (lf 12819226795))) (node (node (lf 139277) (lf 125908377182403) (lf 2007229) (lf 8265060184905422045248)) (node (lf 3959676955) (lf 1712209) (lf 3309873) (lf 1130485979774369812)) (node (lf 10773348923200854310916) (lf 6510321749) (lf 3408255) (lf 138001460691006)) (node (lf 20669825044) (lf 7315480619) (lf 1409068) (lf 20669825044)))) (node (node (node (lf 1335443) (lf 9224218816401005428890) (lf 7449927759) (lf 1835104)) (node (lf 10403111059) (lf 57730333810761) (lf 3318163) (lf 116561923440716)) (node (lf 253979) (lf 51133264076869) (lf 3391829) (lf 1130500273828397082)) (node (lf 26941055131661) (lf 1859683) (lf 105563317338136) (lf 8781505954281794551846))) (node (node (lf 13221601413) (lf 105565935583406) (lf 1859795) (lf 112161729380396)) (node (lf 117108525670533) (lf 100344827939107644646129676) (lf 3227925) (lf 125359358771296)) (node (lf 4362330141) (lf 53332287332425) (lf 3539301) (lf 1130496976098770982)) (node (lf 7449485359) (lf 125909316706469) (lf 7379535384781250838556) (lf 7449485359))) (node (node (lf 918820095555379332) (lf 14161584323) (lf 141303956185273) (lf 7822320309438543102010)) (node (lf 48929945346057) (lf 7449731147) (lf 3162407) (lf 16845045768)) (node (lf 11476967587) (lf 6241738779) (lf 3539321) (lf 1130511270421233712)) (node (lf 16040583343) (lf 1908841) (lf 7822338307344378200092) (lf 16040583343))) (node (node (lf 5435957257) (lf 117111478853765) (lf 25636487262) (lf 116561118134336)) (node (lf 102814874558611) (lf 123709085556881) (lf 3473717) (lf 1130514567077117972)) (node (lf 1368103) (lf 6241820701) (lf 7379400274593406222360) (lf 138002265997386)) (node (lf 20804255766) (lf 1630363545496207434) (lf 109964048269376) (lf 20804255766)))) (node (node (node (lf 1089541) (lf 12953559213) (lf 16040902830) (lf 2031736)) (node (lf 1946329107) (lf 127557309112516) (lf 3383707) (lf 123158993305676)) (node (lf 2080595991) (lf 12544200349672429731908) (lf 3277145) (lf 1130514567479771162)) (node (lf 97318390292645) (lf 811075) (lf 112160387203096) (lf 8781560010671462629438))) (node (node (lf 9740205143287027277828) (lf 105015844126878) (lf 2040053) (lf 116559775957036)) (node (lf 954848893111279748) (lf 112713566560397) (lf 3277079) (lf 136354743648356)) (node (lf 6510092317) (lf 48933972287513) (lf 3285391) (lf 1130514568285077542)) (node (lf 4228243495) (lf 9003074085041039229092) (lf 8412553052910864777244) (lf 4228243495))) (node (node (lf 1216014783430770704) (lf 1613893) (lf 2056379) (lf 8265096210403906191418)) (node (lf 101715094462613) (lf 14966989007) (lf 3195179) (lf 1130485979237498892)) (node (lf 12013887651) (lf 1558297154291384394) (lf 3391869) (lf 1130534360165761072)) (node (lf 1369129474381430800) (lf 136904835916005) (lf 8412670146501176623132) (lf 1369129474381430800))) (node (node (lf 11879456909) (lf 125907840311429) (lf 17249018081) (lf 125357211287616)) (node (lf 102265185853586) (lf 1008921229322158224) (lf 3408183) (lf 1130493676490096662)) (node (lf 126455515504802) (lf 778319) (lf 8486204919017992585240) (lf 1130534362313244752)) (node (lf 136352328261784) (lf 893029) (lf 125357211287616) (lf 136352328261784)))) (node (node (node (lf 4630585349) (lf 4362592315) (lf 24831082578) (lf 9150449846254446313516)) (node (lf 5704491029) (lf 647243) (lf 3178765) (lf 136353133035596)) (node (lf 6375858207) (lf 134154714497220) (lf 3490139) (lf 1130534358689366042)) (node (lf 8707709976289488486564) (lf 15369789603) (lf 126454038577176) (lf 1071961172301512766))) (node (node (lf 42334217805837) (lf 106115691389105) (lf 2040055) (lf 126455380754476)) (node (lf 10671562903) (lf 1062963875027697860) (lf 3277083) (lf 137999044263944)) (node (lf 10625756948515482959888) (lf 66526963769369) (lf 3424627) (lf 1130500274902138922)) (node (lf 11879702695) (lf 1892455) (lf 7822284264148849655836) (lf 11879702695))) (node (node (lf 1433759) (lf 117111478853827) (lf 2056429) (lf 125356808634426)) (node (lf 1269787) (lf 16040714443) (lf 3522861) (lf 1130507969470382092)) (node (lf 3020202019) (lf 794717) (lf 3506557) (lf 138004682702958)) (node (lf 12550824083) (lf 128108541542600) (lf 136349911810076) (lf 12550824083))) (node (node (lf 1543675923) (lf 1695945) (lf 3162371) (lf 8265096218100487585864)) (node (lf 10478164980977407000588) (lf 1745107) (lf 3391803) (lf 1130507970141470742)) (node (lf 102816082665643) (lf 53332690018385) (lf 7379472332187444281368) (lf 81369766199304)) (node (lf 172627486793770) (lf 7315693613) (lf 1638472) (lf 172627486793770))))) (node (node (node (node (lf 1161964990027153412) (lf 9224227824150620029098) (lf 130307430383788) (lf 1736788)) (node (lf 10403094675) (lf 1646665) (lf 3260675) (lf 136352864600136)) (node (lf 846763051944411276) (lf 1744981) (lf 3547567) (lf 1130493676758532122)) (node (lf 102266259726498) (lf 15101313232) (lf 7527109335172172431384) (lf 747682206444732442))) (node (node (lf 4630814725) (lf 516155) (lf 2056419) (lf 7822338316140471222316)) (node (lf 86321931657349) (lf 44535388921869) (lf 3244303) (lf 125358553464916)) (node (lf 14966579351) (lf 1728663) (lf 3424613) (lf 1130514568150859812)) (node (lf 3288719403) (lf 13134568226422340206660) (lf 7084324429206577840156) (lf 3288719403))) (node (node (lf 112710479093893) (lf 5570601027) (lf 25233924184) (lf 8412580091001303466042)) (node (lf 48929945346069) (lf 5436465227) (lf 3244321) (lf 138001460477960)) (node (lf 2886000675) (lf 6376104011) (lf 3424633) (lf 1130525563669954602)) (node (lf 16040452267) (lf 15638257831) (lf 7527172387765978988572) (lf 16040452267))) (node (node (lf 5435957261) (lf 117111747322053) (lf 1941693) (lf 112163071557696)) (node (lf 3959644179) (lf 53331750412361) (lf 3375413) (lf 1130494775867523092)) (node (lf 125905692565667) (lf 6510321741) (lf 3441023) (lf 1130525565012131902)) (node (lf 20669825044) (lf 7449894987) (lf 136350985551916) (lf 20669825044)))) (node (node (node (lf 1597587) (lf 12953559227) (lf 909391) (lf 136354475212896)) (node (lf 12013756563) (lf 48933703852041) (lf 3449251) (lf 9150539935839179931724)) (node (lf 253975) (lf 51133264076821) (lf 3424597) (lf 138001058578458)) (node (lf 59926672416811) (lf 6913040483) (lf 7527172385566955733016) (lf 855785095679164458))) (node (node (lf 11074183301) (lf 105565935583390) (lf 1859763) (lf 9150503889449974857772)) (node (lf 702645114753925252) (lf 100344827939109294114897932) (lf 3277077) (lf 126458870415456)) (node (lf 6510092319) (lf 66526963769429) (lf 3359083) (lf 1130500274633703462)) (node (lf 3154468903) (lf 130307766132933) (lf 7527109337371195686940) (lf 3154468903))) (node (node (lf 918828891648401540) (lf 15235326147) (lf 1153058410315284712) (lf 8265042167208377647162)) (node (lf 1677893641) (lf 7449862223) (lf 3227943) (lf 138003608223752)) (node (lf 12013838499) (lf 6376022091) (lf 3187075) (lf 1130514568956166192)) (node (lf 1450033) (lf 66527500755045) (lf 8265060165114212745244) (lf 1450033))) (node (node (lf 401425) (lf 125907571875973) (lf 25636487230) (lf 8412724209487914467392)) (node (lf 86871888846994) (lf 8265082710607389065360) (lf 3506485) (lf 137998642118676)) (node (lf 1324114368627269666) (lf 6241755165) (lf 7822122132363240767512) (lf 1130525565817438282)) (node (lf 136902151184537) (lf 1630363545496207402) (lf 112163071557696) (lf 136902151184537)))) (node (node (node (lf 872488965) (lf 12953559197) (lf 16040706222) (lf 7527109346167288709164)) (node (lf 5704425491) (lf 1663051) (lf 3178761) (lf 9150593979034708475980)) (node (lf 4228112411) (lf 12544200349672429731860) (lf 3359067) (lf 1130517866014703642)) (node (lf 97318390292621) (lf 811043) (lf 8412670144302153367576) (lf 936853182003937342))) (node (node (lf 1188989885118226436) (lf 1581121) (lf 2007269) (lf 8486511174787770613804)) (node (lf 1237015) (lf 130306155323589) (lf 3293463) (lf 137998104625160)) (node (lf 6510092313) (lf 66526426865689) (lf 3482023) (lf 137999850078246)) (node (lf 7449468967) (lf 9003056068993060733092) (lf 102265050841116) (lf 7449468967))) (node (node (lf 1302673) (lf 46734412161093) (lf 893021) (lf 116560715481146)) (node (lf 10268885140) (lf 16040730831) (lf 3244331) (lf 1130488178260787212)) (node (lf 15235113123) (lf 1558297154291384346) (lf 3416479) (lf 138001461477438)) (node (lf 864788446912544912) (lf 128108608659657) (lf 116558702215196) (lf 864788446912544912))) (node (node (lf 14026940557) (lf 125908377182341) (lf 17249018049) (lf 136352327729216)) (node (lf 1286173) (lf 1728595) (lf 3424567) (lf 1130494776001740822)) (node (lf 1400875) (lf 15101321375) (lf 9150287705672744402968) (lf 138004682096728)) (node (lf 16644513944) (lf 893005) (lf 126456722931776) (lf 16644513944)))) (node (node (node (lf 1409392645) (lf 4362592315) (lf 2056439) (lf 7822320301741961707564)) (node (lf 83418980732527781374738436) (lf 113263389532354) (lf 3195149) (lf 8412724220483030745172)) (node (lf 10671579287) (lf 134154714497172) (lf 3318163) (lf 1130494776941264932)) (node (lf 8707709976289488486540) (lf 15504007363) (lf 105563585773596) (lf 8781650082664010203198))) (node (node (lf 9887652997286160605188) (lf 1153027620231151800) (lf 2023655) (lf 136350985551916)) (node (lf 86871620378770) (lf 1062963875027697804) (lf 3440925) (lf 137999715434504)) (node (lf 10625756967207314849808) (lf 66526426767385) (lf 3539315) (lf 138001058709546)) (node (lf 12819243183) (lf 61029942616103) (lf 8265006121918684200988) (lf 12819243183))) (node (node (lf 1695903) (lf 125907571876035) (lf 2056381) (lf 136351925076026)) (node (lf 32437539397651) (lf 1827023) (lf 3178801) (lf 1130514566540247052)) (node (lf 6778298403) (lf 761941) (lf 3539325) (lf 1130511271360757822)) (node (lf 102266595197074) (lf 136355080093896) (lf 116559775957036) (lf 102266595197074))) (node (node (lf 1812111379) (lf 1892553) (lf 3187075) (lf 8412670170690432434248)) (node (lf 86322065875085) (lf 14295916739) (lf 3522875) (lf 1130514567211335702)) (node (lf 102815948431523) (lf 6510338137) (lf 7822194189957278826520) (lf 82469277843464)) (node (lf 172627486793754) (lf 7315497005) (lf 116561923440716) (lf 172627486793754))))) (node (node (node (node (lf 1204357) (lf 9224227824150620029082) (lf 1957999) (lf 125359358771296)) (node (lf 12013707411) (lf 57730333745221) (lf 3285391) (lf 8265096220299510841420)) (node (lf 103364630315148) (lf 48933972369429) (lf 3457357) (lf 1130494776270176282)) (node (lf 1417261) (lf 17181712606) (lf 102264782405656) (lf 855768597501820954))) (node (node (lf 10000375941) (lf 106115691405487) (lf 2056403) (lf 8265060173910305767468)) (node (lf 117108525703317) (lf 100344827939109294114947140) (lf 3260687) (lf 126458065109076)) (node (lf 14966841503) (lf 1826967) (lf 3457381) (lf 1130525563267301412)) (node (lf 3288719399) (lf 13134568226422340206628) (lf 7527046286976412385308) (lf 3288719399))) (node (node (lf 112711552966797) (lf 1614019) (lf 206716307046488) (lf 105565599039546)) (node (lf 1677910025) (lf 7449747535) (lf 3277089) (lf 138002265882632)) (node (lf 6644097059) (lf 6241804363) (lf 3449251) (lf 1130534359763107882)) (node (lf 12819226791) (lf 16040911015) (lf 7822320292945868685340) (lf 12819226791))) (node (node (lf 139273) (lf 125907840344261) (lf 1153058959936815292) (lf 8265096213702441074752)) (node (lf 10404224882845128286226) (lf 123709085573325) (lf 3391797) (lf 1130496974890811412)) (node (lf 125905692565637) (lf 6510321693) (lf 3506559) (lf 1130534361105285182)) (node (lf 4228177943) (lf 7449698347) (lf 105565599039546) (lf 4228177943)))) (node (node (node (lf 1597603) (lf 12685107373) (lf 909359) (lf 1867876)) (node (lf 14161240211) (lf 14027399365) (lf 3514795) (lf 8412724216084984234060)) (node (lf 516127) (lf 48933972254741) (lf 3490133) (lf 1130507970409906202)) (node (lf 59926672416805) (lf 827491) (lf 8412616101106624823320) (lf 8781505956480817807402))) (node (node (lf 13221666949) (lf 864796144299262110) (lf 1728691) (lf 8265096202707324796972)) (node (lf 954848893111279762) (lf 114912724082885) (lf 3162391) (lf 9150621011627589025888)) (node (lf 6509797401) (lf 53332287332377) (lf 3391851) (lf 138001058676774)) (node (lf 4228243499) (lf 128108474179749) (lf 7822257242551085383708) (lf 4228243499))) (node (node (lf 918828892453707908) (lf 1663171) (lf 1153058410315284664) (lf 109963645616186)) (node (lf 5972893717) (lf 14027448523) (lf 3309863) (lf 138004279394312)) (node (lf 15235063971) (lf 6375956507) (lf 3219847) (lf 1130517867491098672)) (node (lf 11215908654132681342992) (lf 66527500755017) (lf 112160655638556) (lf 11215908654132681342992))) (node (node (lf 663569) (lf 125908377247941) (lf 25636356158) (lf 123158187999296)) (node (lf 102265185861787) (lf 941365585509941392) (lf 3522869) (lf 1130534358286712852)) (node (lf 11678310562) (lf 1826911) (lf 8264843990133075312664) (lf 1130534361910591562)) (node (lf 12886417560) (lf 1630362445313294378) (lf 116561118134336) (lf 12886417560)))) (node (node (node (lf 1409359877) (lf 12684992669) (lf 131407076245678) (lf 7822284272944942678060)) (node (lf 1946361877) (lf 5167996995) (lf 3211529) (lf 125358016593996)) (node (lf 6375596059) (lf 12544200348022960848916) (lf 3391835) (lf 137999044771866)) (node (lf 95119232770189) (lf 15504023779) (lf 116558433779736) (lf 8191291221909447508030))) (node (node (lf 1188989885655154697) (lf 4362592305) (lf 2007253) (lf 123156845821996)) (node (lf 1252017190694215698) (lf 114912724033677) (lf 3195163) (lf 137998641561608)) (node (lf 6510092305) (lf 66526963769417) (lf 3359091) (lf 1130525563401519142)) (node (lf 7449600047) (lf 9003074083391570215076) (lf 7379562406379015110684) (lf 7449600047))) (node (node (lf 1433745) (lf 55531042054213) (lf 25502253148) (lf 123157785346106)) (node (lf 101165338640532) (lf 1695947) (lf 3309867) (lf 1130494775330652172)) (node (lf 8338730055520019054755) (lf 1558297154291318810) (lf 3441021) (lf 138002266783818)) (node (lf 105564995960976) (lf 136904835915977) (lf 123155772080156) (lf 105564995960976))) (node (node (lf 14027202705) (lf 8412634141899923931268) (lf 17248821441) (lf 7822338331533634011208)) (node (lf 1946378261) (lf 696403) (lf 3522871) (lf 1130496975025029142)) (node (lf 3959791659) (lf 123160269275294) (lf 1245208) (lf 1130534363252768862)) (node (lf 1531963) (lf 892973) (lf 1572928) (lf 1531963)))) (node (node (node (lf 2483134469) (lf 4362592303) (lf 2023651) (lf 8265042159511796252716)) (node (lf 86321931657363) (lf 13826097355) (lf 3260685) (lf 123159530176596)) (node (lf 12819095707) (lf 1098995421161226388) (lf 3490145) (lf 1130496975964553252)) (node (lf 8707709974640019669132) (lf 15504007331) (lf 112160655638556) (lf 8707709974640019669132))) (node (node (lf 9887797112474236461060) (lf 1153027620231151792) (lf 2039929) (lf 7379562422871689527354)) (node (lf 1253401) (lf 1062962225558880396) (lf 3490077) (lf 137999849668616)) (node (lf 1335331) (lf 12691792317210304249880) (lf 3252619) (lf 1130507971483648042)) (node (lf 16040468655) (lf 61029808365607) (lf 8412580074508629049372) (lf 16040468655))) (node (node (lf 1695919) (lf 117111747289283) (lf 2105581) (lf 109964048269376)) (node (lf 1946378259) (lf 1958095) (lf 3244337) (lf 1130525561656688652)) (node (lf 3020201989) (lf 761933) (lf 3359103) (lf 1130514569895690302)) (node (lf 2523172) (lf 7315677259) (lf 123156845821996) (lf 2523172))) (node (node (lf 5570207763) (lf 1892547) (lf 3195139) (lf 123158724870216)) (node (lf 86321998758028) (lf 14295916691) (lf 3408193) (lf 137998776336406)) (node (lf 95669055742114) (lf 6510338129) (lf 8264916047727113371672) (lf 104465953177608)) (node (lf 172627285327898) (lf 15906676941) (lf 1671244) (lf 172627285327898))))) (node (node (node (node (lf 1597573) (lf 9224227824150619963546) (lf 909415) (lf 126458870415456)) (node (lf 14161191059) (lf 48933166948361) (lf 3293443) (lf 8412670172889455689804)) (node (lf 1302559) (lf 51132995625029) (lf 3490125) (lf 1130496975293464602)) (node (lf 26941055131685) (lf 17181712592) (lf 7822284261949826400280) (lf 8781505953182282924068))) (node (node (lf 11074117765) (lf 106115691405471) (lf 2056371) (lf 8412634126500250615852)) (node (lf 117108257235077) (lf 100344827939109294114947084) (lf 3293455) (lf 136353669906516)) (node (lf 999903581552459926) (lf 135254830104726) (lf 3506533) (lf 1130534359360454692)) (node (lf 4228259887) (lf 13134568224772871192612) (lf 7084387479601361141788) (lf 4228259887))) (node (node (lf 774704907479523460) (lf 13624713411) (lf 141303956300009) (lf 9150449853951027707962)) (node (lf 5972893719) (lf 6375989323) (lf 3260709) (lf 138002668584968)) (node (lf 11208532131) (lf 6241804315) (lf 3506553) (lf 1130507971886301232)) (node (lf 16040452263) (lf 9076870068535266394278) (lf 109961632350236) (lf 16040452263))) (node (node (lf 3288473609) (lf 125908377215173) (lf 7449862207) (lf 8412670166292385923136)) (node (lf 102815008792731) (lf 123709085556937) (lf 3424565) (lf 1130507970007253012)) (node (lf 94569074278532) (lf 6241820749) (lf 3539327) (lf 1130534361507938372)) (node (lf 20804255782) (lf 6644391979) (lf 1523770) (lf 20804255782)))) (node (node (node (lf 106663500726404) (lf 12685107357) (lf 16040902862) (lf 1884262)) (node (lf 1220629) (lf 15638012101) (lf 3547567) (lf 8486511192379956658252)) (node (lf 778271) (lf 51132995510293) (lf 3539285) (lf 1130511268944838682)) (node (lf 11068532857727317475340) (lf 843875) (lf 7822338305145354944536) (lf 111063023157322))) (node (node (lf 1188963496839159812) (lf 105565935485086) (lf 9224480056518695862450) (lf 8412670155297269645356)) (node (lf 954846693886673028) (lf 114912724082829) (lf 3227927) (lf 136354475212896)) (node (lf 4362313745) (lf 66526426865737) (lf 3457387) (lf 1130507971215212582)) (node (lf 7449468971) (lf 9003074085041039229124) (lf 8264979100320919928860) (lf 7449468971))) (node (node (lf 647215) (lf 15235375299) (lf 1121531563521933496) (lf 9150485882748046737466)) (node (lf 5972893705) (lf 1712335) (lf 3162411) (lf 138004682096648)) (node (lf 11476983971) (lf 5570650139) (lf 3375485) (lf 1130525564072607792)) (node (lf 1369121227842879504) (lf 66527500738633) (lf 8265096193911231774748) (lf 1369121227842879504))) (node (node (lf 5436219409) (lf 117111747289221) (lf 210014103650366) (lf 8486529200181396406336)) (node (lf 102265051635858) (lf 1008921229322190992) (lf 3359031) (lf 1130488178931875862)) (node (lf 15436406946) (lf 794719) (lf 8412417942723020161048) (lf 1130525566220091472)) (node (lf 16644571321) (lf 1941613) (lf 123158187999296) (lf 16644571321)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 811091) (lf 105564659515436)) (node (lf 5704458261) (lf 630859) (lf 3227913) (lf 126457528238156)) (node (lf 4228112407) (lf 12544200349672429617172) (lf 3440987) (lf 1130525562596212762)) (node (lf 97318390243469) (lf 15369789635) (lf 125354526933016) (lf 999903577189843006))) (node (node (lf 1155085) (lf 175926223028272) (lf 16712130791) (lf 125355869110316)) (node (lf 10268893331) (lf 130306155323533) (lf 3244315) (lf 137998775795720)) (node (lf 10625612833327407104016) (lf 53332287234073) (lf 3391859) (lf 1130534359494672422)) (node (lf 11879702699) (lf 9003074085041038983332) (lf 7527136358968959959068) (lf 11879702699))) (node (node (lf 1695889) (lf 55531042086981) (lf 2105595) (lf 9150593969139103825978)) (node (lf 12349284502) (lf 14966972619) (lf 3457325) (lf 1130500272888872972)) (node (lf 1351717) (lf 1558296054108602394) (lf 3473789) (lf 138003608961118)) (node (lf 12550824099) (lf 136904835899593) (lf 125354795368476) (lf 12550824099))) (node (node (lf 1204243) (lf 1646787) (lf 141303889002688) (lf 8265060189303468556360)) (node (lf 1946378253) (lf 679955) (lf 3359035) (lf 1130500273559961622)) (node (lf 10994520702001000833058) (lf 1843297) (lf 7084324427007554584600) (lf 675621309442588680)) (node (lf 34638576050203) (lf 7315693645) (lf 116561655005256) (lf 34638576050203)))) (node (node (node (lf 2483200005) (lf 532543) (lf 2023635) (lf 109962706092076)) (node (lf 117108257235091) (lf 13826089154) (lf 3162383) (lf 9150593983432754987092)) (node (lf 14966579355) (lf 134154714382484) (lf 3514795) (lf 138001058660388)) (node (lf 8707709976289488437388) (lf 1876069) (lf 116558702215196) (lf 8707709976289488437388))) (node (node (lf 9887797121270329483268) (lf 1153027620096901296) (lf 206716307046488) (lf 7527136375461634375738)) (node (lf 1677910037) (lf 1062963875027648652) (lf 3178785) (lf 138000118136840)) (node (lf 2617548835) (lf 12691900407449987383320) (lf 3375481) (lf 1130514568553513002)) (node (lf 11745452199) (lf 15638257891) (lf 105563585773596) (lf 11745452199))) (node (node (lf 113261375897744) (lf 125907840311491) (lf 2105533) (lf 7822338327135587500096)) (node (lf 3959660571) (lf 16040845519) (lf 3260721) (lf 1130534357749841932)) (node (lf 6778363941) (lf 761885) (lf 3383707) (lf 1130517868430622782)) (node (lf 2523156) (lf 7315677227) (lf 126455380754476) (lf 2523156))) (node (node (lf 1812127763) (lf 1892559) (lf 3227907) (lf 9150593976835685220424)) (node (lf 103364630364308) (lf 1728707) (lf 3440961) (lf 1130525562327777302)) (node (lf 102266259734699) (lf 6510288977) (lf 8486276976612030644248) (lf 675621313871790100)) (node (lf 105015911211163) (lf 15906676909) (lf 136353133035596) (lf 105015911211163))))))
set_option maxRecDepth 524288 in
private def p14806 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x47c37f846710bf104c380448d85ea0ccc1ad848c90bb205c26945158aa614522a1c5450a85216e38688050df114262a9850890b302fc0ef4857878e215616e841290a70ee4207485185aa1d72427c75d05921d92426c451030205fc00480590fc91ece3d98454900b046c40240fb88a203ea425c4510026005436c86e701f7020c07d80ee9093088c0fd4847839221161698412903f207c383484385ea1e9a3ddc7bb0d71210616f8412899313240e584e0907f068c0d28728905f0b1c417483d8392104a41dc0831025132626481cb107612023fac0530fe91326264883b83921fba41cc12101751d9e08586fa89931d9c02a81a502d2200c41a83e5099120de08581090ddd20d6083810902161c1c40286f48993036c1dc82d509911d9e02a81a508a208a4119806b0ecd20ce16a873e88f706a4028849f08f6136c22882290466074201ec013007920b629e8496903f0f94388448180aa06a40308451106201ac2408121100a1c141148231046601740e081090e5220b405d80bd01a21b8c07a881e905b002c14f83e50e611206030806b0de6042c03086f300aa20c40d4805109461204257882d018e1cca416c82d016920c6164882f85aa1cc2416c07700fe20b227bc55f09ed20b64098704905707743efc7df0881209e00a802e8ff71fec0e747a7883211543d38534892312442364801804e011a264c7310d8a200403384c8904b127c2a58498901b0b34406480f8912073a400c14302d51fe600481828fef07040c147eb85aa1c423b8c1750bcd1d9e20587fc8dbf0d343a14061838a1f9c03044e188b6115c228823f0451122624484e08bbf005c03280c5005e133e02887f90925018603081c502d912e629884b8855f0f9437d406180c2015206dc4070bbd01860048813001a07140308451045208c4119805b020e049414f80db07ca06bc3a587230ed6061c03582cb0ff9036e3838743069a1cfa030c451099d015622d845908a2015403080db038a0abc0cc84cf829e060a11cc451047208a206dc80101b511e60e0823081b7036c3a882af88a2203c11440db80c21cdc02a818508b611640e58199055e01ac06d42af83821fac16087f300be04943ba40db834a1144157406180c201540c28451032a065c3a287510346036c08381250eea1fcc03582af8ffa08b6119822881b7114406d81c50461036e0308055032e1d443678067032a1d1439b8143045a03cc0e98719004e1fac02481a3030a11444008229046607343fb84db0ee211ec15a82af08f2133c3b3876d02ee006412080db000508b611686ce890b11ec25680b4845b018402a81950e8a065c3a881a308a208a4119848480c31b7c02a875900c206ec4128745104e08b40928121023a1dd4380871910560314367482b8fe620044108051035605b439b422d80aa1d640dd84510459209e02a875903761144413822d901e08b2413c00910261c6400688269053153425a482580aa1d640dd84510306002400688130e322094116882780b6049414f8775069a1db2412c055101e1d6622d845908a2066c0cf81c10292060a02ac0550eb1208e25f8138904301fc40c481f826e01443fc84be83a71144076405588a2015440f8751047208b402981d2903f200c3a280550d9e01ac40081a3102a0494090811d0eea1c0438c87f3103b031403f881b80a220662518817890212bc05a481588a208c2409c11d0fc901562f088030e8a114402a8059034206ec3a8818703121c9c36f8027008e03cc11482330d9e121624280bd0196031437687011023020405d448580d6200409b84c5090a137c0e8480f84721d62401c45110052036157829c90170d343f848098ac214b62a9852c900f13340288489094d201622887fe900707040bf4801820e1144084810b0e321c043ffc08901e11ff60e687fb80a2136c3fcc54b093d1fde03781cd09b611ec24f805105861fc23fac025008d1fce16387f185aa1db23f7c4510462049409087be8fdb1f9c39347bf884a1efa3f5c45100a6015411847e9838a1f9e0a3816c8abb11ac248c55d0922153e2a784548fcb1144078422b884a106c14082db064d08a61158059045113d621a82630631123e24784f48fc710d422647d584261f523f0c43107aa112a246c3130a1a110c24685468fb31f6427b47df8a8213962a984e4829b053400744ef8abe13ba3eec43505f2029418d47db8aba157c27147c783be139e22a87c709cd14e629c84188a17151428545138abe144a3ecc55f0a7d122e24584f303d11f5e2a284e68fab010408047d3843e079a0a5c14b029208223e8c205041205240bec1c102f91f3e04280aa85ab0b54126829e8f9b1a5434c83cb0d2d13260e784c90a96136a104c4510411015e029805706e9113e21c844e8f97084423247c988aa148c3e3c5450aa905360a5814d085d1f1636582d785ae0a7a3e1c4390895196e31d820d0cb51f0620e8429064d186630c820d0c8d0a6e16a829a8f7f106c19347bd85a20bc402983748f771b141a686ca8f730c9c21d87b7859e0a3412282808f6b115411b85510aa613f23d9c5550f63122c27381dc8f5f0ce422147ad842a11923d5c21308c91ea61ae829707e60d4422a85130f4f157c2a747a58a8214862a985208f470d7414b83568f430d641a9479f8abe157217ec2fb05fa003a3cec21903f1) (ReplayFast.packedGroup 6 0x200424a873900b6016416a874b09f2125e1f28750892b115c22d800100b601642098061047a20042288495092e19140ba82230e79125e4008451046a1dc439e44958002200402d805908260184145845708b608f400a8107092a11443fe8645081621e43b24495846a1d9424a82c910a1125608387fa89031d8c09186f8882b127c028428b878a069c39e400180b60164209800084730b1c3f540018516048400081cd839a06cc0da872e839b1cdc0d88764800300040e68775002a202c38c41cd80ca00040e6873504721d0c0b6c3e502d908e6083805b00b211440c1800d027a052414f87250ed6005c164823883a306140e741cd851604840e682cb002a041c20a87050e1a1c2411a81d0839b0b2c0328015082a1c140e68015020e016c02c8451030621dc006813d0da6004c11cc051050e127c1dc854b092608e220ac28b02420b542338409869a1d72145c0010f7d0a1e403816a8003000409181250df2087c00081230de6120409286f903620194083805b00b20a2c0b583b90812105437b870105aa1bec1648051093e152c24c8287090b0f9437a4409820e0bac380840903a1120602c8451027a050c0c186f48517048c00080650de6049437c81b1020e133428d84a700a2016c02c840b10bd0a1e00a81230dde019402c845102fe21dc0c284950da107460d9806700a2127c2a584db03a108e61408283006500d62a98537083100c60c28176800300d40188001050e08e43964287806200d4000805b00b21cac2708413090100060628065050e130c29e8497095e00bc0628107000202d2143c287024a03140328107027604dc079828b095a152c24984db005e0044009801909361d3c1be8484893706940e8448580a61b5c3a487e70e990a2e0838065018a04ec092801505161c5438b428b820e01fc05a4287824a03140328015020e08e4385875700fe0a1c38f828b04410a1e00a870b018a019408381910e7620840d58051058e0b543aa4221802e00ba0e6c2d5103d00c600a8035018a0194083805900621c14397807f050e1b5411080f301ea1b8c3fa8185039a1ca40d681f7090a065c38d814110ba05da242c72f0e5206b40c281070e560bac39b88310ff90bae02d8059082507360c28877032a1cac38d81a7002e0734017882d09b9088614386d5002a1c1401a80c500ca041c02c8451026e011c262822103ee14c439484df02fe21dc0c281cd0e550a1e00a8705006a0314032810700b2114407b8137008e13140fb85310e5212740bf8185002600ea023c07f093500c600a80c500ca041c0f2870d00fe00c401ec0f310c900c60f280650166041c029803d050e1d7c01880110026005c00c86d90e421d6c0238049032e0614158887b0eba069416187fc806b031403280b3020e014c2288233045213040f285df007a0a1c3af80310022004c00b80190db21c843ad8049032e0ac443d875d034a0b0c267803480630054386807f018a01940838030850f00f400a870d00fe03140328107050e00c6018828b890a124a143c0530022004c00c86d90fce1d6a01ec28305161d7c01e875b050e1d82145c28b0ec100f600a870d00fe0314032810700b6014c05a84ad0a96126425f87ed02720ddc17582a1056a00f436c47ed80a603d407b86e70db200943f3c2b50091177e00a845104520794386807f018a019408380f30bbe218c09c45df88b60054080845104520794386807f018a041c05a84ad0a96124c2ef876105060ddc02d805306fe1d7c14382eb056a1d6a2efc0c500ca00d2260c23308a208a410f872e8937039440b84b6892b004c07b803a878b06b40d18746843b06b40d784f90ec900564418495023e047408380150e6a1d8c4008743035a0f1439285df01f703ec0b6c2d50ed503ee02d8059059213e43ba40159106125408e810700b211440b680650e5e0314417801501f61ca44268183030a002407780f3043a153424d803b0daa21dc3958235034e1ff210ec4a10982014410e813681f7125402d805905aa1cc41f284130e6d005600980150daa03ec371416d80b601640b682cb08261fca0b8c1b50e8905b602c817102da1f9c38ec2d50e4505b60b8880111060474083805b00b205b4006829f0eba221439f41719002220c08e810702e20f9439e81b5078a177c38e43c580b21f9a0b8c88702e20f1402c87ec82e3016c02c8171082a051c39348879002220c08e810700b6016427c87650e8a22160d685de9107125440286f310021bd416a86fb07ca1c04440c05b00b213e2425c2cb0fe5125624a884a90fb0f94428486180a601640ea484b900a047437c805910c1125608e805908a207944258065018a00bc24984950a96153424f849b10fa06940d587470e7a213443b8183030a1b64004803b01e603ba43fc079016921f608e8065023e1d8c0838051058e214243dc74703ca1bda26ac51b09a921e643c8718832305240c8487983ee1d1241cc081107121de228819302fd21d60de841290e720940284027804e0654438c14902cd21be2508050832311440c8818090db1f940418104900311440a744f9878a10520dfc55309f1065e03881971001053e0a781bf03052186402886090d706e40b648698882219e22a85410aa61542432c13710c7205c26146fd8dfa031c06786b68dfb1bf406286c88e2b0dec38a486180b6)) (q (ReplayFast.packedGroup 6 0x5c09d805d023220040bf84510002044a0bfc01300021c4c38c81a1103d04ee009801700ba0464000845102760b3c38940178232004c000845105b603dc0bf880102e2044c00b417f80260b6c07b8119039a01740008451002e04ee40280f10012060c16a8137007601a61f2816c80771c040f28736802f01a4160805d0026114438c82d5103e1c440c8803b02fe1c0c369818500a2005c1518825007d049e08b8701090a1bea08cc1bd10a901c60e980f1010601c402f411381e20024435407180e20412088c01300021144386873d0ff203c207bc11702321bfc402871681930724093406183ca1bea027c2dd0361004e032801280670b4402f4013802603dc0278033038a21040304033809e03dc40081b500661d1c16a81b10516213c064404f81ee000422881b9046206d407b81b9082600040898033109e013a07bc013000206d41ba837701b211440e38405022208ac0c082d5064a20dc37e829501ee01fc26084ad0452152c11984bf02750a5602884a30a7a12bc23d86f700fe1302115c111043b000422881bb046104460e384050066044416a884e838f06d40198197107a00cc0da88750e8e0b5400a883f0eba0a64064404f809e0322088c1cd0193004c01983250df21d8403f81110192206a0dac2db002506b6203860e830306a40d9872a80670194019416b8372017a019c2d50065044e14f8247053a11640dc81a1043a017a019c1130026000401982c106ea0ddc0b583250df61da403f80c9016a12b42a584bf02da04ec11a874b03720aba0b6c6fb03ca1cc20b5c299006700cc0d6811300260144251853d095e05ac1f283250df601fc05a80c90ed105ae01981ad02260144251853d095e004c16d816d036205aa0b6c16d00fe02d4064877282d7004c16d8033035a044c02884a30a7a12bc0b5814303ca041c0b6c3250e0103ee16f81b080670b54009816d038e00cc07d8325100203dc0f288308067071c0da811300260144251853d095e00cc40083250dea01fc05a80c90e8100ce0e38013052a0b0c0098113036a0144251853d095e00cc0b5c3250de601fc05a80c90e6500ce0da8051093e152c26d821708a20c9443d8033027b07440c04033894614f4265849f0a96124c006813d029205ac1dc81e504561bc4141803285a702f405d42c3802600040db82af88ae0b6c1ba805f00ea0e1a14ac729064a048a0e3c01302da1d144008737064a0794380416d85be05b40d8c1c70825069e0d381b10e5505b616f8325002a04de394812383ca1bd2009c2d500ca004a01dc1b710ed004e09181370eea1dac00987630076000422884788027048c09b87750026200401d4013824604dc3ba801300770f943a14013826e1cd409187750592044c0da805106920d3c009803b0e9d03761f187a6807706d422887fb030a060409e8149050e1c941de818d0f4d004e250854d08fa127c2a58499026e11440db887702fe060c36e8185027a004c0b6803b052a03740014033802e00ca116c247043b01c415f41a1859a01d402f419780aa1d9209bc2d5026d05b6009803e826f0d34091884b022a1db40b681370eba06ec0328196826f0d340918136832f11ec3a5416d82460004228816d046210220b6c34d026f119c3b6412385aa048c3b5813702da06840de81c70392070c3a787350ec61d0c033814302260a64169810682db211409bc1230ed61dbc03482c310aa01740d081c70392070c39a87630e86050c0898106824f000440a412390aa0d3408a82d50386071c0de81a100ba1cfc3a5873100ce050c20783b906e20a1a083c853050d038e0e48230808f070c0c1800d05b20a7a018c3b9050d00560e1841280030194000805b00b2005416a84f9094d0056000810700b6016400a8125024600c4027804701c60b5427c884f03ee126c07bc70105921bea071c80109f203ea027c21d10021cf427c8170808f00c400a81230002041c02d805900a212842a684b505aa13e4023804f01ca01fc1578700809f00540188047094614f4257812506da041c07181f70459011e24f854b097e04940008801008e1cf2018c015024600c41758001100203ec02780dd01be03cc24a810701ea03dc09382c905aa1bec37486db032e1fd43918185028205dc269853d095e1302093c2990fe103ee41982c90e8900c600a81250002200428d803102e21202018c015020e014425084a30a9a14f426884af01ba037c0798123092a0004400810701ea03dc26086e10da2065c0184015802a0004400810708a2133c07d84e1024e146c02a81af00a2127c2a584bf02da133409b86fe899b000440084cf002a1384093851b00aa06bc07d8107069a0b5440e86fa82db00540008801099e1384093851b00aa05b406f80f3002a0004400849501f6041c26784e1024e146c02a81af00a212842a684d1069a0b5407a80f70dd21b6c0cb84cd0fe9146e440800081f7016c02c8413109603ea270c0011002133c09082eb09c205b43ba44e188120d3423387f088131d8c16a8408899f1b7c41944818e7a06bc3b2422d8982120209bc0c5045a04da266c18502ee050439383e50e39130e06080b480631bd436886f10fea050401844c1818a02d2253c0011002005424ec81f0e31011e00a800110021c1c08381230dea03140238219026d05c60d681708937031402344958002) (q (ReplayFast.packedGroup 6 0x12f604a80990b2512d62a085210745082e228820b08c912c623a87ca895f081c0f0425584aa12b61c683a287f70fec01c81a1038a0aaa255c35906de0d420cdc215080201140cd425b84b609ac00744a985e61e9a253c473047912961c787a689470b9c1c344a183be081c2a48442893f150424ec4e503b9126e1c683a489330cb424bc2f50625125604781028927077c103850e891706840e183a2890f122c2b14483890607a2242c1e90886120e247854889030dbc1a9447f8426040223ec1df053207a211dc213047511ee04781de81f710e407d44798472158a1dbc3b70621119e21c847301f5054e1fa84070ab905460a88153085d01261e28215009111563d28440889f0e341d342c388e210e40f680fa80430084161444d811603c2026c11707fa0ffc026444b87d6085c0b980e288330dc42058468847f0114082402f847e00bc1c3441584061592058c47308c902b605880050159104e1288310881304442148126845f070411743c580e6012a1dbc1d303610ed613381128767087c0f443b185f204da1d7c26d022d0d5e1cc800e869f0dbc1aa434d8a2e142c189434b8a82110a1a4c0a9020d0c7e1cc8397001d0b661ad82d8863b029409b431b90ce10fa18cc86708850bae28b854308850b7e1c683ec85b30bd41ab42d38faa017a167c4010579075617c811082430484117407580ea0752055c4e703c1020604080d1015500be0dd8125005d0b2617c84f4845708ac41142c3861a026a160c14b02cd0abe00c817e85470604271424b80e60ad402542498496092421741c9839208ba14cc4ef09c50a56218844e851711443e8423d88621f0a11cc5450a7108d62a284f28463151429141a78aa6069a0b8c53d02e108b629e84a88457152c20a42218a06140210ec50309f5081e28184ec840b140c26c42038a3e14720fbc51f0a31074e28f850c83a3147c28341cd8a3e12f20e3c5330a5d07162998504838714cc29241818abe06020dec55f0a5506e62988510836f14c426241b58ab611520d8c55908a9069e2a884548343155c22a41978aaa11520c8c53b0831060629a84188007121c001417f8906000a0b8c47f000505b621b87e082d710e43f1414980561f3a0a1c433076104f62288204827710c42254137886a0c6a093c433075d048e21983b6823310cc1d9411788660ed2089c435063d044621a8318820f10d418e40fb8862113207bc451040d038e228820281930004367407180021b22034c0010d8d019e00086bc80cb000435d406180021aca028c0010d99013e29984d6807b10040cc4031802606ec3f7401380021b0c00086c5009e004c40080690062201400086c100d61adc08b823500a21ad403c80bf007a047c36582c7103500f600088050d6e00f40e9405180021afc04187e5023e0f841f380710d95013e0098031100a106c212886b0012013c3f240138192004c018404f823e0c9a009c805002500c602888010062013c24e403180021b0c22b845b00c208f4028880108a200c43a5873f046a019a018c051100200c407d806480c300cc02880e300021b3c000880100c1038e018805103722102028c0510193000436140c18446191203bc34f06921e9a033c1f70c89019600086cf00c30f9435f405580021b02028c0010d7a00c400081e5064a1ada01fc4a500a100ee00086b880670004362403180021eea017c0750065005e439803e802b087c2d3401380021af40f286b680231afc000c2d500220004228801501e200243fb8015100a004400b801300a9006629884aa8027004c41a83e50ecd005e0648010802b0044000845108f2004400084510029004e16a80650026004400b840b00a9005e00982c1107a0042009c0130022005c0e081c9006211ec02a401788a200041188010802b038c0894013843a0046009801110b6042c008801310b61c34228800101e2020c37380c100ca209c249854b095a01dc05a401185aa00540088801022620140938015002220040898451000203c4041807700ca20140b880170fe21bec37480c11032102c0284017802a0044400811308a20004078808300ee0194402817100c2200408884a30a7a12bc00b83e50231005e251853d095e048a008c10d002e00540e68011100a05b400a81cd002e004400c8299109a0194402802f00a2127c2a584db03a100be37b81e50e550066402813700750046009871902261c2438887050592004408b80f7064a1bba008c0670026014424f854b0926136c083806708a20044004813c8023004c09d8221005e1c0c00880190292003c122870e82770004169412389861bb208cc4c30dc90446242870080631d2c24b8738802b0b740d8810d002e0b7400a88050002019422880f1010601dc0d380310de61b8c39880c1016a12c429884a500c30a64028403185ba103c16e8017002a201403284130386069c091814300620a640304015834e004c3828015064a041e0f286ee802b004c00a870702861c2403380f70e2e08e4083407186960d0c3d34069878a0a2c39c40178232005c0cb887d002e04440db873c802f04640008459002e01a440081b900e205fc08982e1053a0a7c116816a80d30b5408c8017000204ec4028071036e00ec034873f026f20141f281368277004c0008719022606dc15784670e2d01c622d845100e1044e009849c802f) (ReplayFast.packedGroup 6 0xa5c18c81b110d20744142834e876f0bd43d042d38d261a643d1427f86b20d74342422786320cd42a68674844b0bd424041ff87e60fd4312414b87e61a12081c20f0d8e0ff4093814304be052c2c54041841e010436383fd03fe099408b82c1008600ac08141ff87fa083c02086c7000e0b0408b86c904be050c1ed80070d86089c112827f05a501061fe86c9000e1b2c02081270286083c18887e9044a127410b826504a201e40ff84ab0d4e0d6c07482f5076e0ca434081530c4107fe1fe86c9000e1b2c02081270286083c18887e9044a085c12881ff0c12147e19584430a82142427c41ff8286055c03c81ff093b10ec42b41ff83fe111624e856083ff1444235400787fa001c0218271059903a635686990949010602086cb088a09941e483db04be10ec074867d05e60994128807903fe12ac35383b70c160ca434143b786b60eda0ffc25f087603a433e826500f207fc28f85f683ff0bcc12881ff0d8a0c64366c3f50c6117de30083350bed11161fe820f022e0c46438816703ae038a0ffc4450a8214241ad8310808301040ff825f04ca0f6c21d80e90cfa0eb42c583c302a9010602086cb87320e5c2c540418d92089407383fd022e059c00682cd0082017c13f827907b51b2623b81e08d8f10ac1cc817c8d8b0d6430046c3841e04f40eb858a8d8302bc26c469985ea1a7a18ac69f06b60c5233ec433078118ae2ab813c8b17083c2ab800f0adf03a40be437f86f60dfc3ca437d8f260df43cb455783ae076400742cd859a0af22a6c29701ed1386219845103ae0e64217407983aa09b403c835787e60fd4314407983aa01e4270820f01ee0a5c13683570d3113860ea826704da138403c4503871e101c225846a89c30d6410780f7052e0c6419c83350fba162a255c3f50c75123e1f983f50c55105e0b9854c838b0a5c2b7407983aa0714107807886af09cc130843308a20be41d880a106ae10e400781d7085d01e613683af08a21a4403c86af052e0d74058847303420eac0e3854b0d5610dc09d4343824e155c09141c5875e0d0c128826d04ce0ebc348867d052e071203cc6350d220d7403c43af87ea18d21a1c48f07fa105c2a0853f0a5a069c3cf8343072a0eba1a1c5170d5611a41a1854a891f123c24ac35d0d21123e0da88690222081c1e48429022604640478502882f11041e48408838b0d740d0831910d207141a7c2890549078621983fd05fd03de1ac854f0a2606840e3836f069e12ac06c841707da12440b980f680f30fd42a7879f036a123c103866d043e07a429284190f6a077c03c8859081a1382027c19703421f5c02781e1031e00dc24a43c188a2003c0eb83c08d7f091c14d46bd84da07521d7c26d07fa0ebc0938157079220aa35dc0a502251ae61b183188d6f057c2ee46b58fae0782359c36f0ab9178e0af85e282fb08240be813c8c5b0f3c2f4462786b216ea07bc21701ed0e9e3eb823103c217241d345df8222094422a45d18f4a10fa2e7c251011e12be257844e8b9710ec1e045c984a2023c083436586ca19841b585ba86cb0d8c1b285b68b270fcc1f886868b1b0d64316445587e21154256456f8a9620242ae45698f9212b22b3c15f0f650bfe22882fe8acb0fd40d8455f8aca157620384688ab70bd41db434b806a0d2a2a6c0d901ed0e960af83a48a4f065c3eb854c862f0c5c29345598246050c13883568aaf10ac1454307871a077427484e303860604183844e8aab1034205807909c1154e0af849f893e110a12ac3cf04a915460af81dc8a9b057c0f1454587e215122a5c38f080e0fa22a2c3f507e6189a29ec32b0a0d14a6294853d0b920d8c2e7453d86ca0dac342452986ce0d841b485ca895f12bc29441998396066229dc32b09410c5e0e983168a73055c0ee40eb81c6047407543a5871a0fc43e483a48a6f10ec2174535879e171a166c29f059a0afa1a4c33506721632137c26f0691143e02c805b0a1d14ce0058007015d14c610b81e68a5f025c0ef452b886211c4232448d812e123216fc3f105bd149610f846a8a030e3c01a85008a470c540e985268a1f060c006829e85d70cac175850e8a3f0cac28ec32f0cf90a8e15181de8a370224075451982ae094408b4517880e1aaa288c4070d49143e17a84aa8a1b003c0ec8301085d02c621880b08a0f0264250450584e2059408b450382ae078a280c54108810fee1b583fa896b0f2c25a449986b6126212ac3f104a90d3e1ac834e889f0fc422744fb843e11b2024c0730091000600087c481db1144077800b01da016c14f811d0025023608f808c88cf11c407d41eb83d6119a208c3d1027505be0a3816e824b04941ba440f87e60fc434a40638ad615a41978572802f018c1628016878310bc124839d873a003a16ec3c105b9023604680f080bb103c02e841087470fdc1d144b5871612d422044f986b60bd4188413f827e0a1a279c08f0761138608584e089db01e443144e788e20e1a270c06b1035136e085887e89b3083c07f44d78852041a269c1a50ff5134623a8384899f1f7c0ef44cd86b6125a0a2c1450301132e1c683f1074913161ca8142818b03143bf44c38802011415f44c186b2124225fc21f08da08dc1108566847f085411f4287834a0a1a0aac429085a055216ec2dd05010bfe1078464849f0bfc127842e897b12f42b780970ba1)))) (q (q (ReplayFast.packedGroup 6 0x1a8a036c359003601b40a380db85f2063a06bc01b03c6013a036c359009e010400d820f00da0cac19a862f0cf60fd40d381a10ac2071c281827b0d4101b618c83f50c5e0bd417583dd0695013e00d81c1008301b402781d903ae10b406b804101ee04dc088808f014a02a412880db0afa003c19d82590c3903de020806d0aa618d2020c04100da1aba06bc0d700db013c0ec81d7085a072409087dd00da0cd419c81370222023c054825101b6054c2bc40db82be12ba036c0f706b20e3407981f50696110c2a0853f0a8e14543cf820306de0bdc20c846908da0e0420680db021a01b4437882901ca0d5414b82090c5104860e481210656176c1f883590acd04860e48553024207fa104c26f04fa003a0ffc3f10631063e102813682a7096400740f7871a0fc40af83a706b2065a027c1530fba0be40c783f1009e03dc2be81ff0c3a0b2431283b106ba081604787c683ff0f3c19d84550b92128207bc0f702a507de21d842f03c30e6c1ce418f809e01043574153831e013c300835b0bba0fc40af81970fae08c40a9418f831e013c30083f1044d035e1f886b703c21802027c1c903ee0cac19c835907e207fc06b804f08a215ec21a82f9076204440548251096a172c2bf41ff87e2159a0fbc3590392006c0f1c147063107261ac804107e2065c2f187b082970fc40a5418f831e07220f0c3070f65063e02086af008218ec0c783f106c2159a0e4c01b0383010435841a985ea0d2a037c06f03521fea0c7c0410d4d05f61e5860682a7113c18681e2829710fc3d2849a8083010400d86a9008218d4020815f0296054c34e414b82be0fc41ad87b2809f083c004856e8087010c08240418296006c02781eb08e610c40e0817d06b201020bec4730862006c105817d080501060cb850b0d4601042cb414b809e0d641c683f108e6063c42183f1029507061f782fe837b036407f417d886210e416482f903aa09bc09d83b104ba0f6405083c0809f006c027854502fa006c0278545041e1534331418f8872075409d8251079215a207bc15f02a5013e00d8147009e05f4338404f8036083c0a38439009e1f7407b817d86de0d640aec1a70ac213ea0a5c5670c6103de1ac86170cd2057c1d2838d029606d40d080f707920f9410281c3052604ec0c7844f08ba00dc12882bc809f006c0a3815d02fa06f41c683590036051c107856501ee052c0fb83e5044a0364027417d82fa06f6099858082fb0d640d081c302fa0754128815f089d05f6099859482bb0d642c4861702be06840cb81c30a16113c12881d5008219a20a9c1d50b9e0ec20a5c36f06b2069c2a785610a2606f4237822507d6085c20b414787ea0fc431b404f82be013a090c3610b19037622284fa81af1f742ed40d181a203fa03cc2970549006e00d80d7094e006c06b80dd00f211cc0f0807707a2083c1ab81a70ac2153435986968207025c249849881af035c00d80790206051c03b839506ae06d410382530625040e06e8103024104f612d81268207035c06e8079020603640a58359034e06c42b081f70279051e00d8437072a083c1fe80070206050c09380e704be162c188814703920f1a06bc01b01ae0f4406e812180f201dc1ab81a70ac2048417a836f0f5217f209ec15302431444292866881d30824117813c81af006c1fe83d101ba01e4107800701ae0364074842b03ae059c08b825f0aad035e003801b03c211241fe8079041e1b1c160811704be1b0c2ab820f041205f40e080090242035c36040e981d2052e22986cd07ea08941b7863903ee157a074c14b01d1054e1b0822482970d840d881f7044903a61ac86310a9e06f40a986a481bb05740ff80dd00360aa407481b50a9e081c0de820f03fe09c421b814b0d8e0c4e29c8142855307fc00d83d101d2153c0de82718d221aac14b854a81d301e4074869c82bb03740818007003603740ae820f07fa0ebc0d385610d8e0f441608517022e097c361821708d5040e1fe820f068609c408140dd803601e406e847303c207fc03b869d01b206c40fb847305ea1e8c252868f08721042129c45d0479052e22e813a81bb05740a583af036207dc0d3856101b219b417a82d901ba14920aec35b029503a61b386908083025c24c401b8082006c0ae848f00f201dc0d881d104a60bd415480e90bfe0a5c3d48379054a0c343e340e980f201dc247827b01d10aa6129807900ee123c0d881d305ea0c4c04781f70d5e0c54112425380f21a9a0aec0410036094c0ae832b00f201dc1548318862b036426c4239872a04620aec1ff05ea01e403b854f0d2209fc0ae827b0c6505760d881f705ea065c3eb80f303ea1e9c0ee87c70726057411c427f871e06020a9c153080e0e3c225425384a6052c03c834f052e083c07b425380f21a2211cc7a904721e8c08a839100f612720a5c0790d3901de1ad827e8037010403c820f02960d6c00d820f04a6123c2a7879f036207dc11280f706de01dc169c3e308d1094e195825305530fbc17a84430a821394284803503ba13e41c4851884a70cac18c401b841e01e40a580f303fe0d6c0fa81b103a2074c0fb84810d2619fc34c82d304a61ea43d3829705520c5408a83930722006c049849d81ca12e40bf44818a3a089e1ad8318829709fc0a5834f044e1534345434f87e60fd4311414b84fe1a1434f86790296) (q (ReplayFast.packedGroup 6 0x1ec09884a1066a16a416483c10b5616c41fb818e81ab0f4c26240c787e61a2203dc08f076212640a48211042a01ec04780c707620fb433440c78292084410a807b06fa031c04c82f5093e0c641a5844302ae0e841c485410b7a14242098436818f084403d84f30cd101ee10c807b088612142a0853f0a920b5c0df84ef044212cc3ce81e7046e12240d5806b030e127a03dc08f0292085410881850762086406381bf03f6042403d879d09ca10f406680f5082203540f4823509fe08dc03581a3039e137426f822d036e008409c851f0136007c0ee40d5811e02cc0f780d4818f086427884fd03ce07a42438236816b086423e81df09c6139427784f709fa079c0fd8237034a042403f80c700d6120405a414988be075c0a481850915080e06387768293084410682d3042a09141d8808f030a05240ef84e3040e13dc2a482f7099e080c2e042f7888218620a4c211041a08541698245030a0bdc30c83b1011e0c4c0ef87c709c61e7c0a48643079e0fdc237863c85ef0844106821505a60ec4047824503be138c27b835105ee080e06f820303f50bde16983b1011e084410a82450626077c271879f0f8e052417b82c90ce20fdc2f542f78c5a17c20a4c3c905ee117c22d8211042a0b4c0ea83b108c609d40a18261013e052418a838506da126a1a8c2150422166a17bc211042a0b4c12283b1011e0bdc189c31306a20d7c1ae85b705921af42da83cf0b790d46267831386be170217bc2f705a6117c0ea87b7070d0bde169821107620e5404783e90f8d09160ea82510762023c17c843905f6119c040828f048a0c9c11783d103be0f2427481c3055219c2169c2d308c904f613a813c85a708341b6821504220bdc2d383810c820a6c17a84e30f3e144c0c082d306a10bde17b85ed0446026424b42f7844616e417a835b08da0bdc2b081bf0a2a0c4c1f38350893308541068498802b088c00a43bf877e0c5224ec2f90f720442249c4930999126e2ae85f28933194c04c85b2892f10640ef448f822e0a3c0a1448b89f615842b184e5046a0ecc25f87d303be121e16b806b034a120640784b287d30fc433840ef843e19b2053c5350bad022e04580ee813f027c053800e862b10d41f4424b88a2092a05dc75901750b1617c83148237046c3ff406f858a01ba125c45b04950536015814c86a70e1c22e82b883c302a405081e085ff0ff4173826505710a7e20082fe84770dbc14f402f88ea084c017823a837b0bd424b8353011e06f223cc1690fa5071e1c583a2805b0be41d88111005a071a237c2c90c7d11a6085813886230994188446588be0e12012c101004a03fa229c32b06350e8e12b83a2889f025c04a85d288970b9c15f423b88ea08ea176c40105d911161318112886f0ffc08b44198fb611b220bc4010035105621a846483ff10040ff42b185621afa0c3c187039d10462b5856d065615ca201c66b0656199a1f6c32b013216ea00cc019098d0fae04c87c687d30be429b43e382ae02aa1ecc36706310d0604c83408797110c3ec879c878f099c20443c184ce07521d7c23d08e607b414a43a788021eb21d2c21f0ef90e761fe855887370ff4093438f8ba20aa212ac3cf04a90e061af835b0b590dfe1af83590b5d0df61af8626812302440ef4379879616621a6c38b09150d261b9838481d3146c074434384f603b20fec17503f9066610c879d046e05cc0cc434186d21f1a123c3ff028508c611882470025020617c83b1022200b4040425584aa0cbc2e84315876200b40884313844607e2188c3fd0245076e1b481a681db184430683cb0c1d00ee076803a801b014c02d82ec8017003400581da860f0dfc1be42fb88e208f217bc47908d90bae2168421064d05760ae81c587e617f20aec15d0bd607142f94241890e11b20bfc241004605fa174c363034d0b963e483a285b70ffc26b811685af02fc26d42c1808a0b3a090c3f102410af6200850485530fc425642a588e20e1213ac3ff04e900262288008853f0e0420a846c832f0d740cb429b8132077a14cc36f08d907963c2878303ca1e0214bc39704c2049a140c35b0ab509f6109810484eb0e640b1814284e302941c280fd011a04da137c35b06ba197a05dc0550176018212ec0f10201086e10d81fa84a711944368100831305d40fc40bb900613240c480108113046c04480ba823b0474078424b820204140048083107600b40098249848e003a112c2250c960cbc328422586560892065c29b072e091c08b40c5819603143bc40cb817e032c3bd4009801a0024078881300b608c614f8012845f0b6c140422783ba0a641d94203843e080a112c3350c91082e30e832b0c350826014824a8183087c06042038446191a0ffc0450575076e0ed8248815f00b40574087846a158a042c085010e10ba0fac4450a49078e17c85de83b3076419783330af1076630d833b0af5075e1b68384839310ec1e341c7848a09d20e0c5410343139427981de8323098c17384f505f60e1c22e82b905ae0e0a0a9c17305260fb2090c38d07d104361e785f881ef087c11b40d782be1ecc2a880dd040e0d040c8406d869a0d4a02fc43708e21f82027c4710945010617482e500bd006e020804f00361aa2027c35900da10b40278041003603dc3ee80d706920ec408880a904b2155a07bc01b028e013c02083190656) (ReplayFast.packedGroup 6 0x8b2048c21f0bfa0714040c3670a9e1e7c1694079809200143ee800d08ea01e41c382e10c0617f40e283670f8e0c640d8808f061a074413e80370555012608380810122003413d83b1013e01240478339094102060068091020e020421e8191076209ec04787cd06ba1f1a083c00d07820246301848d0ae902061f7840f05ce098c076404986f2165a002c0810122051c00680050092098c16a83528103003404880050102098c08683ef01db0b5415c4081800a051c00680910792020420781490c19020604083c68123024430183690b4102460838147001a10f407686030b420a6c10381b505ae071203cc475094500e6063832b07e61a42002c167001a00e413283c907360e6418883fd02a20014006803905ce089201cc04902ce00e40a88357001a099c1e483b50222023c1f14039801a05440be82e106ae06d410381b103a20ddc14183190f8e077422780390ba61734186807880730a6c04886310d120cf40ac83fb007206e40bf82a682fb0d5c0bac1870631043608687c682a300340b3814707920ffc1e382e7038a05420b3c00d02ce0a340ea4167801a051c173840f02a3180c1a085a0829316842fe838d06d612a40c74147801a04641e082248233003421e8342821b023c222410784f60032002c00502cd027e0be8604811709c4149400d820e17e404583c9079e0034105833b0c1a0ffc13a8297013e15d2053c40108290036006808b03460432024c35f06ba1732006c00d079e022c21a843d00920cec05381d70fba05242c4858102ea10ec17c83b1058a075410c81f104520284130878b0ea6054400740a7828e19642cb87dd03ca029a024c119001b0f3c045800d03461832006c20b0676073423a83cf01160f240eb804903c2165c179800c83af082c1448285079e022c1e481d70bfa17841fd85a083470e5421d82f9058a075413081a28417022c0fec4f30941003623a83b1058a0e1c050800c83af18341ca82f2839b022c1e4810d072a0bcc30485fd038a0cd435c411985ca17d41e585e6821b0f3c306409f813e0ec2045c10d072a022c2fc83c9048e055c08c849e8117180c1ad808b039a07f41e481d70cb90736197828081170a0419781fd021a0f24045820b0a720732105c20706b606d2104c2b504960bc20fec3f50c3d073611c84c507de11741ad8213065e06d4103821d03be023c07f80d903fa073410541fd870e082413e41cd887a006c0fe81cc81170a0408683c9065e022c0ab861f05fe171a045c32f098a0fbc1fe808b07d6171a140c28102ae127a140c10d079213141f7823904a20a02138c36904e10c4e27184ef0fa50bfe1fa80fa844f05d41e541f58a0e12842eb808f047e1a5420783d8817f077c05f83b282bf057c2a881f501ba089c271840506da02cc277847901e9075e10f81d685ef097c1cd40df8b36037c2f242f384da0e6a178c4750f550ba61ff84b085cb1dc42f042d785aa0bfa169c1ad08d50a4e2fd836b0b3d09c61b3859c82330cbc3014111823210a40884187830e182209ec3ff027908961128602848b18241b08602846b0fd42f042258c1214f42d041078bf20f343074005800a09cc11283c9052e10cc09384290846107408340bb8176004a117c2670d7508b61e48290844b0f24091814304e60c7a10bc3f705d102ee01880ba83c310a40f08136820f053408341cb86c60d84343408b8396022c33a421183be0db420c420d808a04020fdc36f0981079606f835f0a9e13dc424402f805e13420ebc1a7092213c42b0836d03ce07a423581690166101407a400d801a0f14078847e839f077c0dec08f047d023610a81bc809309c418e80a502260e1c1c28029056a023402441cb86d20d9c2e14173846e05cc0e5819a839b089432741bd880201140ce40fd86c20dbc0de4095812a133a024c0ff009203f20e4c215008a10040cf41b787ee0e2c17241ab82ae0c4209dc3d704ce04ec22e8408834710cc22884e10a190436086860c81c7083407141878656180a0b5c40108950526326833b0b0903ee1b48099015503d63e081c8816b014c02d82f081170dac1b385c4810311741c3407b86ce095c18b83a2801701ec10a800b0bb2052403d800b016a0834040865701ea073c047808a801702d40d1800a810304c405a400b829208541068081016a117c22d8461001619542ea860101eb037c0db829a801708f421c81d501ea002c147822e81eb10e40b54081842201ec040867301f601ec04080f5030a073c32d40fb80f6020407a809909e61a9a045c3b10d3d020607a8149042a084422f8463030e022c04081cf011e02641d8869d042208540a480f5030e117c04584630262020621d813b07a2037c1af816d03ae077c27184eb0a26073407c80370cda03ec1bd83b70f420d5417982930cd2020401683270f7a0aea045c18701ea0854106821108b6117c0d5808b03af023c04c83b10cd1022e06f849303be138c27b81fb042e19a407d823d01020efc1e1808b03c906ae07a81870356073e06f81df036f138c27b821a835703d40a4808f01320ec430081a3826203d20b5c2f902d602041934187841a179a07ac2150b4101ee03d80b5842217d203dc07b01ea06140ef82070a9202d422141398782197207ac20d0292195410680f500f61284195865281eb0844106864505f2083410a814906fe))) (q (ReplayFast.packedGroup 6 0x10423b4049883a0af4210823f042a08340418021011a066c0b18861029601d404980f08043008411f8215041a020c021c09b00fe0eb412682c0804310cc022821507fe0234024823f041a020c0298043063e045c132825f0496003c178817b01e2008428782ba80a708fc10a820d010601141ff805280ff027c10a807f047e020c10640b585ea026415140af847e023c0ef84e309ca13dc27e817303f102a6219811708b210ba051c1b9067d01060bc817b000e01040a540a189c61e7c14c408783ce021c236409b82ca058c0074015846e03bc0988014812b031406680cf0405024e0dd80e2812311742248122811701d40cd407f84ea003c0b280d6809309b4024407d87fa094a03bc3f90a4d010e109804280c70acc10440538a6602bc16640438146010a025c1130c05012621b80a105b500160028868802f06cc00b403986b2125201ac257036d008e082802301fd00a61c58034804700a4011403584ae148c1d14023820a012c02980f08033116400982310031008615a80b504b9007e1f8860c80330afc14e400d85f60a3c0ea40038006001403180bd08821524110853f09de1e7c2a084e503be03dc29285550765000e0018005001a006400f86bd023211042a080d50cd1007e09c84410a8213940618551017d006600680630fba00143348119012900360018005001a1af400c84410a8213940834019800600140de84ce801b001400684410a82139409c80bf08aa19a400c810d061e1282006c00300c600143ee800d008a19a4338825508aa17e4128816a801b000c03187dd000a02f400f800d021a100a006c0050882150429680630fba000c024800c803f11042a084e501e6199c33284cf03ba00840114019888221a42a083f109ca02fa001c005088215042728003028e022c43483f30241000e00c800300c602f4079800508821524110853f0f3e0ddc29284fb01ee1034205806b00f900660a3800504de02a2005c08f000a133a001c00b000600140a38529007221a2005c0630fba000c00284410a8214fc272800b00320cbc09b867704f6077c347830504fd006600284410a860554342400b800a018c00187dd088215041958077018e069a001c00b000600140fe852902820c6c283813707ea1692001c0630fba002c00d80f3022202f40028003073e006400f84430a820fd41a7861305ea00d200cc3f3026e21a41b180190ca1000e002854500060522005c00b03fa14a404d400b800a018c3ee800b012220ac0ab83ff087a01dc065831b00fe06a2048c005018e007e03b88688017018c3ee800b0222110c2a482210a8206fc27280050292000c41581df02ae007c049809107de0662048c0f30886150428a853f05ea06041c8839307ba05c416c84b702120392001c1370122000c34641498b2621a40018148822304441b2800502a1044603187dd000a10fc2a081530222069c04883670cc1054e332865f07e60d8c434415182220c6a086c3f1021a11520a0c005069e21a201ac3cb07be00d209bc3f306ce21a2090c0c70536173204dc31907e6031c28385cc80ff0f740f7878e803320ac220854109ca077c00f853f09de06fc113821904360f2c0f4807f0282058400c809a821b0c2443441078b7e0a6c33440d583b6166a061c5a30536185205fc5bd0536199a054c11110d1008e21f85410a5a13941f880490122008a03ec10f0455018e03e814700c602a400280bf0882150429f84e50f3e165406183f510d20c2c0ef40c383b21494203827b0afd02fe03e814700c615dc1fa8587000a02561ad886880fb02a400284410a8213940a8406380fa02a40028095028e11042a084e51056077c0ab80c3097a0ffc05f843d00c615ac06a83050a0215c2061c4410a8213940ef882b07e200841af8868812b01f40548005028e030c19980950b7101f600280a90242054c08384410a8213940ef81cf0a8601f4185810d10d101f62c780c7032d008600f84410a820e3422a815b006a01f412182af0041041e00284410a92088429f84ef0a8206fc27285210a8608540ee81df039e055c047813702260944154859707fe09cc0cc81070b0605561f98196820f0bf4216810702f605a429880e282a702a409080050187110429f84ef0a8213940ef80c30765054606681de828f001409cc1c1088104862c480a9000a0ccc09081390c82133c22082230186120a09cc0a9067604e400281e30ce1048605483330bda02a419c833b042a00142f485ef03220f04088844103c6051c0ea40bf85361652054c575015207f4002843f0a7e13bc2a084e50a5e02fa054c1fd024219a2050c0a901420c7a0a5c4c3049207fa0a4c1cb0d35000e21f85410a42132c154852d07e206fc27283190aa2000a0a3c53f0f3e1504296827b04b209a433785570a0502fe05f8594824312342c4411987ea185a088c3f30cc5008e33385510c29000e011838d03be056c1a5824300fa000c26a8345068e048416f821b035e05da024c3f1009104361f985908093052c1c6838f02ae0944024410785fa05ec0aa40d7873a027e1cb82f681230d84229407987f2035a024c08d02a60b02006c1f50d45001608c800d009200141178079001a0f240c38091093e06ac0e24091848a05d203cc43d00f20d0c0064079801a0124002827b00f21f7404f8603012217d204fc2e704ca) (q (ReplayFast.packedGroup 6 0x430480050b4204c42fa4005800a07140008039040a000a002c003011e000430480050bce00242ba81df09c6081c27b85490f5e184409985f5042600343018223000218242ba81330bea11cc00381890bc201c4053400d801215d400081030c11002600086090006023c00280a50c0614ec30882450bce077c27184e509ee13f40f585f50432003c3ce87c7046e062c2f04007800218241968337000e180a002c003011e000430480050bea077c10f80a0800f0b242fc40058002105c1078451016218440038187000a110a003c001082e114410780b10c22000c30480a50aea1ebc002c54109ca11ec001c3b1000a184400186030002001430881870886150428a85090c1214f42d0821301f9001600681eb000a003423984310002091430186090aea025c1968007047a05b430686eb0792183c1c5807b00ee17f42f083a70011003600086090bea003400280110c1e0f542fa8007002e18340af823f0bc100460028011000e1832008c6030716004411f85f500f21782008c39f0bea17f4207801c801b04c42d04005800a000430486030bf20ca412280010c1207ac2fa85f9025604d410f836f047607ec06e84bf010e0b8c0c684d2800b180c00086090bf20ca42ba8097092500060028015000217d430885a1001a00440478012802b00042fa821f08e200142d080110c060ec41c2808f0421004610f82f5016a0a6c04c84e309ca00443cf814509fa04a4097846d0a4a08dc1b883bd050d004e1d88602801b077c26784e30f3e13bc27d852507920db4202821f0fa607a40b480b3077603d43074005800217d400d821f01e60ddc0018611054a0db427d84bf04821584085806b09ca11a427681de8003000400687dd000900360068000800b001430140018b42000400286030762023c1af87c6800b0c0c002861103d6004c2ba400586b60012006c00d0ae9001600080048027003405680128003007c00080150469000611a80010389004e1d88603089e077c27484eb0386074c17d83c9099a0cc42fc805f000e013c307860d038e17f2006c0bd0426003407f808901290036047800d0c06004c30880190666074c2664013811e084c05e82fb09ce13441e482d106da0dcc1ad82f510221bf4295801300be001c027860f0c1a00a42fe401385ea0d6c2fc801306620364036400d842611d405e843503aa0d241c3802f1022018c0f986fd05f6003429583ab0059006e00d8603004213ec0d08560803704cc00d860880430db40998609046602f41c283b108e20e0c04781ed0c2212742508839019e0e9200dc0bd00361234308401b84660b0a00cc5470c220ccc2214017800e103c2fe860d043e0064307805f0c1200e410b87b509e215840358016803308cc003840f0bfa006400e81ed0036180a00ec3b9043e020200dc7dd0b420dac06d4019800e103c2fe860d08ce0a5401c83c90f8e00d41a6808f04a2012a00bc52509f61ecc3e982cb021e04fa003c3d7000d004e080802500e6004a00ac43305d1001e0038015047a11cc0604007847a11cc14a81ed047a117400b827708be11cc14a82fb00320244093842b0f82001c05b809b0035006600b843904d6006419180b709c2096a00cc23d08be117421c82fb064e0bac3e08301028604f41458871003603aa00ac017047a117c22e8473052a005400c801d024d00660108157087204ec11e801705f6091422f8265075200641938301027a008c1ab808f0155006611e845f08e6006414a4021802e08f422f845d08e60a54247801d8f82006608d80d103d9005611e847308ba09ec16a801704ee0bec21c813b052a006400e801502ae048c14683070c11007611e84730451005621e805d050607b405e81ad0f0e1e643c8816f058e1e2400a81c507c2099416680270f19005612281b50442007400a806b021e0dec0d280a3007d00762cd80fb0bd9006602e8229035a1e6a00bc27704f208f422f845708ba10e409d847305f610cc1928321002e055c1d78375024a047c069808f005605343158085013a0e241d48291003200dc12285a1003a02d4300401d8262037c07c86b50975006602b82cd05dd005e13d823d087204ec239831105f60db4122815c80270adc17683c480230c4c0ef400f843202ba004c5a10aea04b43044007817203a2000c42307fe00040938265000e0ad403480510bf20a24038400785aa02ea000c00900020eb40ca800e80031144004814f000e116c21384230836109415083ff030a02a4132825f007601940338011033e0184018801d055a011c00080690192045400b401188a2061415a819300d2015400882dd0191004603780e10bcd002621182bd08b6001c1ff8009033a013401e82b1006100261d68009001f0b54167400987fe00241d680ec8013203400980110066211c1f280c8800f10cc10a8045004208fc1068083000e0a7c1d3807d023a002402c805b0032060c0454007847e08541068083000e010c04640078082115c11f8215041a020c21980070136097c160824f0402143c2264007847e0854106808300420724003831f086e097c007817b0091010622b823f042a08340418433083e108420e82bd0082035c21b844704ca07dc1ed404990c203c2020c049047e085410680830136097c16080410a1e03c2020c23f042a0834041809b013e111c024802101ce) (ReplayFast.packedGroup 0 0x1c00285a100021824096857503d618440058002800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14806 : (runProg 6 (evenMask 217) (s14806,get4 s14806 0) p14806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h16 h20 h26 h27 h28 h30 h56 h64 h68 h80 h84 h90 h91 h99 h107 h108 h109 h110 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u45 := (R (R (R (R (R Z5169 u20 20) u56 56) u84 84) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14806 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1490,(R u126 Z2818 126),(R (R Z5150 u20 20) u84 84)⟩,⟨(R u65 Z415 65),(R u99 (R Z1814 u67 67) 99),Z3322,Z5700⟩,⟨(R (R Z702 u80 80) u110 110),(R u121 (R u107 Z2125 107) 121),Z3619,Z6232⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2475 u64 64),(R (R Z4781 u56 56) u120 120),(R Z7184 u108 108)⟩⟩,⟨⟨(R u1 Z44 1),(R u27 Z1564 27),(R u121 Z2957 121),Z5256⟩,⟨Z473,Z1924,Z3384,Z5774⟩,⟨(R u71 Z748 71),(R u107 (R u99 Z2226 99) 107),Z3776,Z6368⟩,⟨Z1129,Z2567,(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),Z1129⟩⟩,⟨⟨Z288,(R u1 Z1666 1),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5511⟩,⟨Z548,Z1977,Z3470,(R Z5988 u68 68)⟩,⟨(R u1 Z817 1),(R u45 Z2296 45),Z3859,(R Z6480 u108 108)⟩,⟨(R u71 Z1169 71),(R u99 Z2645 99),Z4989,(R u71 Z1169 71)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z1746,(R u126 Z3206 126),Z5601⟩,⟨(R u45 Z615 45),Z2030,Z3550,Z6104⟩,⟨(R Z887 u20 20),(R u62 Z2360 62),Z3882,(R Z6588 u108 108)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u53 Z2729 53),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1498,(R u53 Z2837 53),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z424 65),Z1835,Z3326,(R (R Z5714 u56 56) u120 120)⟩,⟨(R u16 (R u7 Z707 7) 16),Z2147,Z3708,Z6252⟩,⟨Z1079,Z2507,(R (R Z4835 u56 56) u120 120),Z7604⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1601 u91 91) u127 127),(R u121 Z2961 121),(R (R Z5265 u56 56) u120 120)⟩,⟨Z484,Z1949,Z3415,(R (R Z5840 u56 56) u120 120)⟩,⟨(R u16 Z761 16),Z2253,Z3783,Z6404⟩,⟨(R u7 Z1139 7),Z2596,Z4967,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z295 u69 69),(R u65 Z1694 65),Z3115,Z5522⟩,⟨Z555,(R u7 Z1993 7),Z3498,(R (R Z6016 u68 68) u108 108)⟩,⟨(R u65 Z843 65),(R u45 Z2304 45),Z3864,Z6504⟩,⟨(R u71 Z1175 71),Z2666,Z5002,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1753,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5614 u56 56) u120 120)⟩,⟨Z631,Z2071,Z3568,Z6148⟩,⟨Z917,(R u62 Z2367 62),Z4739,(R Z6660 u108 108)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R u53 Z2740 53) u61 61),(R (R Z5115 u20 20) u84 84),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z1541 126),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u26 Z446 26),(R (R Z1870 u68 68) u108 108),Z3341,(R (R Z5735 u56 56) u120 120)⟩,⟨(R u7 Z716 7),(R Z2157 u58 58),Z3729,Z6272⟩,⟨Z1103,(R u57 (R u53 Z2524 53) 57),(R (R Z4856 u56 56) u120 120),Z7786⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1605 u91 91) u127 127),(R u126 (R u121 Z2992 121) 126),(R (R Z5274 u56 56) u120 120)⟩,⟨(R Z492 u90 90),Z1957,Z3427,(R (R Z5860 u56 56) u120 120)⟩,⟨(R u16 Z774 16),Z2257,Z3823,Z6428⟩,⟨(R u7 Z1146 7),Z2608,Z4973,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1712,(R u126 (R u121 Z3157 121) 126),Z5544⟩,⟨Z575,(R u71 Z2012 71),Z3519,Z6036⟩,⟨(R u65 Z854 65),(R (R u45 Z2316 45) u61 61),Z3874,Z6532⟩,⟨(R (R Z1207 u20 20) u56 56),Z2694,Z5015,(R (R Z1207 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z1757,(R u126 Z3302 126),(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R Z651 u69 69) u109 109),(R Z2081 u120 120),Z3574,Z6180⟩,⟨(R (R Z969 u67 67) u91 91),(R u63 (R u45 Z2415 45) 63),Z4746,Z6688⟩,⟨(R (R Z1443 u90 90) u91 91),(R u62 (R u53 Z2777 53) 62),(R (R Z5121 u20 20) u84 84),(R (R Z1443 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1554 27),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z5245⟩,⟨(R u26 Z459 26),(R u53 (R u45 Z1885 45) 53),Z3372,(R (R Z5750 u56 56) u120 120)⟩,⟨(R u7 Z725 7),(R (R Z2183 u108 108) u110 110),Z3739,Z6292⟩,⟨Z1124,(R u121 Z2542 121),(R (R Z4895 u56 56) u120 120),(R Z7793 u108 108)⟩⟩,⟨⟨Z267,Z1637,(R u121 (R u107 Z3047 107) 121),(R (R Z5304 u56 56) u120 120)⟩,⟨(R u107 Z526 107),(R Z1971 u110 110),Z3446,(R Z5968 u68 68)⟩,⟨(R u16 Z780 16),Z2261,Z3837,Z6452⟩,⟨(R u71 Z1161 71),Z2613,Z4981,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1740,(R u126 Z3197 126),(R (R Z5574 u56 56) u120 120)⟩,⟨Z599,(R u71 Z2019 71),Z3534,Z6068⟩,⟨(R u26 Z869 26),(R u62 (R u45 Z2351 45) 62),Z3878,(R Z6568 u28 28)⟩,⟨(R u121 Z1280 121),(R (R Z2715 u84 84) u120 120),(R (R Z5054 u56 56) u120 120),(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z389 1),(R u107 (R u99 Z1796 99) 107),Z3317,Z5665⟩,⟨(R Z677 u30 30),(R u121 (R u107 Z2112 107) 121),Z3591,Z6200⟩,⟨Z1051,Z2459,Z4772,(R (R Z6744 u68 68) u108 108)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u62 Z2790 62),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1495,(R (R Z2821 u117 117) u120 120),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z418 65),Z1818,Z3323,(R (R Z5705 u56 56) u120 120)⟩,⟨(R Z703 u110 110),Z2136,Z3620,Z6240⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z2502 u80 80) u108 108) u110 110),Z4815,(R Z7328 u108 108)⟩⟩,⟨⟨(R u1 Z45 1),(R u63 (R u27 Z1566 27) 63),(R u121 Z2958 121),Z5258⟩,⟨Z477,Z1928,Z3385,(R (R Z5776 u56 56) u120 120)⟩,⟨(R u71 Z749 71),(R u107 (R u99 Z2230 99) 107),Z3778,Z6380⟩,⟨(R u7 Z1132 7),(R Z2581 u58 58),Z4924,(R u7 Z1132 7)⟩⟩,⟨⟨Z291,(R u1 Z1668 1),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5515⟩,⟨Z550,(R u7 Z1981 7),Z3471,(R Z5996 u68 68)⟩,⟨(R u1 Z823 1),(R u45 Z2297 45),Z3860,Z6484⟩,⟨(R u71 Z1171 71),(R u99 Z2649 99),Z4991,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z338 7),Z1749,(R u126 Z3208 126),(R (R Z5605 u56 56) u120 120)⟩,⟨(R u45 Z618 45),Z2035,Z3563,Z6120⟩,⟨Z897,(R u62 Z2362 62),Z3883,Z6592⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u53 Z2731 53),(R (R Z5071 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1530 126),(R u63 (R u53 Z2839 53) 63),(R (R Z5176 u20 20) u84 84)⟩,⟨(R u65 Z430 65),Z1836,Z3333,Z5715⟩,⟨(R u16 (R u7 Z710 7) 16),Z2149,Z3710,(R Z6256 u28 28)⟩,⟨Z1080,(R u57 Z2509 57),Z4838,(R Z7643 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1602 u91 91) u127 127),(R u121 Z2962 121),Z5266⟩,⟨(R Z487 u90 90),Z1950,Z3417,(R (R Z5844 u56 56) u120 120)⟩,⟨(R u16 Z768 16),Z2254,Z3801,Z6408⟩,⟨(R u7 Z1141 7),Z2598,Z4968,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z296 u69 69),(R u65 Z1695 65),(R Z3118 u108 108),Z5525⟩,⟨(R u16 Z557 16),(R u7 Z1997 7),Z3501,(R Z6020 u68 68)⟩,⟨(R u65 Z845 65),(R u45 Z2306 45),Z3866,Z6512⟩,⟨Z1182,Z2668,Z5005,Z1182⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z1754,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5632⟩,⟨(R (R Z647 u69 69) u109 109),Z2078,Z3569,(R Z6156 u108 108)⟩,⟨(R (R Z940 u3 3) u20 20),(R u62 Z2368 62),Z4741,Z6664⟩,⟨Z1439,(R (R u53 Z2741 53) u61 61),(R (R Z5116 u20 20) u84 84),Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z1542 126),(R (R (R Z2875 u117 117) u120 120) u127 127),Z5224⟩,⟨(R u26 Z450 26),Z1871,Z3351,Z5736⟩,⟨(R u7 Z719 7),(R Z2159 u58 58),Z3733,Z6276⟩,⟨Z1105,(R u57 (R u53 Z2525 53) 57),Z4862,(R Z7787 u108 108)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1606,(R u126 (R u121 Z2996 121) 126),Z5293⟩,⟨Z493,Z1962,Z3428,(R Z5956 u68 68)⟩,⟨(R u16 Z777 16),Z2258,Z3830,(R Z6436 u108 108)⟩,⟨(R u7 Z1148 7),Z2610,(R (R Z4976 u56 56) u120 120),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1723,(R u62 Z3191 62),(R (R Z5548 u56 56) u120 120)⟩,⟨(R (R (R Z594 u68 68) u80 80) u108 108),(R u71 Z2013 71),Z3521,Z6040⟩,⟨(R u65 Z856 65),(R (R u45 Z2318 45) u61 61),Z3875,(R Z6536 u28 28)⟩,⟨(R Z1229 u84 84),Z2695,(R (R Z5018 u56 56) u120 120),(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z364 71),Z1758,(R u126 Z3303 126),(R (R Z5650 u56 56) u120 120)⟩,⟨Z652,Z2083,Z3575,Z6184⟩,⟨Z1023,(R u107 Z2434 107),Z4749,(R Z6700 u108 108)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R u62 (R u53 Z2780 53) 62),(R (R Z5122 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z1557 63),(R u121 Z2954 121),Z5248⟩,⟨Z462,(R (R Z1919 u69 69) u109 109),Z3373,Z5768⟩,⟨(R u71 Z742 71),(R (R Z2185 u108 108) u110 110),Z3756,Z6352⟩,⟨Z1126,(R u121 Z2547 121),(R (R Z4908 u20 20) u84 84),Z7795⟩⟩,⟨⟨(R Z268 u5 5),(R Z1655 u80 80),(R u121 (R u107 Z3058 107) 121),(R (R Z5310 u56 56) u120 120)⟩,⟨(R (R Z540 u67 67) u91 91),(R Z1974 u110 110),Z3454,(R Z5976 u68 68)⟩,⟨(R u16 Z783 16),Z2262,Z3841,(R Z6456 u28 28)⟩,⟨(R u71 Z1163 71),Z2620,Z4984,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1741,(R u126 Z3199 126),(R (R Z5584 u56 56) u120 120)⟩,⟨Z605,(R u99 (R u71 Z2021 71) 99),Z3545,Z6080⟩,⟨(R u26 Z873 26),(R u62 (R u45 Z2354 45) 62),Z3879,Z6572⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z2717 u84 84) u120 120),(R (R Z5063 u20 20) u84 84),(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u1 Z392 1),(R u107 (R u99 Z1799 99) 107),Z3318,Z5666⟩,⟨Z683,(R u121 Z2117 121),Z3596,Z6212⟩,⟨Z1054,(R u16 Z2461 16),Z4774,(R (R Z6760 u68 68) u108 108)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u62 Z2792 62),(R (R Z5138 u20 20) u84 84),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1496,Z2825,(R (R Z5172 u20 20) u84 84)⟩,⟨(R u65 Z421 65),Z1832,Z3324,Z5710⟩,⟨(R (R Z704 u80 80) u110 110),Z2140,Z3675,Z6244⟩,⟨Z1076,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z4823 u56 56) u120 120),(R Z7366 u108 108)⟩⟩,⟨⟨(R u65 Z66 65),Z1581,(R u121 Z2959 121),Z5261⟩,⟨Z479,Z1945,Z3386,(R (R Z5780 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R u107 (R u99 Z2233 99) 107),Z3780,Z6392⟩,⟨(R u7 Z1135 7),(R Z2582 u58 58),Z4926,(R u7 Z1135 7)⟩⟩,⟨⟨Z293,(R u99 (R u65 Z1689 65) 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5518 u56 56) u120 120)⟩,⟨(R u16 Z551 16),(R u7 Z1987 7),Z3472,(R Z6008 u68 68)⟩,⟨(R u1 Z827 1),(R u45 Z2300 45),Z3861,Z6492⟩,⟨(R u71 Z1172 71),(R u99 Z2658 99),Z4992,(R u71 Z1172 71)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z1750,(R u126 (R Z3210 u110 110) 126),Z5610⟩,⟨(R Z620 u5 5),Z2058,Z3564,Z6124⟩,⟨Z909,(R u62 Z2364 62),Z3885,Z6600⟩,⟨(R u27 Z1358 27),(R u53 Z2735 53),(R (R Z5102 u20 20) u84 84),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z1535 126),(R u63 (R u53 Z2840 53) 63),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z431 65),(R u99 Z1845 99),Z3337,Z5732⟩,⟨(R u16 (R u7 Z713 7) 16),Z2151,Z3713,Z6260⟩,⟨Z1089,(R u57 (R u53 Z2512 53) 57),Z4843,Z7659⟩⟩,⟨⟨(R u65 Z70 65),(R Z1603 u127 127),(R u121 Z2963 121),Z5270⟩,⟨(R Z489 u90 90),Z1951,Z3422,Z5845⟩,⟨(R u16 Z771 16),Z2255,Z3803,(R Z6412 u28 28)⟩,⟨(R u7 Z1143 7),Z2602,Z4969,(R u7 Z1143 7)⟩⟩,⟨⟨(R Z298 u69 69),(R u99 (R u65 Z1698 65) 99),(R Z3120 u108 108),(R (R Z5529 u56 56) u120 120)⟩,⟨(R u16 Z559 16),(R u71 Z2007 71),Z3505,(R Z6024 u68 68)⟩,⟨(R u65 Z847 65),(R u45 Z2310 45),Z3868,Z6516⟩,⟨(R Z1203 u20 20),Z2674,(R (R Z5009 u56 56) u120 120),(R Z1203 u20 20)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z1755,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5635 u56 56) u120 120)⟩,⟨(R (R Z649 u69 69) u109 109),(R Z2079 u120 120),Z3570,Z6168⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2401,Z4744,Z6672⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R u53 Z2744 53) u61 61),(R (R Z5117 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z1546 126),(R (R Z2877 u117 117) u127 127),Z5237⟩,⟨(R u26 Z452 26),(R u45 Z1876 45),Z3352,(R (R Z5740 u56 56) u120 120)⟩,⟨(R u7 Z720 7),(R Z2161 u58 58),Z3735,(R Z6280 u108 108)⟩,⟨Z1108,(R u121 Z2535 121),(R (R Z4865 u56 56) u120 120),Z7788⟩⟩,⟨⟨(R (R Z166 u3 3) u20 20),(R u16 Z1614 16),(R u126 (R u121 Z2997 121) 126),(R (R Z5295 u56 56) u120 120)⟩,⟨(R (R Z515 u3 3) u43 43),Z1963,Z3443,(R Z5960 u68 68)⟩,⟨(R u16 Z778 16),Z2259,Z3833,Z6440⟩,⟨(R u7 Z1149 7),Z2611,Z4979,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1726,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5569 u56 56) u120 120)⟩,⟨(R (R Z595 u80 80) u108 108),(R u99 (R u71 Z2016 71) 99),Z3524,Z6052⟩,⟨Z859,(R (R u45 Z2319 45) u61 61),Z3876,(R Z6548 u28 28)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2700,(R (R Z5039 u56 56) u120 120),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z1761,(R u126 Z3306 126),Z5653⟩,⟨(R u16 Z653 16),(R u57 (R u45 Z2089 45) 57),Z3579,Z6188⟩,⟨(R u53 Z1032 53),(R (R Z2451 u109 109) u127 127),(R (R (R (R Z4765 u20 20) u56 56) u84 84) u120 120),Z6708⟩,⟨Z1447,(R u62 (R u53 Z2781 53) 62),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u27 Z1558 27),(R u121 Z2955 121),Z5251⟩,⟨Z467,(R (R (R Z1921 u69 69) u109 109) u117 117),Z3376,(R (R Z5771 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R Z2187 u110 110),Z3762,Z6356⟩,⟨Z1127,(R u121 Z2548 121),(R (R Z4910 u20 20) u84 84),Z1127⟩⟩,⟨⟨(R Z269 u5 5),(R Z1656 u80 80),Z3071,Z5509⟩,⟨Z546,(R Z1975 u110 110),Z3456,(R Z5980 u68 68)⟩,⟨Z811,(R Z2264 u43 43),Z3854,Z6460⟩,⟨(R u71 Z1165 71),Z2626,Z4985,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1743,(R u126 Z3201 126),(R (R Z5595 u56 56) u120 120)⟩,⟨(R u45 Z606 45),(R u99 (R u71 Z2022 71) 99),Z3547,Z6092⟩,⟨(R u26 Z881 26),(R u62 (R u45 Z2356 45) 62),Z3880,Z6580⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u53 Z2725 53),(R (R Z5066 u20 20) u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z396 1),(R u107 (R u99 Z1805 99) 107),Z3319,(R (R Z5690 u56 56) u120 120)⟩,⟨(R (R Z700 u80 80) u110 110),(R u121 Z2119 121),Z3615,(R Z6220 u108 108)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u16 Z2463 16),Z4777,(R (R Z6839 u28 28) u68 68)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u126 Z2815 126),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1497,(R u63 (R u53 Z2836 53) 63),(R (R Z5173 u20 20) u84 84)⟩,⟨(R u65 Z422 65),Z1833,Z3325,Z5711⟩,⟨Z705,Z2141,Z3677,Z6248⟩,⟨Z1077,(R (R (R Z2506 u80 80) u108 108) u110 110),Z4828,Z7538⟩⟩,⟨⟨(R u65 Z67 65),Z1582,(R u121 Z2960 121),Z5262⟩,⟨Z481,Z1948,Z3388,(R (R Z5786 u56 56) u120 120)⟩,⟨(R Z754 u80 80),(R (R u107 Z2238 107) u108 108),Z3782,Z6400⟩,⟨(R u7 Z1137 7),(R Z2585 u58 58),Z4966,(R u7 Z1137 7)⟩⟩,⟨⟨(R Z294 u69 69),(R u65 Z1692 65),Z3102,Z5519⟩,⟨(R u16 Z553 16),(R u7 Z1992 7),Z3493,(R Z6012 u68 68)⟩,⟨(R u65 Z840 65),(R u45 Z2302 45),Z3863,Z6500⟩,⟨(R u71 Z1174 71),Z2661,(R (R Z4999 u56 56) u120 120),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1752,(R u63 Z3231 63),Z5611⟩,⟨Z628,Z2067,Z3566,Z6136⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 Z2365 62),Z3886,Z6628⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u53 Z2738 53),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u126 Z1536 126),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z440,(R u99 Z1847 99),Z3339,Z5733⟩,⟨(R u16 (R u7 Z714 7) 16),Z2154,Z3715,Z6264⟩,⟨(R Z1101 u30 30),(R u57 (R u53 Z2518 53) 57),Z4849,(R (R Z7755 u28 28) u108 108)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1604 u91 91) u127 127),(R u121 Z2964 121),Z5271⟩,⟨(R Z490 u90 90),Z1954,Z3425,(R (R Z5850 u56 56) u120 120)⟩,⟨(R u16 Z772 16),Z2256,Z3806,Z6416⟩,⟨(R u7 Z1145 7),Z2607,Z4972,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u65 Z1704 65),(R Z3121 u108 108),Z5530⟩,⟨(R u16 Z564 16),(R u99 (R u71 Z2010 71) 99),Z3517,(R Z6028 u68 68)⟩,⟨(R u65 Z849 65),(R u45 Z2313 45),Z3873,Z6524⟩,⟨(R (R Z1205 u20 20) u56 56),Z2680,Z5014,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z1756,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5638⟩,⟨(R (R Z650 u69 69) u109 109),(R Z2080 u120 120),Z3572,Z6172⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u63 (R u45 Z2404 45) 63),Z4745,Z6680⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2772,(R (R Z5120 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,(R u57 Z2945 57),(R (R Z5244 u56 56) u120 120)⟩,⟨(R u26 Z456 26),(R u53 (R u45 Z1879 45) 53),Z3353,(R (R Z5744 u56 56) u120 120)⟩,⟨(R u7 Z722 7),(R Z2162 u58 58),Z3737,Z6284⟩,⟨Z1114,(R u121 Z2541 121),(R (R Z4891 u56 56) u120 120),(R Z7791 u108 108)⟩⟩,⟨⟨Z247,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3046 121),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u107 Z523 107),Z1966,Z3445,(R Z5964 u68 68)⟩,⟨(R u16 Z779 16),Z2260,Z3835,Z6448⟩,⟨(R u71 Z1158 71),Z2612,Z4980,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1729,(R u126 Z3195 126),Z5570⟩,⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R u71 Z2018 71),Z3531,Z6060⟩,⟨Z864,(R (R u45 Z2320 45) u61 61),Z3877,(R Z6560 u28 28)⟩,⟨(R u121 Z1279 121),Z2706,(R (R Z5044 u56 56) u120 120),(R u121 Z1279 121)⟩⟩,⟨⟨Z387,(R u107 (R u99 Z1793 99) 107),(R (R Z3315 u120 120) u127 127),Z5656⟩,⟨(R u16 Z654 16),(R u57 (R u45 Z2102 45) 57),Z3589,Z6192⟩,⟨(R Z1044 u5 5),Z2454,Z4771,(R Z6731 u68 68)⟩,⟨Z1461,(R u62 Z2789 62),(R (R Z5128 u20 20) u84 84),Z1461⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 (R u27 Z1560 27) 63),(R u121 Z2956 121),(R (R Z5255 u56 56) u120 120)⟩,⟨Z470,(R (R (R Z1923 u69 69) u109 109) u117 117),Z3382,Z5772⟩,⟨(R u71 Z746 71),(R (R Z2188 u108 108) u110 110),Z3763,(R Z6364 u28 28)⟩,⟨Z1128,Z2560,(R (R Z4911 u20 20) u84 84),Z1128⟩⟩,⟨⟨(R Z270 u5 5),(R Z1658 u80 80),(R (R (R Z3092 u58 58) u59 59) u64 64),Z5510⟩,⟨(R u16 Z547 16),(R Z1976 u110 110),Z3469,(R Z5984 u68 68)⟩,⟨(R u1 Z814 1),(R Z2267 u43 43),Z3858,Z6472⟩,⟨(R u71 Z1167 71),(R u99 Z2642 99),(R (R Z4988 u56 56) u120 120),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1744,(R u126 Z3203 126),Z5598⟩,⟨(R u45 Z609 45),(R u71 Z2023 71),Z3548,Z6100⟩,⟨(R u26 Z882 26),(R u62 (R u45 Z2358 45) 62),Z3881,Z6584⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u53 Z2726 53),(R (R Z5068 u20 20) u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R u107 (R u99 Z1808 99) 107),Z3321,Z5691⟩,⟨(R (R Z701 u80 80) u110 110),(R u121 (R u107 Z2123 107) 121),Z3616,Z6224⟩,⟨(R (R Z1073 u69 69) u117 117),(R u16 Z2472 16),Z4779,(R Z7049 u108 108)⟩,⟨Z1487,(R u126 Z2816 126),(R (R Z5146 u20 20) u84 84),Z1487⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14806 ok14806)
