import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s28942 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105562176487476) (lf 286739) (lf 286739)) (node (lf 3691307043) (lf 8486403079600620503068) (lf 3691307043) (lf 3691307043)) (node (lf 8634058124478226456714) (lf 8486511185782886891584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108019663920054450) (lf 7305604289999667413014) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 253969) (lf 981894678989979720) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1008900880974118956) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1026940568519524436) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 7231916398394055458848) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 85767544340504) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184567) (lf 126450682986548) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 134705745002532) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 891813893100847152) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 123151745450008) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 882806691430170636) (lf 136904835916005) (lf 136904835916005)) (lf 9328558104))) (node (node (node (lf 1597603) (lf 128649974415371) (lf 1597603) (lf 1597603)) (node (lf 162730942447652) (lf 1035913683047989276) (lf 162730942447652) (lf 162730942447652)) (node (lf 5302214727) (lf 1026930672914825288) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7231871356900223533078) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1117004867103031372) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 8486511174787770613804) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1053962166686400598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 7969741127546529169444) (lf 3244321) (lf 3244321))) (node (node (lf 2214797333) (lf 1008900880973791256) (lf 2214797333) (lf 2214797333)) (node (lf 12550824091) (lf 1053965465221333044) (lf 12550824091) (lf 12550824091)) (node (lf 6913040483) (lf 134703463465030) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 127556503666756) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293657) (lf 1035953265466703896) (lf 53330676293657) (lf 53330676293657)) (node (lf 918844288368394372) (lf 9150485882748046737466) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407546245323) (lf 8781325800401094754324) (lf 131407546245323) (lf 131407546245323)) (lf 125353386082328))) (node (node (node (lf 13221666949) (lf 864793387331960843) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1116987273641361452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893214409) (lf 8634085142770878251080) (lf 13893214409) (lf 13893214409)) (node (lf 16577847519) (lf 1071957876451164182) (lf 16577847519) (lf 16577847519))) (node (node (lf 1319057) (lf 119856096297046) (lf 1319057) (lf 1319057)) (node (lf 3691421747) (lf 1116992771199516724) (lf 3691421747) (lf 3691421747)) (node (lf 16644776136) (lf 9150639022727563657306) (lf 16644776136) (lf 16644776136)) (node (lf 3522861) (lf 1044943976207532068) (lf 3522861) (lf 3522861))) (node (node (lf 8043492070650799079562) (lf 128649974415384) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550856863) (lf 8412580088802280210486) (lf 12550856863) (lf 12550856863)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 2885984291) (lf 85767544537116) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 9150566947541339553850) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906480301) (lf 7305649324896429572116) (lf 15906480301) (lf 15906480301)) (lf 85770967351324))) (node (node (node (lf 1155085) (lf 918839882200645643) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8412580083304722071596) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 8412697194487219961932) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 7453250302382673575962) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 1035951066443415563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396146124410372118) (lf 109956800512052) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 745557) (lf 1103478675795738646) (lf 745557) (lf 745557)) (node (lf 3350935) (lf 7969876236634862157862) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 1026926274868150296) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953460897) (lf 1026920777310175286) (lf 12953460897) (lf 12953460897)) (node (lf 131407277777123) (lf 7231844329804901122060) (lf 131407277777123) (lf 131407277777123)) (lf 3424633)) (node (node (lf 55528894275619) (lf 7379535384781250838556) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874296258756) (lf 8265060184905422045248) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974947) (lf 882806691967041556) (lf 974947) (lf 974947)) (lf 900814492534374444)))) (node (node (node (node (lf 1138821) (lf 112155286732811) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 8043699236229295472668) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 9150639008433912496192) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7305631311597431685142) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 1035937874786959432) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1116987273641623596) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 1026943867054456916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 882806692772347936) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044239291965458) (lf 1035913683047514136) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16644513974) (lf 123151745466420) (lf 16644513974) (lf 16644513974)) (node (lf 1008928926708908190) (lf 1103490771497566246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391829) (lf 7969876242132420296752) (lf 3391829) (lf 3391829))) (node (node (lf 1319071) (lf 136347495596056) (lf 1319071) (lf 1319071)) (node (lf 46734412161093) (lf 7527136375461634375738) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 7969885229540465754124) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 105562176487448))) (node (node (node (lf 172037) (lf 864791188308672523) (lf 172037) (lf 172037)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 981894675970048072) (lf 7449731143) (lf 7449731143)) (node (lf 25233924184) (lf 6494019608349008805910) (lf 25233924184) (lf 25233924184))) (node (node (lf 7600842271574581133446) (lf 119852807913483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 9150611975841031946284) (lf 4362477613) (lf 4362477613)) (node (lf 48933972287513) (lf 1053965465221333078) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424553) (lf 7969759141945038684196) (lf 3424553) (lf 3424553))) (node (node (lf 10330573015638421454868) (lf 1116987273641295896) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12685107373) (lf 1117019159478976564) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 134706147819630) (lf 15504023779) (lf 15504023779)) (node (lf 3539297) (lf 127556637884486) (lf 3539297) (lf 3539297))) (node (node (lf 106113677910173) (lf 7379472334386467536924) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878649892996) (lf 8412634134196832010298) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407411765419) (lf 7969687075554907602964) (lf 131407411765419) (lf 131407411765419)) (lf 128649974185995))) (node (node (node (lf 1630343) (lf 102263641767994) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 819749695953223724) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963857) (lf 9150620998433449492552) (lf 13758963857) (lf 13758963857)) (node (lf 16510730462) (lf 7969903249436533407766) (lf 16510730462) (lf 16510730462))) (node (node (lf 1812111379) (lf 126450683002891) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1008908577555300404) (lf 12550856883) (lf 12550856883)) (node (lf 6107586635) (lf 9150621011627589025888) (lf 6107586635) (lf 6107586635)) (node (lf 3473717) (lf 7453277330577507614758) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 100061329932312) (lf 1286173) (lf 1286173)) (node (lf 1499311) (lf 8043681236124437119030) (lf 1499311) (lf 1499311)) (node (lf 130307766132933) (lf 6124994649384040972300) (lf 130307766132933) (lf 130307766132933)) (lf 3408241)) (node (node (lf 11476967587) (lf 1026906483658752028) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 9150593969139103825978) (lf 4899528773) (lf 4899528773)) (node (lf 61030076833839) (lf 828753600833699860) (lf 61030076833839) (lf 61030076833839)) (lf 85771235803164))) (node (node (node (lf 81000834017446539126980612) (lf 105558888153099) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 900814489246040108) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 8412724216084984234060) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7969885237237047148570) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 1053967666190827620) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396180759362191382) (lf 1026930672914726964) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 794701) (lf 134705744887830) (lf 794701) (lf 794701)) (node (lf 3473729) (lf 1044943976341749798) (lf 3473729) (lf 3473729))) (node (node (lf 103914654638221) (lf 109956800512024) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 981884780365398070) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805324288199) (lf 7969732107153134878732) (lf 135805324288199) (lf 135805324288199)) (lf 3539321)) (node (node (lf 29140078338053) (lf 8264979100320919928860) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 1026926274868314176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 127555698065428) (lf 679987) (lf 679987)) (lf 94567060373548)))) (node (node (node (node (lf 1204359) (lf 9060401204) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 981870486714220572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 8265060189303468556360) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 6272631657866327261206) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 112159246417996) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 1035922479141011500) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 1035953265466703956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 127555698163744) (lf 3490073) (lf 3490073))) (node (node (lf 100066162565254) (lf 819749693805658136) (lf 100066162565254) (lf 100066162565254)) (node (lf 172627285393450) (lf 136347495612468) (lf 172627285393450) (lf 172627285393450)) (node (lf 6510288929) (lf 1103503965905731626) (lf 6510288929) (lf 6510288929)) (node (lf 3408215) (lf 8191246178216592326704) (lf 3408215) (lf 3408215))) (node (node (lf 14966579355) (lf 126450683002904) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 7527172404258653405242) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080077512) (lf 6272568606372032331796) (lf 136355080077512) (lf 136355080077512)) (lf 112155286503435))) (node (node (node (lf 2483134469) (lf 100064886947894) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 9150620974244193681436) (lf 129204227498147) (lf 129204227498147)) (node (lf 1827023) (lf 1053952271081717832) (lf 1827023) (lf 1827023)) (node (lf 1121531563521933528) (lf 7969786155846221561878) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473613) (lf 125353654517844) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 900819985864507444) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1053968763756265558) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195179) (lf 7453277329477995986980) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 109955995041816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 837769592020877366) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 1103500669249847366) (lf 15772475619) (lf 15772475619)) (node (lf 3457381) (lf 130857454469230) (lf 3457381) (lf 3457381))) (node (node (lf 123705863938193) (lf 8264916049926136627228) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106405347394) (lf 1026922976333430842) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1071986469458493610) (lf 828750302298767380) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85765396856843))) (node (node (node (lf 106507) (lf 1008908580172857402) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 837764094328520748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008919579920498832) (lf 1008918473160163404) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3260675) (lf 1044957169407737878) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 105558753935412) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 134702523580428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 882806693175001126) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 1116992771199516696) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369008) (lf 9150485880549023481910) (lf 21475369008) (lf 21475369008)) (node (lf 9003074085041039229092) (lf 6051225687487578062860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539313)) (node (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 900825484362317888) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 1044926382947483668) (lf 16040943791) (lf 16040943791)) (lf 1026906483658555403))) (node (node (node (lf 112711552868493) (lf 1035933476472012864) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 8486403088396713525292) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933397) (lf 9150621000632472748108) (lf 5704933397) (lf 5704933397)) (node (lf 3293453) (lf 6494001599448057430048) (lf 3293453) (lf 3293453))) (node (node (lf 83418980732527781374738436) (lf 1117019160754192486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639127) (lf 112155958018100) (lf 12416639127) (lf 12416639127)) (node (lf 630813) (lf 134705744969760) (lf 630813) (lf 630813)) (node (lf 3227973) (lf 7969786166841337839658) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413228684) (lf 1053952271081603096) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5570601027) (lf 1116992771199778870) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941351) (lf 828755799320117260) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 94569074278532) (lf 8043645193033766928412) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 981890277923536960) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 7969885233938512265236) (lf 2007251) (lf 2007251)) (lf 981879285827190828)))) (node (node (node (node (lf 1335435) (lf 119852807651339) (lf 1335435) (lf 1335435)) (node (lf 3288653861) (lf 1053928081825890332) (lf 3288653861) (lf 3288653861)) (node (lf 13758931085) (lf 9150503904843137646664) (lf 13758931085) (lf 13758931085)) (node (lf 16712130743) (lf 7969732112650693017622) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 1026932871938015243) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 1117021358502264916) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 1044953871543894048) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346069) (lf 918828887084204056) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107371) (lf 1053962166686400564) (lf 12685107371) (lf 12685107371)) (node (lf 15101321377) (lf 1103490772168654896) (lf 15101321377) (lf 15101321377)) (node (lf 3277145) (lf 1044953872617635888) (lf 3277145) (lf 3277145))) (node (node (lf 1318945) (lf 1035947767908483096) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8265042167208377647162) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545429098538) (lf 7305586274501646270484) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060401176))) (node (node (node (lf 10000375941) (lf 1008906381149601846) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 94563771777068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 8486484168583169130568) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 891813891356016662) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 136348502523988) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 981884780365135924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103972048106303450790821912) (lf 8634085152666482901082) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375405) (lf 891813892295540772) (lf 3375405) (lf 3375405))) (node (node (lf 120407060603027) (lf 119852807651352) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581239) (lf 7379562420672666271798) (lf 1581239) (lf 1581239)) (node (lf 15772442787) (lf 6051198665889813790732) (lf 15772442787) (lf 15772442787)) (node (lf 3424615) (lf 1044953873959813188) (lf 3424615) (lf 3424615))) (node (node (lf 1008894837821505680) (lf 837755296490618908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 981886979388653626) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726093) (lf 1044923084412551188) (lf 15906726093) (lf 15906726093)) (lf 837755296490422283))) (node (node (node (lf 1155211) (lf 1035930175722176523) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 864785692092792876) (lf 97318390292645) (lf 97318390292645)) (node (lf 123158994157712) (lf 1117004865827668044) (lf 123158994157712) (lf 123158994157712)) (node (lf 3514795) (lf 7969714100451206758426) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 1117012562409111563) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1035933474257109044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244826) (lf 1103489670777962516) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803))) (node (node (lf 2214830093) (lf 1116994970222805016) (lf 2214830093) (lf 2214830093)) (node (lf 12953559217) (lf 8633995060882726027318) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 7231817308207136849932) (lf 1892455) (lf 1892455)) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 819740899860201500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 8486403099391829803072) (lf 14564270277) (lf 14564270277)) (node (lf 3014766) (lf 828759098391920660) (lf 3014766) (lf 3014766)) (lf 819749693805658123))) (node (node (node (lf 6346382602072256233604) (lf 109956800512011) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8043699245025388494892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704818709) (lf 126450683002964) (lf 5704818709) (lf 5704818709)) (node (lf 3244303) (lf 7969741125347505913888) (lf 3244303) (lf 3244303))) (node (node (lf 10000416900) (lf 837755296490422296) (lf 10000416900) (lf 10000416900)) (node (lf 12282388631) (lf 5772050484) (lf 12282388631) (lf 12282388631)) (node (lf 105784551419033653416149022) (lf 1103489671851704356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 127555698245674) (lf 3227975) (lf 3227975))) (node (node (lf 2214846491) (lf 1053954470104891416) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 7305703363693911605260) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85771235328024)) (node (node (lf 1026915284114751620) (lf 900805693153017884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 8486484164185122619456) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023603) (lf 1044953870738587668) (lf 2023603) (lf 2023603)) (lf 100064618266676))))) (node (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 3691372583) (lf 8633977032190565351452) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478159274122) (lf 8634085138372831739968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040053) (lf 6125039690877872898070) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 981894679258415176) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1026915279752036396) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 1035947767908483156) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 7305703374689027883040) (lf 3277077) (lf 3277077))) (node (node (lf 47832446984211) (lf 85767678558232) (lf 47832446984211) (lf 47832446984211)) (node (lf 12886417590) (lf 128649974677556) (lf 12886417590) (lf 12886417590)) (node (lf 15101321375) (lf 1103512761596231716) (lf 15101321375) (lf 15101321375)) (node (lf 3244363) (lf 972878686393663536) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 125351037141016) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 891813890684928012) (lf 128108608659657) (lf 128108608659657)) (lf 100064618266648))) (node (node (node (lf 7158066364012550996100) (lf 128652189450292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8265123215508996046876) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1035937872303784008) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 7969741119849947774998) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433759) (lf 9060401236) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 8634085127377715462188) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769429) (lf 1117012562409111638) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 1044926384021225508) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233365) (lf 1026915279751708696) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550758555) (lf 1117015860944044084) (lf 12550758555) (lf 12550758555)) (node (lf 7181475939) (lf 134704671424600) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 1117019159478976536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412634141899923931268) (lf 918836584202731578) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407546245291) (lf 828747003763834900) (lf 131407546245291) (lf 131407546245291)) (lf 125351036649483))) (node (node (node (lf 13221798021) (lf 900822189384204346) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 7084369473998944649260) (lf 1417261) (lf 1417261)) (node (lf 15101190349) (lf 9150593976835685220424) (lf 15101190349) (lf 15101190349)) (node (lf 2023663) (lf 7969876227838769135638) (lf 2023663) (lf 2023663))) (node (node (lf 1450129) (lf 123154362794070) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 900822184887795764) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 8486529217773582450784) (lf 136354476007624) (lf 136354476007624)) (node (lf 3375413) (lf 828755801064947750) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539944263818) (lf 136347495333912) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532087) (lf 7527172402059630149686) (lf 1532087) (lf 1532087)) (node (lf 195719848296484) (lf 7969660049559096819724) (lf 195719848296484) (lf 195719848296484)) (lf 3539307)) (node (node (lf 2886000675) (lf 85767678754844) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 8412724206189379584058) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1067481769849749676) (lf 7969732111551181389844) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 85767544340491))) (node (node (node (lf 42334217805837) (lf 105562176651328) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 9150449846254446313516) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 8486484170782192386124) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 891813891624452122) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 1053965467167572064) (lf 1220629) (lf 1220629)) (node (lf 1396180759362289702) (lf 109956934729780) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 745549) (lf 134702523662358) (lf 745549) (lf 745549)) (node (lf 3375425) (lf 8191237165519779430438) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186381) (lf 1053947873035026456) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 1035927976699134006) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643271) (lf 7305631306099873546252) (lf 128108608643271) (lf 128108608643271)) (lf 3449251)) (node (node (lf 3557138469) (lf 7527109337371195686940) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 105558888316992) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 891813891221798932) (lf 974899) (lf 974899)) (lf 900814492802809900)))) (node (node (node (node (lf 1204357) (lf 9060384820) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 8265060165114212745244) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167947789) (lf 918844280784126024) (lf 5167947789) (lf 5167947789)) (node (lf 8121147479) (lf 7969714098252183502870) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105864873607178) (lf 1053952273028038728) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449468967) (lf 981879282807259180) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 891813892027105312) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 1053928081825431576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 125351037157428) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 134705745018918) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 8191237171017337569328) (lf 3473749) (lf 3473749))) (node (node (lf 14966595743) (lf 119852807929880) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 864793388674187322) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 5903633724897170210836) (lf 136355080093924) (lf 136355080093924)) (lf 105557411430411))) (node (node (node (lf 303109) (lf 900819990092513334) (lf 303109) (lf 303109)) (node (lf 90068884532267570048622602) (lf 8486511165991677591580) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1008916274136924232) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 7969759134248457289750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 123154362794068) (lf 1187857) (lf 1187857)) (node (lf 532529) (lf 9150620983040286703660) (lf 532529) (lf 532529)) (node (lf 66526426865689) (lf 1117015860944044118) (lf 66526426865689) (lf 66526426865689)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 100059182432280) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1117021358502264884) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 1103490773510832196) (lf 15772459235) (lf 15772459235)) (node (lf 3375461) (lf 127556906319946) (lf 3375461) (lf 3375461))) (node (node (lf 123705863954589) (lf 7527046286976412385308) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 102260353433658) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 1044919785877618708) (lf 129207851638955) (lf 129207851638955)) (lf 136348502523928))) (node (node (node (lf 598041) (lf 102260219002891) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 8043600165833586163756) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 9150639012831959007304) (lf 15101173905) (lf 15101173905)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 136348502523990) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 1053944574500094004) (lf 12282388643) (lf 12282388643)) (node (lf 6107521051) (lf 9150639026026098540640) (lf 6107521051) (lf 6107521051)) (node (lf 3522869) (lf 7969786164642314584102) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 981884780365135896) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499295) (lf 8265042165009354391606) (lf 1499295) (lf 1499295)) (node (lf 128108474179749) (lf 6272568601973985820684) (lf 128108474179749) (lf 128108474179749)) (lf 3441009)) (node (node (lf 12013838499) (lf 1035913683047710748) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 9150620990736868098106) (lf 5973286983) (lf 5973286983)) (node (lf 16040943847) (lf 7305658332095684329492) (lf 16040943847) (lf 16040943847)) (lf 981870489734168604))) (node (node (node (lf 86321394720901) (lf 1008911878707740736) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577765) (lf 8043681230626878980140) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860928987282) (lf 8486511192379956658252) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195149) (lf 6125057710773940551712) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 1053968763756265483) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639155) (lf 1035937872303685684) (lf 12416639155) (lf 12416639155)) (node (lf 794653) (lf 1103472079396962336) (lf 794653) (lf 794653)) (node (lf 3522881) (lf 8191327237512327004198) (lf 3522881) (lf 3522881))) (node (node (lf 103914386137229) (lf 109956934729752) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 1008906378532274230) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 828753600296828940) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 55528894341157) (lf 7379562406379015110684) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1035933474257272896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 7969876226739257507860) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94563637493771)))) (node (node (node (node (lf 1335431) (lf 5771788299) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1008892084881096732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 6493992586751244533782) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 112155823800331) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1116987273641639980) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 1053967664244621396) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 1044942876427452448) (lf 3162395) (lf 3162395))) (node (node (lf 819742003734659206) (lf 837764092583575576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 172627285393434) (lf 1008926169741606964) (lf 172627285393434) (lf 172627285393434)) (node (lf 1585320401457315872) (lf 1103512761998884906) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490135) (lf 1044943977012838448) (lf 3490135) (lf 3490135))) (node (node (lf 1302679) (lf 128649974693912) (lf 1302679) (lf 1302679)) (node (lf 97926681079912863791333380) (lf 900822185693216826) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 6493929535256949604372) (lf 1925227) (lf 1925227)) (lf 9060384792))) (node (node (node (lf 4630618117) (lf 100064618528822) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 864785690750517292) (lf 129205167038635) (lf 129205167038635)) (node (lf 1958095) (lf 1117002666804428872) (lf 1958095) (lf 1958095)) (node (lf 1121531563521933496) (lf 8191147084731138834454) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270353) (lf 126452897726548) (lf 270353) (lf 270353)) (node (lf 864788446912544912) (lf 918834384642424884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426767385) (lf 1117019159478976598) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244331) (lf 7969786163542802956324) (lf 3244331) (lf 3244331))) (node (node (lf 87421711769747) (lf 112155286732824) (lf 87421711769747) (lf 87421711769747)) (node (lf 864795044787617948) (lf 8043618185729653817398) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007363) (lf 134705745281094) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 7969885260326791331908) (lf 3539301) (lf 3539301))) (node (node (lf 123708011454621) (lf 8412490002516081475612) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504451858498) (lf 1035930175722389562) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1062978719843958954) (lf 7231844334202947633172) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85771235524636))) (node (node (node (lf 221195) (lf 1026922978682372154) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 8043618180232095678508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113263389507728) (lf 1026932871938080844) (lf 113263389507728) (lf 113263389507728)) (node (lf 3326211) (lf 828750302701420570) (lf 3326211) (lf 3326211))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 981890277923356724) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245001371) (lf 1103464382010146836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506487) (lf 891813892429758502) (lf 3506487) (lf 3506487))) (node (node (lf 1946378261) (lf 102260219002904) (lf 1946378261) (lf 1946378261)) (node (lf 21475368992) (lf 918834385179476022) (lf 21475368992) (lf 21475368992)) (node (lf 9003056068993060733092) (lf 6125012663782550487052) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)) (node (node (lf 15235080355) (lf 7379517370382741323804) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 8043681241621995257920) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911055) (lf 6494019607249497178132) (lf 16040911055) (lf 16040911055)) (lf 1116978478555529244))) (node (node (node (lf 95118293049477) (lf 1116998269764829248) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 8633977040986658373676) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385285) (lf 119852807929940) (lf 5973385285) (lf 5973385285)) (node (lf 3326221) (lf 828753601639006240) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 774704900767711256) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 981896874993221684) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366270349736509468) (lf 1103473179177041956) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3342661) (lf 1044931881982099498) (lf 3342661) (lf 3342661))) (node (node (lf 846763051944411276) (lf 1117002666804314136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 8265123229802647207990) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7453250294686092181516) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726475)) (node (node (lf 125355869642914) (lf 8265006121918684200988) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206509478091) (lf 1008911876090413120) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007219) (lf 8191246162823429537812) (lf 2007219) (lf 2007219)) (lf 981879282806915083)))) (node (node (node (node (lf 1597579) (lf 123154362794036) (lf 1597579) (lf 1597579)) (node (lf 319525) (lf 1116978477548601372) (lf 319525) (lf 319525)) (node (lf 15906480269) (lf 109956934828104) (lf 15906480269) (lf 15906480269)) (node (lf 2023655) (lf 1044925283570057238) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 1035940071326973963) (lf 1695883) (lf 1695883)) (node (lf 1433767) (lf 8634058105779951190060) (lf 1433767) (lf 1433767)) (node (lf 66526426882121) (lf 1008926169741606998) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 828753601907441700) (lf 3326235) (lf 3326235))) (node (node (lf 2214797335) (lf 94563637493784) (lf 2214797335) (lf 2214797335)) (node (lf 12685107355) (lf 1117012562409111604) (lf 12685107355) (lf 12685107355)) (node (lf 15101272225) (lf 1103500667773452336) (lf 15101272225) (lf 15101272225)) (node (lf 3178845) (lf 1071984266475061296) (lf 3178845) (lf 3178845))) (node (node (lf 35736342732825) (lf 1117012562409111576) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571875973) (lf 8412616119798322495546) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 7453160227091591118868) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 119855827861528))) (node (node (node (lf 11074117765) (lf 1026920779659116598) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 981879282806980652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 8634058121173113978952) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 972878684648833046) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 136347495596043) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 1008906378532012084) (lf 105564995960976) (lf 105564995960976)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391789) (lf 972878685588357156) (lf 3391789) (lf 3391789))) (node (node (lf 120409073885339) (lf 123151745187864) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581231) (lf 864791189650931766) (lf 1581231) (lf 1581231)) (node (lf 1876069) (lf 6124985642184786214924) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 1044953874094030918) (lf 3457383) (lf 3457383))) (node (node (lf 8265006124671624773776) (lf 864776894657495068) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927851487757353094) (lf 1008908577555529786) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906726061) (lf 6125057704176870785044) (lf 15906726061) (lf 15906726061)) (lf 837755301926486044))) (node (node (node (lf 1269899) (lf 1053944576446644282) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 864785692227010604) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1008918473160179788) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 169328347742228) (lf 1053947873035026484) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 1103490770289606676) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440955) (lf 127555698212902) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 105558753935384) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559201) (lf 100061330178102) (lf 12953559201) (lf 12953559201)) (node (lf 56631493189671) (lf 7305604284502109274124) (lf 56631493189671) (lf 56631493189671)) (lf 3252619)) (node (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 8633977051981774651456) (lf 15638012101) (lf 15638012101)) (node (lf 24696963120) (lf 7305703368091958116372) (lf 24696963120) (lf 24696963120)) (lf 837764097751072812))) (node (node (node (lf 7526974222789667537028) (lf 109960491597896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544182333624451366932) (lf 128649974693972) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260687) (lf 1044926383752790048) (lf 3260687) (lf 3260687))) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282290327) (lf 119852807913524) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195727) (lf 1103490771363348516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 7969885246033140170794) (lf 3260743) (lf 3260743))) (node (node (lf 2214846487) (lf 1117004865827602456) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 7453277316283856453644) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 94567060045848)) (node (node (lf 125355869642884) (lf 8043681221830785957916) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314768067) (lf 8634058116775067467840) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 8781623037976501747732) (lf 1859795) (lf 1859795)) (lf 100059182432267))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 109960223064116) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 6912663591) (lf 9150485866255372320796) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 9150593972437638709312) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 6493974572352735019030) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 1008916276754251848) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1035922479140995116) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1053962166686400596) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 7969786161343779700768) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856673923090) (lf 981870486713761816) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136352328261814) (lf 136347495596084) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070927) (lf 1103478676869480486) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 127555698294832) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 126450682986520) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 972878683977744396) (lf 136904835915977) (lf 136904835915977)) (lf 102263641554968))) (node (node (node (lf 1089541) (lf 136347495333899) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 8412697168098940895260) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1053952271081701448) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 8191102048734865047574) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 9328836692) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 9150593961442522431532) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332377) (lf 1026943867054456918) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 6494019616045590200356) (lf 3211559) (lf 3211559))) (node (node (lf 5972893717) (lf 1035922479140667416) (lf 5972893717) (lf 5972893717)) (node (lf 846779546229620890) (lf 1117018059967332404) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181492323) (lf 134705074077790) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 972886383511928902) (lf 3408225) (lf 3408225))) (node (node (lf 87046200935750735069642768) (lf 1117021358502264856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 8043699252721969889338) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900137643) (lf 7231817312605183361044) (lf 130307900137643) (lf 130307900137643)) (lf 126452897726488))) (node (node (node (lf 1237127) (lf 918836587625283642) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190345) (lf 9150611991234194735176) (lf 15101190345) (lf 15101190345)) (node (lf 2023647) (lf 1044942875756363798) (lf 2023647) (lf 2023647))) (node (node (lf 1204243) (lf 125353386082390) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 102260219002932) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 8634103170363527299168) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391797) (lf 828759099599880230) (lf 3391797) (lf 3391797))) (node (node (lf 8043618171440365453450) (lf 864791188308672536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532079) (lf 900819986669961270) (lf 1532079) (lf 1532079)) (node (lf 128108474425541) (lf 1044916486805815308) (lf 128108474425541) (lf 128108474425541)) (lf 3285391)) (node (node (lf 6644129827) (lf 981870486713958428) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 8486511182484352008250) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8191093040436098662420) (lf 1957999) (lf 1957999)) (lf 85771235786780))) (node (node (node (lf 80999653353768227677749252) (lf 105558753935371) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 102157552558725185994768402) (lf 8634058123372137234508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3260681) (lf 999900282681540634) (lf 3260681) (lf 3260681))) (node (node (lf 29139004465171) (lf 1117015861950873696) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396180759362289686) (lf 981894675969933364) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 745501) (lf 1103489670912180246) (lf 745501) (lf 745501)) (node (lf 3408193) (lf 1044942876830105638) (lf 3408193) (lf 3408193))) (node (node (lf 88521223348365) (lf 1116998268757737496) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 1053942375477051446) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 7969714092754625363980) (lf 131407277777095) (lf 131407277777095)) (lf 3473785)) (node (node (lf 6778363941) (lf 837755298235498524) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 981890277923520576) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 972878684514615316) (lf 811091) (lf 811091)) (lf 918828891043889196)))) (node (node (node (node (lf 1335429) (lf 5637570571) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 8412634117704157593628) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 918844280918343752) (lf 13758980293) (lf 13758980293)) (node (lf 8121147447) (lf 1044923084546768918) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1008900880974135340) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 1053965465221333076) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 972878685319921696) (lf 3326231) (lf 3326231))) (node (node (lf 86871553228934) (lf 1116978477548142616) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 126450683002932) (lf 16644571321) (lf 16644571321)) (node (lf 6510338081) (lf 1103489672254357546) (lf 6510338081) (lf 6510338081)) (node (lf 3539285) (lf 1044942877501194288) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 123151745466392) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 8043645209526441345082) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541542600) (lf 6051207677487115059220) (lf 128108541542600) (lf 128108541542600)) (lf 109960223064088))) (node (node (node (lf 565253) (lf 918834388602028086) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 8634085118581622439964) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695947) (lf 1026930672914841672) (lf 1695947) (lf 1695947)) (node (lf 136905775325369) (lf 828759098526138390) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 139277) (lf 125353386082388) (lf 139277) (lf 139277)) (node (lf 4362477585) (lf 9150638997438796218412) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769417) (lf 1035953265466703958) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522857) (lf 7231916400593078714404) (lf 3522857) (lf 3522857))) (node (node (lf 50031738724379) (lf 102258474123288) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 7379535399074901999670) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1103500669115629636) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 999917876880851032) (lf 3391845) (lf 3391845))) (node (node (lf 123708011454623) (lf 774704903452196892) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 981886979388637242) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458690250) (lf 6051252713483388846100) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 774704900767711243))) (node (node (node (lf 1188989885655154692) (lf 102263910203450) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11068262641749675245580) (lf 8264961094718503436332) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101141137) (lf 112155958083660) (lf 15101141137) (lf 15101141137)) (node (lf 3195139) (lf 1044953870872805398) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 136348770959446) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 900825483422728244) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 9150621013826612281444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 1044931881713664038) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 1008906378532012056) (lf 18143888236557) (lf 18143888236557)) (node (lf 864793395251757214) (lf 8412616117599299239990) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 130307497435301) (lf 6493929530858903093260) (lf 130307497435301) (lf 130307497435301)) (lf 3457393)) (node (node (lf 15235063971) (lf 1053928081825628188) (lf 15235063971) (lf 15235063971)) (node (lf 5973286981) (lf 7527172407557188288576) (lf 5973286981) (lf 5973286981)) (node (lf 131407411994831) (lf 7969741118750436147220) (lf 131407411994831) (lf 131407411994831)) (lf 981870486713761803))) (node (node (node (lf 95118293082253) (lf 1026926277217255488) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 8265042159511796252716) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 8634085144969901506636) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 6493992592248802672672) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 1117019160485757030) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1053952271081603124) (lf 101717107957927) (lf 101717107957927)) (node (lf 696397) (lf 1103478676466827296) (lf 696397) (lf 696397)) (node (lf 3547567) (lf 1044953871946547238) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 981894675969933336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 1026920777310191670) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 7305658327697637818380) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 125905692565667) (lf 7527136358968959959068) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1053947873035190336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 8191237155624174780436) (lf 2023669) (lf 2023669)) (lf 94567328809004)))) (node (node (node (node (lf 1597575) (lf 9328836660) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1026906483659014172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 8486421118188385828936) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040055) (lf 828752501456273430) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 981896878013235276) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 1117018059967332436) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 7969885240535582031904) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768341) (lf 864785690750451736) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 1026940568519524404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321433) (lf 134702523875376) (lf 15101321433) (lf 15101321433)) (node (lf 3539287) (lf 1044946176036126768) (lf 3539287) (lf 3539287))) (node (node (lf 14966579351) (lf 136347495612440) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 900822185827434554) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459)) (lf 5637341195))) (node (node (node (lf 2483200005) (lf 100061329932299) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 900814488306352172) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 8265123239698251857992) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 1044931880639922198) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 401425) (lf 126450682986507) (lf 401425) (lf 401425)) (node (lf 105564995961004) (lf 100061195714612) (lf 105564995961004) (lf 105564995961004)) (node (lf 103972048137830297584173128) (lf 8412724223781565628506) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260715) (lf 1044931881579446308) (lf 3260715) (lf 3260715))) (node (node (lf 102815008792731) (lf 5637570584) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953542839) (lf 8264979114614571089974) (lf 12953542839) (lf 12953542839)) (node (lf 15504007331) (lf 134705745428568) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 1044943978355015748) (lf 3359079) (lf 3359079))) (node (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511682) (lf 1053944574500307002) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1071985919098699946) (lf 7305631310497920057364) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 819740903148535836))) (node (node (node (lf 352267) (lf 1026922976333217803) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 8264979109117012951084) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123159128408208) (lf 1035940071327039564) (lf 123159128408208) (lf 123159128408208)) (node (lf 3449251) (lf 7231844337501482516506) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1053962168632688730) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 1008911876090232884) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522871) (lf 909828290939273254) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 102260353220632) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 8043699250522946633782) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 6493947545257412608012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 8265042170506912530496) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 7453250299084138692628) (lf 16040911023) (lf 16040911023)) (lf 94561490010123))) (node (node (node (lf 112711552835717) (lf 918844280247222283) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 9150485875051465343020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385237) (lf 123151745466452) (lf 5973385237) (lf 5973385237)) (node (lf 3162383) (lf 7231871362397781671968) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 85765396856856) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 1008918473160097844) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 882806693443436586) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413179532) (lf 112155823800344) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13356277955) (lf 8412697182392592056374) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 7969759128750899150860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85770966892568)) (node (node (lf 1026915284114751620) (lf 7527172387765978988572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 8265123235300205346880) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 1044943975133790228) (lf 2023651) (lf 2023651)) (lf 1026915282100977708)))) (node (node (node (node (lf 1335443) (lf 125351036878859) (lf 1335443) (lf 1335443)) (node (lf 401447) (lf 981870486714236956) (lf 401447) (lf 401447)) (node (lf 1062962225558880396) (lf 981894675970031688) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023607) (lf 6494001593950499291158) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 1053954472051294284) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 48934106505241) (lf 1026940568519524438) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233367) (lf 94563771711512) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916399648939) (lf 1026943867054456884) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709958062240) (lf 134705745100848) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211615) (lf 891820490707484740) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293661) (lf 1026943867054456856) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 8486403096093294919738) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630361895557480490) (lf 7969669061156398088212) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119856096296984))) (node (node (node (lf 13221601413) (lf 1035927978913873974) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 1008900880973856812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 9150566955237920948296) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 999900282413105174) (lf 1941693) (lf 1941693))) (node (node (lf 1187981) (lf 136348770959444) (lf 1187981) (lf 1187981)) (node (lf 105564995944592) (lf 1026920777309929524) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034163400) (lf 9150612001129799385178) (lf 15034163400) (lf 15034163400)) (node (lf 3440941) (lf 127555698196516) (lf 3440941) (lf 3440941))) (node (node (lf 120409073868947) (lf 125351036878872) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581215) (lf 8043645207327418089526) (lf 1581215) (lf 1581215)) (node (lf 195719848542276) (lf 6493920523659648335884) (lf 195719848542276) (lf 195719848542276)) (lf 3359083)) (node (node (lf 1008911880453079184) (lf 900805692213329948) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 8265123232001670463546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 6272631656766815633428) (lf 15906676941) (lf 15906676941)) (lf 900805696441352220))) (node (node (node (lf 1400971) (lf 900825487650652224) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 8043645201829859950636) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 1035940071327055948) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 7305658335394219212826) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 1026943867054456843) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1116998268757737524) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 134705744871444) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473723) (lf 1071957877524906022) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397517) (lf 105558888153112) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526449) (lf 981884780365381686) (lf 12953526449) (lf 12953526449)) (node (lf 61029808136231) (lf 7969687071156861091852) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 3557072931) (lf 8264961085922410414108) (lf 3557072931) (lf 3557072931)) (node (lf 128107668906181) (lf 918839882737614912) (lf 128107668906181) (lf 128107668906181)) (node (lf 24696963120) (lf 7969786154746709934100) (lf 24696963120) (lf 24696963120)) (lf 837764092583575563))) (node (node (node (lf 7527046280383705464964) (lf 109960223178824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 94563772039212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 136347495612500) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 7453250305681208459296) (lf 3178773) (lf 3178773))) (node (node (lf 10470203524) (lf 900805692213133336) (lf 10470203524) (lf 10470203524)) (node (lf 16577388695) (lf 123151745450036) (lf 16577388695) (lf 16577388695)) (node (lf 15101321435) (lf 1103500666968145956) (lf 15101321435) (lf 15101321435)) (node (lf 3342663) (lf 7969903260431649685546) (lf 3342663) (lf 3342663))) (node (node (lf 6375612447) (lf 5772050456) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 7969786150348663422988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 94560952975371)) (node (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 9150566950839874437184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1044957169273520148) (lf 1859763) (lf 1859763)) (lf 102263641554996))))) (node (node (node (node (node (lf 1106053) (lf 109960491499572) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109418018) (lf 918820091528314908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5167996997) (lf 9150620994035402981440) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 828750302432985110) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 1026930675263766600) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1053936877918912556) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1117012562409111636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 1044931881311010848) (lf 3211543) (lf 3211543))) (node (node (lf 10256777031044749778962) (lf 1026906483658555416) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 136352328261814) (lf 119852807929908) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 134702523793446) (lf 14967070879) (lf 14967070879)) (node (lf 3277139) (lf 7305793455477668479024) (lf 3277139) (lf 3277139))) (node (node (lf 10805829783) (lf 128649974677528) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 127555697999884) (lf 136904835899593) (lf 136904835899593)) (lf 102258473893899))) (node (node (node (lf 106501) (lf 837769595309211702) (lf 106501) (lf 106501)) (node (lf 58827831877675) (lf 9150566931048665137180) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1117002666804412488) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 1044926383081701398) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 119855827861588) (lf 1695919) (lf 1695919)) (node (lf 401453) (lf 8486529189186280128556) (lf 401453) (lf 401453)) (node (lf 66526426865737) (lf 1035951066443415638) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408169) (lf 828755800930730020) (lf 3408169) (lf 3408169))) (node (node (lf 5972959257) (lf 1053936877918584856) (lf 5972959257) (lf 5972959257)) (node (lf 12953559227) (lf 1053968763756265524) (lf 12953559227) (lf 12953559227)) (node (lf 7181459523) (lf 16443572408) (lf 7181459523) (lf 7181459523)) (node (lf 3514795) (lf 999907981276201030) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 774704901304713244) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026932878448541828) (lf 8265060181606887161914) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411962059) (lf 7305604288900155785236) (lf 131407411962059) (lf 131407411962059)) (lf 128651921014808))) (node (node (node (lf 1368199) (lf 918836583665713163) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 819749695819005996) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173961) (lf 8634112164368642523208) (lf 15101173961) (lf 15101173961)) (node (lf 1958111) (lf 8191246163922941165590) (lf 1958111) (lf 1958111))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 981886979388424244) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 7305703377987562766374) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539877081226) (lf 100061195714584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532063) (lf 900819986804178998) (lf 1532063) (lf 1532063)) (node (lf 130307497681093) (lf 6051207673089068548108) (lf 130307497681093) (lf 130307497681093)) (lf 3375473)) (node (node (lf 11208532131) (lf 1008892084880834588) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8634085135074296856634) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960551) (lf 6494001592850987663380) (lf 7449960551) (lf 7449960551)) (lf 85770967367708))) (node (node (node (lf 81000833945388945089052676) (lf 105562176667712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 900814489111822380) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 9150566957436944203852) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 127555698114586) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 1035953265466703883) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 1008916274136809524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794709) (lf 1103490770423824406) (lf 794709) (lf 794709)) (node (lf 3440961) (lf 7969885243834116915238) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638229) (lf 918844280247222296) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 1116992771199762486) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 7453223273088327909388) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)) (node (node (lf 6778429477) (lf 8043618171436002656284) (lf 6778429477) (lf 6778429477)) (node (lf 58829979623499) (lf 1008911876090396736) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 999900282278887444) (lf 811059) (lf 811059)) (lf 918828887084204043)))) (node (node (node (node (lf 1597573) (lf 9328820276) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 85767679016988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906480331) (lf 8043699260418551283784) (lf 15906480331) (lf 15906480331)) (node (lf 7986798679) (lf 6125057705276382412822) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1026915279752052780) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 1117015860944044116) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 999900283084193824) (lf 3408153) (lf 3408153))) (node (node (lf 100065692762246) (lf 94561490010136) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 128649974693940) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 1103490771766001706) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 7969885249331675054128) (lf 3359063) (lf 3359063))) (node (node (lf 1302683) (lf 125351037157400) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 8265006138411358617658) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093896) (lf 6124994653782087483412) (lf 136355080093896) (lf 136355080093896)) (lf 112159246352408))) (node (node (node (lf 1409392645) (lf 100064618512438) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 9150593952646429409308) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695943) (lf 1035937872303800392) (lf 1695943) (lf 1695943)) (node (lf 136904835801273) (lf 7231916392896497319958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731789) (lf 125351037141003) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 864791188308672564) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 1117018059967332438) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162411) (lf 7305703376888051138596) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 105557411659800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 837769591886659638) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 134705745264708) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 127557845844056) (lf 3424613) (lf 3424613))) (node (node (lf 106113677893777) (lf 8043555121041219354652) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027664488512367419458) (lf 1008908577555513402) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1071986469458690218) (lf 6125039689778361270292) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85770967089180))) (node (node (node (lf 1138699) (lf 981886979388424203) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 7379535393577343860780) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123159128408264) (lf 981896874993287244) (lf 123159128408264) (lf 123159128408264)) (node (lf 3227907) (lf 8781623039076013375510) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1026940570868416602) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 918839882200645684) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 9150639029324633423974) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408183) (lf 8781442903887011250214) (lf 3408183) (lf 3408183))) (node (node (lf 2214830107) (lf 1053942375476805656) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 8633977046484216512566) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 1044917586317459468) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3482023)) (node (node (lf 11476983971) (lf 1116978477548339228) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 900825484228100160) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 8191102047635353419796) (lf 16040943823) (lf 16040943823)) (lf 981870490002604060))) (node (node (node (lf 112710479126669) (lf 1026926274868150283) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 8412616112101741101100) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933445) (lf 9150593979034708475980) (lf 5704933445) (lf 5704933445)) (node (lf 3260685) (lf 7969732118148251156512) (lf 3260685) (lf 3260685))) (node (node (lf 83417800140907063963435012) (lf 1117019159478976523) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639143) (lf 112155823800372) (lf 12416639143) (lf 12416639143)) (node (lf 696349) (lf 134702523744288) (lf 696349) (lf 696349)) (node (lf 3195205) (lf 828759099868315690) (lf 3195205) (lf 3195205))) (node (node (lf 846764701413228692) (lf 1026930672914726936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033730115) (lf 1035927976699150390) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1044926382410612748) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 125905692565637) (lf 864776895999770652) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 1116998268757901376) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 1044942875622146068) (lf 2007267) (lf 2007267)) (lf 94567060389932)))) (node (node (node (node (lf 1204363) (lf 119855827861556) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1035913683047972892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480325) (lf 8633995070778330677320) (lf 15906480325) (lf 15906480325)) (node (lf 16712130791) (lf 7231862349700968775702) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 981896874993221643) (lf 1302667) (lf 1302667)) (node (lf 1433771) (lf 8412697176895033917484) (lf 1433771) (lf 1433771)) (node (lf 66526963769431) (lf 1117019159478976596) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 8191327234213792120864) (lf 3244315) (lf 3244315))) (node (node (lf 1677910037) (lf 900814488306286616) (lf 1677910037) (lf 1677910037)) (node (lf 1414162721943142426) (lf 1035947767908483124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 1103489672657010736) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178841) (lf 8191327243009885143088) (lf 3178841) (lf 3178841))) (node (node (lf 1826975) (lf 1026940568519524376) (lf 1826975) (lf 1826975)) (node (lf 125907840311491) (lf 8043681238323460374586) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098570) (lf 7231799298206673846292) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9328820248))) (node (node (node (lf 4630683653) (lf 981884783385329718) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 94563637559340) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 8412697192288196706376) (lf 14966972619) (lf 14966972619)) (node (lf 9187586568371679461560) (lf 882806692101259286) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288604689) (lf 128649974677515) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 100061329932340) (lf 97318457409680) (lf 97318457409680)) (node (lf 103971162662587912732344344) (lf 8486511200076538052698) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3309867) (lf 882806693040783396) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 5771788312) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581243) (lf 8412553067204515938358) (lf 1581243) (lf 1581243)) (node (lf 15772442819) (lf 134706148212846) (lf 15772442819) (lf 15772442819)) (node (lf 3408231) (lf 8191327254005001420868) (lf 3408231) (lf 3408231))) (node (node (lf 864779649745649808) (lf 819740897712701468) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007083520195) (lf 1116994970223018042) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726117) (lf 7969714097152671875092) (lf 15906726117) (lf 15906726117)) (lf 819740903416971292))) (node (node (node (lf 614411) (lf 1035930177937129530) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 7379562415175108132908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123159128375440) (lf 1053954470104957004) (lf 123159128375440) (lf 123159128375440)) (node (lf 3482023) (lf 7305631313796454940698) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 1026926274868150324) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244874) (lf 134702523645972) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359035) (lf 972878685722574886) (lf 3359035) (lf 3359035))) (node (node (lf 2214830101) (lf 981886979388424216) (lf 2214830101) (lf 2214830101)) (node (lf 12953559225) (lf 8265060179407863906358) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 828747003226963980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424627)) (node (node (lf 15235113123) (lf 819740899725983772) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 8412616123096857378880) (lf 15638012103) (lf 15638012103)) (node (lf 1076488969238724782) (lf 7969759133148945661972) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 819749699241558060))) (node (node (node (lf 112711552966797) (lf 109960223162440) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 918828887621337132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 125351037157460) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 7305658338692754096160) (lf 3211535) (lf 3211535))) (node (node (lf 10470203538) (lf 819740897712504856) (lf 10470203538) (lf 10470203538)) (node (lf 12282388647) (lf 1053954470104891444) (lf 12282388647) (lf 12282388647)) (node (lf 53332690034775) (lf 134702523777060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 891813892698193962) (lf 3211591) (lf 3211591))) (node (node (lf 1302559) (lf 1008918473160097816) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8634058111277509328950) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 7231916387398939181068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85763786211339)) (node (node (lf 125355399856260) (lf 900805693018800156) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206375243971) (lf 8412697187890150195264) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 7969903248337021779988) (lf 2023635) (lf 2023635)) (lf 1026915279751708683)))) (node (node (node (node (lf 1597587) (lf 128651921014836) (lf 1597587) (lf 1597587)) (node (lf 401445) (lf 1026906483659030556) (lf 401445) (lf 401445)) (node (lf 1695823) (lf 1008916274136907848) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 1053954470104891403) (lf 1433735) (lf 1433735)) (node (lf 1958063) (lf 8412724198492798189612) (lf 1958063) (lf 1958063)) (node (lf 66526426882073) (lf 1035947767908483158) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 7453232293481722200100) (lf 3211553) (lf 3211553))) (node (node (lf 5972893719) (lf 981879282806915096) (lf 5972893719) (lf 5972893719)) (node (lf 12550824107) (lf 1035951066443415604) (lf 12550824107) (lf 12550824107)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 972885284000301124) (lf 3244383) (lf 3244383))) (node (node (lf 35736342700049) (lf 1117015860944044056) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026932878649893058) (lf 8633977048683239768122) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407546245347) (lf 1044917586854330388) (lf 131407546245347) (lf 131407546245347)) (lf 123154362794008))) (node (node (node (lf 11074183301) (lf 1116992772206690358) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 1026915279751774252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 8412724213885960978504) (lf 16040845519) (lf 16040845519)) (node (lf 16376496316) (lf 127555698081814) (lf 16376496316) (lf 16376496316))) (node (node (lf 11879587985) (lf 119855827861590) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1053942375476805684) (lf 1466419) (lf 1466419)) (node (lf 16644833497) (lf 9150621008329054142554) (lf 16644833497) (lf 16644833497)) (node (lf 3457325) (lf 7305793448880598712356) (lf 3457325) (lf 3457325))) (node (node (lf 6862900449933387776138) (lf 126450682724376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550856879) (lf 8265006136212335362102) (lf 12550856879) (lf 12550856879)) (node (lf 195719848542244) (lf 828743704692031500) (lf 195719848542244) (lf 195719848542244)) (lf 3391851)) (node (node (lf 1335331) (lf 918820090991247388) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 8412697184591615311930) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676909) (lf 6493992585651732906004) (lf 15906676909) (lf 15906676909)) (lf 918820090991050763))) (node (node (node (lf 1663115) (lf 918839886160166976) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 8265006130714777223212) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 6494019610548032061466) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 918844280247222324) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 1103472078725873686) (lf 794715) (lf 794715)) (node (lf 3522875) (lf 7305793449980110340134) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 981890277923356696) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 1008906378532257846) (lf 12953526433) (lf 12953526433)) (node (lf 13208400242012121219110) (lf 828750301761896460) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 29140078338083) (lf 8486322014807327686684) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143177) (lf 8043699256020504772672) (lf 15638143177) (lf 15638143177)) (node (lf 3014704) (lf 1044931880505704468) (lf 3014704) (lf 3014704)) (lf 864785695783780396))) (node (node (node (lf 7527046286980976582794) (lf 109960491614280) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 981879282807242796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 1008926169741606996) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 828759099197227040) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 918820090991050776) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 125351037141044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 1103503965503078436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162443) (lf 882806693846089776) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 119852807913496) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8634085132875273601078) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1044931879968833548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060122648)) (node (node (lf 3154436131) (lf 8412616103305648078876) (lf 3154436131) (lf 3154436131)) (node (lf 8634004080183119200394) (lf 8412724209487914467392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 828747003898052630) (lf 1728691) (lf 1728691)) (lf 102258474123275))))))
set_option maxRecDepth 524288 in
private def p28942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4e39387128e631d3c39d47218e9e1cc2329c7710ca51c6e3b8873c8de71dc439a46e18dc21bca232c74508c91c663a287208e0f1d1438c46a38e8a1a8a326c76d0c991bbe3b686ee8bd71d642f546538ea617aa279c71b09e511963838464800b194c00246518ca20012327c64f0009193632680048c97192c002412f82f204ba2b5c42f0ad5116602e8458855b017415646378c0618da7c7c05d1f1d3da60608f6887fb017c1fe407d80b201f22a8c6050aa1083e023820e87ff017c1ff4213808e084a108c04704210856023821484830174120423980ba08e211dc05d047508f602e823c9eab01747aa423f80ba08fa318c6030c610ef602483bc82270114089407b80b201ea03cc05900f101fe02c807e821b0114086454f8c0a153a2abc6050aad154e30285528aab18142aa46338c0618ca31ac6030c693d1e02d8f468283016c0a0413f80b604fa0a2c05b02890efe02483be878301241e04f7f86fa3dfa10bc047042d418614f8feca0bf16f431f505d824e0692097c0530192052c097505b8832114a82cc6c90d7f1d3c35f5057883618fa82ac5c1065a09da829c1870221042e0228187021541461968f4c9ee714647b9504f82ca00e407e50058316145c0dc43c380920f0a34cd0050d311c1637087048d271dac349504d80a202c4125803100c9412e06381150209412613e80bb0575411e0f38f52a08b00841d34f57838e07da33dc05d1ead022e33d808aa087030c21880a89fbb3f7403450418152005c086503f85260aea341c7450d0540f605e8174a0771bd432f50398ea21bb437583548ad7011c1eb856b078140de20284528e031db4380503580ba0a34054440180be10027ebc08b1fae041a201c05f080540ce0138068a063025415d502f9fba0192816c51b08ad40ae04880a3056d40a62ca83ec8ceb19d404547558ede1d542f5502786ea0e82812c03f01e5408e05182baa0431a2434b501f819e4072087c045021d407602281950219406e07480e71589405602280cf20291bc63ad86f0a033072413d5017808a40560c3810c8dfb1b8437e5013819e03e207ac16501e93f767ee808aa02300ec130900f839207c2806c1c71fa5402e0568065009a4026331866ca007028c80146c58ede1b12803c2a506a91b663b786d8a00b1d1435a500381220aea800c2c31f7d3ffe317830c8e4702fc15d43bb809210bc1ba83ba8d6f00fc07c46718d6e1c8c3384ffd817e0a3c15d4ffb8ec21b9a4e6cffb12822c0c07489cc9ff73fec07380eb14313fee4c380ed12153fe636486ab8e9e1aaa7fbc045019e043a7f3c2c303c63f9a7fac3d708a51b5e36b87710dc63fce15583508ec31d8c3b047098ede1c227f8c2c305ad3ece1a88fb30dad3fbe16182d48cff19fc3b686608cbb0b0c32e4fed886602a2358c2c31fcd19de114808b0cee1ac2357c76b0d5d3fae0c982f102213fa635086638eb6198a088c04502213f9e16a81d306253f963b886d69fc7030428d81bc9fc30b547de86248d8b1b1416a466b8eda19aa7bec5eb1efa1caa7efc1b306d13f7633a876b0cd119e633c808a8df31d6c37c4fdb80be3f6621680a89fab3f5404546898eb61a227ebc6890eb619e27eac67b0d160412342c76b0d093f160458fc50cbd3f4e14d804705de083a7e8c7450d311a563b686948deb1dac37a46778eda19da7e7c67701153f3634e81a48287016c0a14fcb8d0a1dac32f4fc98d3e3f1e3b6867e9efb1dc43a9473f80be3df20fdc76f0e7d07ce0f9800d03f5051e02d80d7028d3f163b586749f87011c14d81c7041d1d36023829b038e084232bc6570e993f0610e85da9f4f01241ba83be9f33003c01081f08dab016c0a3465b8cb61b5232ec3130dae19743ae862483a73e9c36b41d183a2074c3004f97865e3e6238ac6d51f2e196c38a4fbf85ae3ef63af8fbb8ede1b1232ac7610caa1b9c1a84fb985420d427dbc6190c060c0431a4fb58396008a7d9c65d0dc53ec60d083529f5f0d4c7d6c2e51f571b8c366c7710d993ea60ce83528d8f1b1c1a986550dcd3e9e3b886c29f4b2a7c2738a829f4704041724fa18582081417147578eae17aa348c1010251196632c86909f3f00fc0fa470f8ee21c3a7cec7630d8d3e6e03781b102e13e660d7806f02e13e5e30984990202121a7cac5ef1eb10ab614b8238833f0ab40cf835488b30a5411d444f889e025422c4f938016007c1d04f91864a01740e4829704753e3e0e4825f04713d8e1be8f629f1b017c21a837d08053e2e079801d03ed3e2619483249f0f024404a85089f0b0cb431f4f8380920eea7c0c6fb0d171d143454563877a158c2b48600839b026c05080228397072c0e686009eff012421a83ba9efb10dc2014f7b809218c430b83c29ef318bc2624f77887e02a27bac0d508d53dce2188f718316142231bc6170c6d3dbe00f80fa81eb033c07a4f6d811e02740dd4f6b8c06185431a4f698a3210c422b4f67817e0d9c15d4f658c2a186c2c44f6380be10d41fe4f6180be0ddc206842d07f93d7e2e085f11ebb0cc431f4f5b8be23d66197863e9eaf0a6411e4f55839e08e27a9c6250a7e3d463af872d8ede1cb27a7c5f11e9b170431f4f4b888a11340544f498c16127c3134f4781be05027a2c60d0c4d3d0e15485de9e830b1c1884217839e0a5410b4f3f8552093a79ec2050441) (ReplayFast.packedGroup 6 0x3f823ddc5230a7d1ede02f805b09fa136a3d9c1b302e1116e22d832f002f016400b800900b61e5e07c817288b71de422d87b709de20c23bcc7790f661e0407687968f6703a4073880e8ef31de43d980eb0f89116e02f805b114a13bc27087bb0ef21ecc3e782c705ae137426d86c308b61f2427a870f0c2604042498486914b1e5c426880f058e0b5c36186cd114a3e8e3098fa2a2cf016400b800900b603e40b65165801200640f85163865a0164004805d00323e1486c827ca2c3026404682baa2bf002400c81f68cb70b9432d8624a0131834804515d8db21b3a8adc26b056d402617286270cb7196c3b44739804e013480487389acb05446b25159852a073c10841d7807a01f20eac1d503ae18028abc1c704214556884833100f5454e0618454a2a3015c2118674a29f063c191813ea29b02fc8a5c189015145260c580a8a28f10f41e05145851a0ada8a1c1c9047145060c4829106c20d3289fc543227b3d443124e4f8a461502715c043211937ee89b80a900b60c926ebd0ef0b3136862ed8d9b8cae1d926c8cd9b1b22045c0928e4f0b2a38aa6c8cdd7023e36442ca8da09baf375c2ca8dfa8c6b16d42dc83fc85d30c0c31a42e185c2178c174513b899a0fa289cc2910699419601b9064a26f017414b80a8a26b3e347b191338b7216ba898c29b041d44be23b84b68cff0f3423b804d0cfe03c2896c41b221144ae06e86d4a253010c2a581f6a24f010c01145338a66449630f8600a2470a0c0e08245045144860c680d70225443e21a910ea23f063c19182970699447619182ac857b02ec03e42b5857a024c15a511b9f3a1b9a88cc07702e9445e8218368a22b148429f51138a42194a07ec0d1027d03de07e800b01ed444614c8f8ea21f0df41de510d8a7a442e37f874087530b642f38540873f0e7c00783a8a21302f403e510786ee0e82882c077027605ca881c5fb0aa2153c02183790741440638d86b8a1ff1b6c7ce8ff0a1eb08cc7c448e18a5616b2469c3f909ad22d609d84d8913714bc01148598c0a417a3b9d0f511c222d446984fd10b243d447088b511a613f43b9804f113543f61538252a1f70ca431f50f98c1643b631388ef9ff60d4a464c1b1035602a244dc8c921f2226a475c2a904a523261fc84db21da135a42cc859119217dc26b88d3116b138445a48c98c920a7c867485991d621643248439053e175a42cd0f9113617dc2f686070c2a232447788b509c21244469862709b21d7c36c81fb10b143e627688b4a1db17dc0c78649053e173c473c44b0151216602b80550b3a43ac2f388e70b7a18fc876831b10b143de11985aea1eb139c45a50f385860c52878c1c9047543ae02b805521d543be3b08740a1db014c02a8314a1d7148c2ce50e980b202e405450e7801607c2872c05902e1438e1ba83d11f05438601e807aa1bf00fc0fb50dd805e02bc86d873b0d0a19a286dc15500c9436630281f6a1af14c42d650d5816210240198068a1a702c420480330ead434601683c9076240ec0264f079e123c3c1e68f069e130f241e58f08a19f10cc2eb50cd831a035c09f50cb8b821072864c291056d423e032908f0349431e068818502b604fa842c5b72109431609f814301be135a861c2b7014e114a860c03901f139260c9810c9bef030c15b4d9b9b36045c0928e489b37366c08f8df6a17f18743245023a04606da85ec4bb06190e061c0837f0c0142ee28d844ea1730a441ae90b4a16f0dec1d0416982d218fa13cc26f04f142d606182baa16701140c980a8a1630d8c31f50af809a42b68048066a157065408950a98b7216ca7d5cfab06a1429e2e78648a14b14ac2a750a385260aca850c293056d427e05181b6a13b030c229509b851219e284cc19706993de628d8f78a0db09b4836509785220aea821c291032e410a7bbc1971eed425629885b2a1270db41d75061832601148305091834a019c847c66b0d3d42361bd83a4a1170bf417c8600a11310ec1e14f77853e3dda843c43b0781421629585b2a1071a04336508183261daa83fc37520fb10ec7c1507b8d2604c2338c2490ce11dbe33186810d121dbc026507989d2069283bc2c3062141d622e9032a0e710bc7c1507185aa3eec3728350a0df041c3458650a0db02e43ad427184e609c431f506b8c5e1302834c6030c7d1ac635880ee9f9b19d47e646df8dbe17aa833c51508ad419623b80f0a043041c8108130a0c740a41a6505781e21a0e3418650a097004c0f850338ca61b0a814c29f0c9109e620d807c84eb09e431e8274a01705a403c4fdd8b7218fa7c5c54b07493dee0c981109edf02f420c807c8ee316ec13d467180620704032867104511dbe078848f020d0dee1bd83790c011db606084508ed7033c08647638c5e163a3add05708a51d660078f6e8eaf01447ee465d8c1a19722b1c0490ac51d4e02b90288e9f014480547458c063dea39ec03f1f151cee0bd904a8e7301448194735807e07c2034c05100d108a602a82288263014c098406580a201921f5c05707d50fa602b83e880cf014403343ed80ae0fb2115c05504551cbe3b187568e4f1d8c39c46d18ec61b42354c7630d511bfe3b1872e8d771dbc35d464f8eb6193a340c75b0d0119d63b586748c971dac32546ed8ed61bfa375c6ed0dd51b7e37686de8d971bb436546c18dda1b02356c6ed0d59)) (q (ReplayFast.packedGroup 6 0x489671b811b1d113e2e00a80071f15475e8ea91d681f70044003816101f5420e2a591c49caf014401380670cda19a43448675040604126b1c1552105356e6ad8e5702a2358a6adc1550296356a911c3f90b5948861af81bca43f0dcc1f4521d8d8a1d7a90dc1e71fdd40068008628a43307ac2a15217813a023c0de920ca107019c84180f0a42b03e490652138d8e3fc28eec32b23b948463cf920f89ce1e4a906c0451b61202e273880aa41716fc7c252098c2a18ca903c619060218ca902cdcd0436370a901c5850a2548061818f6aa3ef011c022811f024e380a838c2c120e1454e1558354a1a312047074f1986da434274cc80103ce21b2737c049008e386674e821f1d8d23160f38789a22a12be45282d486b302748a9808f037a18541ac8631013e23143c48e19095e161c2c282bb0f421e9415585df0e921cb488a821b0f3e011c2888e709c33386410d821d1cde027c0038013216a47dc0fb8eb29cdf027c04782bb1e31386602391fd23ee3bb2462c09d22a6023c0de8359118a3864022811f024e47dc7064e199c3247dc74c4e19808a046c8fb8e4c918b454c04e808f037a0d64003801303ee2314900821b008a386408d8e6ea403027404781bd118a001c00981f7013e004410d80f9057647e610e81251b7d2316003801303ee479c8f688c50932206c0f388daa3cf011c0228e23023639e28a9c61523ce0d640238045000e004c180863122a647e471191f703ee47f4750811b1cf20d9c8ffc21f1d9547de050808f23ed47f63bf8047000e004c0fb87a103ce3a828fdc047008a047c0928d8ea3db011c02291eca3f301240238045000e004c257858703ee23148fc877f0f42079c70784811d3947e6003801303ee011c02284991072206c46d810103ce383a462c007002607dc02380450f32204446281e723db047c707515386b2185431891e70602454c257858523da231a257d1f923f6230c257887ca3f7126424e8884a3f31e7c3c684950f3122ce4598205105d47de2c38456a2a70d648a951f5843a38c28a9d1c322a647ce30a8630a2a7001c009858703ee454c8f8c21d04363aca8f7d0b51e2d47b6289849923d720e410288de8a27144c3c151e9823e1e628f3c3591ed5231e4638205106536c66d8811b024236526d8cdb1022e381a8f2c011000e03e28f1c11b1d1d478600380130b7a17040fc5119866244628eec13b02dd47467dd82d6909347341d2435986b2470a289c2050f490d661ac862f09160f642894715813e023c15d45138a260c0442483370e292126008800701f2011446188ab1072206c3cf80eb0202367a38ac715109122b63bf8fef0f091c56008800701f2076c8e8871523ba1dfa38ac71501d622b28e8c0470436374238ac7150ff1212642487f90efe1c56408880b0ffa0404163861308ba1c54172484989ce21228d0d19f234121263c988a3105e21243098101058e3fbc36186cd05c922b60ed81e303ce1fa48e888aca3bb078c0f3877b23a21e82289c011000e03e404e808f037a0c0c1a191dd1b721c9428991df90d61ca627388628e4b21243fe80eb0f09144e008800701f236e48ef880b1156144c39287291f761bac7f7821f06a9477e8ef84e70f3d477e07584e710354776008800701f2027c04791dd09ce21ac40d879f01d60aec1558ddea3bb1e4c45581a110c50d6630a863307be12f2135c35904d5476e02480451c72046c74551d98f4a1e341d68798a3af011c762821f1d35475610e821b1d55474e46184e7114547462df8556a39f139c41751cd8092011c8e5c5290af509ae135863ea393012410d8eb8a38f012410e8f00a38b001c00981f6a38702840478456a2a7180c050809f011e0adc8289152a38318541ae86329f5f05fc7d751bf831a0432743c36d078e0eba1dec43d077939ee743821d1cf546f62e685310ae9104e20991bb86ee0ff28dcc285016219e28dbc4d10da946d60e8820ea3670cac31f51b1870a18028d7c4d31ec5081e143820681fb057c07e51ad91de18a28d5c331235305c40ba80d10da9469e21c85a7070a0ffa8d2c12b0625468e8d191a5120e03ac50a51a581ce03b44c151a3927a27240748afea3431dd43c980ed0efd467e8cf87af01d61f028cfc0e901ce202a6e0cdc11b8612046c65041808a41028cec04704220064054470d8ebe1cb429e470b864e18fa2f2c61b0c911506304862287530e341d4847b0bca17a42a088a505ad0ea6385870d0e421b2c1d4519b871a4666291853ca32f465c390853f0bc2179c3128fbd05b1465e364876505b246562f18624a327062489b51118a56421488885aca3230fe420e517f8a5245fa883c5510a9e010c883510d8a5608bc2d745978a4644342cb518f8b8e14942cb427b8662170403b827aa31b0e541cd8022a31707941528256a12b017c02e9094a3133b441e48ed2a30f3b0c76a85951db9461637f874aa3073e7416a51819df2361c1238f04a2ff160c2a7517d849635c28bdc1e50a8545e602f805b09b545d602f805d210a016400d80090b7245d26d1cdb11b46053469f51779f763fc28bac41d088e0e928b9c2d722e31b2c3b48626a2df0cb48b6c6050b7e18fa8b5c05900ba09ec13a85bf22bd45a63068f529fc314fc452c7210d9120c616080e705ad203e16082d68f670cbc02c805b0f651f260f187c58582) (ReplayFast.packedGroup 6 0x48f491f809f011e47a485a41ff878a028404781ff1e560806206845283ff059c07d80471db60874782821b1d7a011471f80c70092489c01483c500ae10841b981ff0d0e36ac748873b02f63424101867883ff011471f80471db6027c047864d1e3a08040ff8ef91faa09640bd82b306c23a423f7c183090a041a0b3c3c50142023c0b3902d01f6011402487ef1c72045c0b383c51e4a470c28c924f1e4d1fbe3f7816719ce33648418cda9a57092c0324cd999ce012402387f59dd2087478947ef82ce01241e287ef1b5634c23f7c0fb02ce339c02483c50142027c04780131b563c1c6e78d2b19b2114c2de85c10b7208ec70087ef1b121fd43f4838d091e3cca6c4c049248a123c77d8d889c0306cc8d04d2b9b9e14641e280491a5636ac6cc8e009a570f147bc8d2a9c03339c02480471c023c1c723821d1dcd391e0248047079a087476f4e018a3648a2673c3670e29059e02481671d16339c85c8e8299cf059c0248047043a39da0b3c3c50142023c024804502ce05ec0bc817d1c02391c6738e1509fa115a673c16702f601140248ce701f6048407183c50c7e3cd466c81750ee9059e1e280a1011e059c22b4d098d12031c39d82010c9d336e92180491cdd059e07d812101c6023c003906b02ce3c8c66d91550eea027c0478049000e004c88c82b703e2412a66dc049078a011c7c58d0919b53e2e1e2821b19b60124003801321b233ea0b3c0fb0242038c0b381751e6a1dd20b3c0fb016600a434f866b078a02840478f8b02ce40dc033504ba48639be7378d7984363aba6b6c0072095059e31d863d0092027c0238d831ada08740b38d789f17027c04e808f0092011c008814902aa356c6b6813f043a0c9c1948f8aa0d7142c07d812101663cd40d24f8b856635e279ac0fb1e4705248d04df382aa37ca78ec055038619326f9c0af00cd376e34086969b8b05548484d63805e02bc6b14cdb8c7e3366050808f0836114a433c6290eaf366c2ec4167a16242d207dc049008e336407d91e51b9503ee66c804901f6059c6f18d210c7e219c0038013066207c48e44167813e01248f2875719b642c40b34757a16a059e10e8dda81f737cc07d802d19b2059c6e283c50142027c0478049008a004c71c92391b56060c2298f231d1610142e085b90836108c059823b1b063bdc1438757048e0adc7804df399b237cc04f808f0092087410d8f1322b63b026f9c167078a18bc050808f1be5385e12580689b57146c8e140fb99b203ec0b383c500923c748358f349b2f14a42a74d458eca18a266cc04b1b8a059c07d83c9246e3364672c4850f3133662458047008a00440038e3719ca365c7108e450c5e1eac314875f1f7603cc3bf8ff10f0a0cac31f821b23c2385a15cc51b1d1103ee1e28015000e0e84008800701f210146e28f8b084e03ec1e2923f02ce13d404f809d011e011c6e79241030649446e8923d081a106428d8d451b7218fc66c821d1b56377c18d90b105724464862525182ce03ec1e2923f0c5e49441e285910a96494e929804724ab087410f8dbaa4a7011c6e3cdc7043636fa920c3c5247e027c022923d0c7e494c9208d92a4a70114023821d1b1d494691690b10e293e2e07d816723ca01246fa8e638c5e0f142604e57844e3d0270ac09d00221b54195814099b3046c0598cd881f70f1491f81671b8a02840478049008a0054003923d0742101420684191c2a378c71c8f231b06060c2118457009202b40238ed3008a38e428d91db1d1618fc07d8cd91cc538566e283c509ea011472b8e151c7e12149284e159cae0f146e284f5008e01147c59251090a387c10d8e14a4a3005400383a1081a48f491f863f01f6136c45184e1117d395e1e281671b8a028404780451b2a121422b851b241a1e626f5c60b0c4d33660668e5682cf371492983c519b2373c1e483cb24a2059c10e8ddc82cf0f1427a81671bd63c2610e8f08a4a313d40238dcd24a23b82929cdc51b9e13d41e28049008e494c7738dcb079a059c6f58edea4a7371466c8dcf09ea0f14024821d1bb63c1c928c1671bd53bee1238efa9f7f3efc3124deba47e48f431f416782ce14726ccc63f06ca147266cd1e5078a027c0478d9907920f2c66c8deb216a48f48f4cf85056d36666e28049008a36648f48df0a49f11fc3cc51e988fe47a2698cf35079a3cea695cd31079a34aa926c3c907963ce2925c4851185491e69680a1013e023c78f90b5248e114a924c8a50a8548de1e292369a5b48fc696523d8142023c91e524786c63d3415b52458552218a921c2a1043a39ba0b3c011000e059c079524186c642d2433c011000e03ca3f7c86705521fba91fc015000e18141d2523d882e114a91dc5bb07fd48e6050808f081e114a6e2d1e51b8948168b88ff09e1742e47854df388a616f42c84ded8ebe3eec4074dc5809237146f980451b32373c28a8df1023e1e6424787929b9f0f148e14dc5878a028404783cb1b8a37e48338dfc9b8b0f148e183c507920f2c6e285151bd6011c7c592049b8b011c6e78ded1f16086c6e252378142023c2294e57829a395a91ac6232467194c3ae52318a5215423e9c7d3033a21ca917c5910b1e14a42aa522d813e023c2c885bf056d48ae290853c8afb3eec16d45798afa17d42bc5229813a023c0de4cd9802a001c30283a519b1489e79783cb1e51))) (q (q (ReplayFast.packedGroup 6 0x3e28adc01d0da9455626f8be6a29b1124054511381d60b5a888c2a106a944361868cf68e371c6c3a3510b818205c20b3c5250c12059a882c61b0a5215fa877c61b0afd438e12080210805380e3048e03231d436e1cc917ea17f063406b8140a123030422b508fa43a18a2841c75f0c4941762c0852920b9365e2c08d96a0d7148c129505d8c2e15d282dcf9d05b5412e36182d48afb15f43af4f558a463d548cd500b81da03ac47d4ffba2360d527eacffb0c493f2e00781f69f1f17b431f4f8b8026027c1204f79856209fa0e9d0f303a63fba7aad10b0b393cde30791129e6b0e642aa4f338d960b5a6f6cded1e893c8e4778f449e3f0e740f785549e3b06140544f0b81f620123dec0fb0f793c2607d88769df7073c14a82409dc71284251848d18653ac624b897c837706140dd4b11894612345884ea5815e423a0ffc0b703fd3a4e02891b89d0702cc82e44c38b76130a70bc0311c2d34c69268d309d0318f48884e798522453273bc02f21b539d619591048ea710943a9474f804e1d3a737c1911ab937ce0178df29cc716ec8864e5f81ae46fa72cc0bd22a909e605e827891c316dc4704d0983223422696c2971a59394614a8f549c8710041ff8021070622d411f48258c9217dc19184d8904304ec26d48138c7a1ffe09d87fb89b217fc192477380a601548794743887e0a6405446b984360874758459b83d6095229ec5810c6618c42bb857505360bbc21d90e30aa60c5e0e3820e84a7079c29f4251862e094c1284317901213b440642538b820a9c3ea425184a220842dd85b70b72204c3ea881d1ca22022128c59b0e861b0412982510ee5094e2cd81fb0e92171c2ed42518b361d0437f82510faa16fc2e0881d1012148c721853c84a30c5c412805100aa094c128920903ca160440e459b862e209402b918f21d61dcc40e85810b7e482412987d4862f014c02b80550b361ae419c87fb0c1a18943af86bb0db2204c410859d0bce0cdc18b87fe9027014402a88129ca31af437f917b1c870e3c40648138b7616dc3ea881d03ca094235cc7410ec20ce4312860d0ff5166e72188210b361d043b086250c16204a2cdc05700a20154875859d103a17842df86251ca21f52129c05700a201542cd882504a61af435c87610e3618942f0859c9ca31d7c35d82528b37090c02880551ca20c042cd87430d82094a2cdc5930c72014c02b80550b36463c875859d0b8a1dcc40e851f0b02185c2f291c10aee065c19b833b08b2083c0e88e5f003a46da728c05100aa200c1298e478d7e1ba41a84e4380ae01542dd85b7056a1f5440e81f303ca3a942d28eb09c5f079488a4e25851e0852710c01d001607da70cc0b9201538560e382129c0743bc3134e018a5616dc2a846358c6a16ba6e7c5df1b3618a26e2cfcb009936ae1b683b29b1302f403f4d8588720a642d485d6840f070c1034a0989c228226bccf2b1e62165477c4a0989de13b45044d65920223f4253890c99cf339c6b28e589a9f25fc27289009a93187c29485749a5746142ed4d0981be46da672c1c903e90ef62b283bc88b3073c22c4cdb8a96010c0fa825f04c618fa66cce19043a35e24d9d0bf069921262dc853707ee16b2386c70d134e079c4d9470d83c607944e4462d8c5a2f9c2488c048c5b123424b8bee898708cc13b426b8926126424f8c8e84b31824290870d0c49080e10188ab092e228a101c4a30922230a0b3d2330c4903ee02280fb008e09ac0b383cb1c460f141e48e43040647d207dc0fb1b9d07fe0aa8d2a81f709ac0ff816701f6145428d83c5008e011412c84c302fa39447128d09043a38ca261c045008e130a12cc51b008a0f1402382590987380c7068d09043a381212cc3c9078a011c02284c304b238847228d09043a38ba12cc045008e09646a78d491a1208746a644c3824202cc014850b1b8a101491b426b84d60f146d580fb022e059c13583c5098603ec08b8167079218b413580c703fe0f1404f80470a16145442480b319ca3b8c10e8cdb19b1339607d811719ca059a424c0471cea3a4c684821d1d01130e42484c28c5b09ac0ff8e6301f6045c316484999ca0d62316c26b03fe059c1e28015000e3614316884923b136161e284c104d535de32a86289abb134c0a04d2d86323e3a684c09f011e18bc85a922d0b220adc3028f8499b305ec0638cd90d121a840d281a702aa0d3c85a8d7699b7142c0bd80b3013e023c003825919b21a2435081a5034e086c0a4834f00f20aec68b82711d5933663f78f0a857311ac300426b82ce0f241e583c5008e0ae40b38dcf01f6045c66c8ce504d60f141e583c91a5a027c0238259247a18fc66d8d091cf242d410e8e849a13045c68484fd1c293426071816d0eea339e0aa814b1ab9336e19791a084d70f140b383cb079234b40ff8f37247a36641354cd99b9e0f140b383cb079234b407d811703fe146466c923d1b321e64242826a99b3059c1e483cb078a011c15ccee1248e3c22135c1670796027c0238eeb043a47ba0ffc0fb03fe045c1358167008a0f2c71d426b81f6038c0ff920d078a36aa12cc0a1011e416a0ffc1ff016602b40b383c907960f14050808f08a6115c12c841905723c7a12ccd5f0a3636120ffc1670792027c047804703fe347c768821b043a3adc77f82b704d642d20ffc3c503fe080c84191d68407) (ReplayFast.packedGroup 6 0x2bf49788b0925a22aec49d88b50c26040422e8493057e13d43aa8711090d444e1609112a65f045c718532d89be139c53f505b837a4c6212ac1eb20b60952995c1e711491b063dd86c10e654ca62738afe8d1f0cdc347532789ce137c64048a5a4ae22943dd532585824bf60f591b7895e1eea81cd0390bbd46161548f431f634c4c1a84fada30a177a347cfad236e180c8d983432402122c62d868f09ce3ec426f9291251e25fc64092fd034207ac1aa911b24ad3ec626f8be48d1f0cac62d813b25e24b4426e82bf05a2105498c81730332038c273868f0d22246c4a392a313051a467d8911b05ad1a3e5f48a5917c607ac34882db1f761a3a991c4e716054c8629286110b8e4c7e102855e9f5b3eb409d93008f2f4c7419592d325360c940068013003a0a5c1a38796a63b14141f884da9f5b0d0c19592d105a24c640cc82bf09ce24d457c8ad1156a04041a986131f594b4619592d125351a4659d869112b5453621b8508888311048a651b7866e46dc62f4fe19fc20b5297fd25914ed4afe0f382c10f1146de195813b25e24bfc45a84dd2536141428382d107fe46dc95f531ba5360c9400e802108d6075297fc00d003a4bfa98cc16f218205c298bc29d23694c562c391f2a627195c3744f3b875a3cea29ec5290a794c4627a925ca61f0aac6e7530d81b6043a985c2ab14ad4c2615385daa60f10b42005305854e373a981cfc70ded2c4e589930189ce137c57d4b1395fa138458952ff81f24b8a978c13b06564bc297ec2a914fd4bee01e8172a5f346342a752f78556176a97ac2a90bb54b46006801d25a14bb600e802108d5316e19b8c5b25da4824979c34306054bc62ff84692536003496852ed8b0e4ab422747478de61d1a62dd2ed255a316c977c4e709d22bba976d2ad18b64bae57e84ed15e931be9768c6e98b70cdc62d92eb255a4bb627384e918b14bae62d92ad18df323c2768c6ea5d310dc1ff4c5ba5d24ab41a18c5b09ce497e92f849709d2313292fc13b065613a453b8bdd16a60aa4160860d22e5316e956832b25d204ec1a1925f09da2dac53d8be118b62d5c1548491058245ca92fc32b25d204ec1a18b6b15022f9c63a8b5f05520b048b9826b130145ce31391730ed2038c375925f02dd4ba69568c5ea5cf0a7410752e58a52154a955c49118b5317e62f92aaa5c705bc0b980b900f94b86006802107414aae95584e909be313a892c6050a52449296fcc0b09d2307a96ec2a92511220607d88809baf375c31252338c1214949198540a5b718343048b62a51b0a9c94652d9854e093a96ac2c10c1a0b8a65dc4e719754b4607c92c497eb139c2708bf4a583023404d8456a4d703ec3c64cbb89c232ea771d26b1dc64b044c4826b18f949ae96a926b25a14b5e26f8c86a5ab31d4647849b183d4b4e02d801925354b46621848f1955266e4cd84e113114b3e20092cd886e10e492e52cb8a4a171c2cc52c98c1a182c55b52c7a58e24ec24f8b08a58f12c424b8936a58b0cac95f92c3831205ba960c4b1092e12b44b542cf859e0b4401152bf82de05cc05c81bca57b0aa455652bb89d2137c5aa51e9a3d2107295cc41d017a115a95bc2a906a10a36146823a96d7182c3068b6a9f9303c47e481a4a56b0ddc1ff52b383c60b52958c57b0aee4abe21e8f82a1b716f486d52ad8c0a16f48d952ab98fe138c628519796e6138c5ab505ba0b61af23cbc7970151391e7238f3ea27f07ac89f8479232d28b60f192569433286451652a98b8a176a50cc4e709d62862516cc8d09de28b265cccb9254f139c26f8c84997332e464652a59f761c42951c2a9243307ac83846c59ea61d7c2f386c4a27f07ac89f92192543178c257457d8afa18a294fc8a522294a7654e925916f14a6e192829704754a6694c8be109c62fd294cc4df09d22f7a94bd26d1c9d4a567f082daa527320c2718c54a5232d7426f8b5ea51f29fc26f8a80a51b078c127528b88c629f2509d28b09be1394509528b98fe13ac50852898caa189289ed13d23314a1e150925ea50b118c63e528389c230f2940c45d1945288e2778a2298c313842768c60a4ff13842768af2a3df03ac8f74cb989c2139c65c4a2389c2139c511527d80860e9293dc2c12469390e27084e71625317e27084ed09ce317a412c0b900f1204e4098e430872209293cc45d0ca541d61609074a4ef139c4ee52758de61d72939c19906a549c629086091ea549be16086110ca5226e2ab8551073a226a936c8a505b549ae24884a7185549a626a8600a4cf03ac47e526583d6487690e8f44a4c7189c3af872d1f76393c23c82daa49f0cac09d924e8f2f01bc3cb5261a2360b6a92fc19906a9497630a8648a4b71824312525983d6495e16082d48fff0cac3ff51b1870646c2928c49109463292927c4d9249b17c431f52478bee1362505ca0b248e281c2748a12a48f13ac2788c50941713b427384ef1415491601d807aa4872f7427889eea483229416c523f817a01ea91ed171101d48e60ed82d4a46f079c88a522d885a0ffa299c2c90a6548a61be843507fd4876160921ca44f3fc416b82c1166d47be2be8626a3d310b420151e1865a41a23a0c7410dfe4662446c0fb1119476607d885c911703ec44551c9851a09028e1c01d003e09040538402a1c7028c05290e2a3831b648dfc12b21e546e600f91b7801e)) (q (ReplayFast.packedGroup 6 0x149c7f08e4f1326123c4b84527820649043718527243217fc15f92a525fa3df2293cf0b01f620ac293887c8dc7148c08192411e1248642ff82bf254a1b8a90cc6150c060cac4099251263544fe89f891d091e245a89fc4a9092629a2727c4a9092630c224ecc7d13121274613497392e6123c4ca4a9395122a4c249892898b7492416a47e181f61f822cec2230b392fee09d84dc8b3b0f8c2ce4b77955607ac59442e9866e0ba45fd82c91c9e44fc5bb917309c2316a8b9c4e116052d5627084ed16a9393e7278bfb05920afc174917324be138490c525fa5fa13842918a4b0c1a18b4237913ca433148c55c860d1e8a44f43af846f0ea945ce5fd913f8bfe4a940814e4f85d22fec2ff82bf0592393c2918103254a44fc53f8a37148e45cc316513fa5fa2ad415486558caa3d12632c4e109da3192727cad114b2499459d4b7796ee2c6262dca8724ca2d925fdc81305d22fec7278c5b09c22c6489f8a9a98b7148c2708c5b147618a43af872d233211bc31683431495316e29182a92432138462d8b069c9f393c5818a8703d6423c2f38d449c9f148c7278a7f146e45cc3168343148d393e29182a91c9e48660f58d449c9f2be462dc60b0caa188a5fdc2e91026393c2708ad317f6316c52e4e4f95a22fb452c8c5b83d61c42440c61f0aed117e22f845d17e10ba644082e9059217fc08192a51c9e316c94b8e4f18b6148c2708ca308ba497a62dcc7d151232645b38c5b190d393e58d84e116090ba690c8e4f02060b242fc85ff254a0cdc1748fe1250a13845fd8a9b187607ac154838d254f4b442a1528589c22c627f0cbed150e2c0c9518b649c9f0b44727832125093df627092a69c9f393c7f042e989760ba2727c10305920afc2ff92a5248213842918e4f1516292c7be8a6a9c9f4a9c0f588a51692252c1c680eb1c9d4a9e2918b0715722b947bec45d0c263df48cd52a589fa22d27f0c2c9057e4a942918fe114fe45cc53e8a37148e184c329872b04a53f8629186e3a54e3f8457c8ad1156a0aa423186130ca61b8c1a852a78a463f8457d4c5b88c6316a952c103065641a416485f90bfe04ec45a84dd082a05c428b82e8a543079469544af953a2c6c5bc8c3d03d60b041c684aea53b326494bc4e1198149ee30b927aa5170cfc1a08f9aa50b040c0d9832b263131fe29181eb058231fa93dc4bb24c716143184f9b86564b4c081813b25363e6c00980a907e213ec41048819026220490c8c6798ce13842718c5898cf321c2768c669103220493d84e120b6498c582527b9026321c651845d1982148c1a1925f1635220640981030656180c30a931b24a2111c44084e11e1149461a2925098b7148c62d4e45871a45ea71bce370c5e3912931cc7d151232641a1852318b62d9a92fcb7926624a72928c13506564b4c8198102a48312ec90052198656170c834517388be4a2a82dc45f2509415e1a290338896110c054481382060cac969813b09fa4a6c1a38821249e0d1400988131f364c740544f3d89ce324a5bbcb7724ca2a6a727c1eb2482393a721d2a10a7d351657a853e9953125c2518a7c895f12bc7274c5b83d60b048194b6b8342040470344878d761b92081c337090e316c6a28c8903be040c2438d4518b6322458e8bff153e0cac09d834324a22dac6548b7a9a8b0cdc081848718b6139c1958be915064c9c09d834318ee2d84305849715fe32a616082a922e5040e243810318b6329666384e719292e163608f3e96131bb43344af58e423512388c7110c511e5e2708b728c5b183493d4487866e18b40818b85090e1e5c1a18af5154632a45bf81eb0922487257acb6b0a462bd40f58a8d149a124422e927a95eb498c2398475252d1e5e1a181030c5a2e14584845d090e12443058b210a4628f455d8f450ebe13b472187550f2e2bd2243c10319962a946558b2303d6121c1a18b80970b32346478a8115fa3cf463a498d970a2ab495e92188f2f0afc3cb462d89ce040c316898d194a137c98092a7251e31cc79ec1eb0a46182c7a94ca5820618b44c68343194a04ec3cb85ff116a141c168832b20b6030498c4ca5a4be4bba3cbc13b0f2d26365448b0511bb07ac154834320e22d9a316cbef17c62b4452c8bed0c5a182c0f586230e233d443dd46ad895612444c6468f8342045c705452783d6121e160852308ba40ca0f4c7330d5a3cf2081c3370205077e2708cb482071a3c62d871102060d0c5bd41038d1e316c3888bff153e33141548487196a138458e82c111ba052465284630c260d4483886e50dc6077c0f486cd1f761d5417282d70a4e04040819056890f1a3c62d871119120d0c388868f18b62dec6528c5b163a0b0422e861302764bc4962899d116a038c249810109ea0b5c95284868e230cdc347871118061a3c3888aa305522c840f5834320e22dfa38cc08b0e3213e2695c2ab1a561eea968c73320eb1bac1a84fe183d63f82819c6132066495a63fc6530e561eea388c68f0a461c441a18c7f20ea2a562708a94a0eb1a3c2918711068631fc721ce4309c207ac64d8b7324ae184c83a4c7f98fe2bf463a8b5f25a2118c998c613058240ca968ca8124b22d7a388c3370e2149e618192088e231c4429183430d1e04ec19592d1057e0b44962931901c6066416b86c31f761b941a98be7167e2fcc30992788e230d0c09d85230d1e) (ReplayFast.packedGroup 6 0x80c04e80a10a121f5c27384eb0f811f5e303861b0c3a189c3af872d0bda0cbc31f87db107a1f943eb84e9105a16f441d81eb22291f962e084e910591f6e2f6832f0c7e1904303861b0c4e1d7c7dd85f70fe213745fd812b0fca1f6c2e087e88fb71f6c93288530b7a1fa627488448fcb1b642fa90f30446139c27485b5106e1fa444e82270fc91fa62de87e924ca089c47448378b8222423f8c32f0142023c00a800707c6134c19b87f11fe2038c0b98415247601f23f8c7f110ad1f2e30388b90f3e230c30d861d0406189c3af86d90bda17dc19b87cb09ae136444283e30256236c42b88270fe3380c42d85bb0b6e1f6c93288528f971fc419784df09d61f2a3f8c61d0bda137c274863f106e225416085b90b7a170446a88cf25fa1fc2471c0a1013e16ec2eb48df81da203a46dc2c30625156e2ad862c9187202c3cf48b98c2a22ae45c84e70f3d221604e80110e1618fc197813e90a3366c31248398586194a40dc0451b3d0b8e16382e28f3f1e7c40d80fb110a22ac47288df1186160c46d81e71c36238c29187bb208e1ccc30686cb10723fbc1a188509c371e7c2e58ec691bf186c3cf48c39156239440d879f0092011c2bd91cd0a3e236c0f382031a8922ae07d888510361e7c0248045000e004c1ac886b0b0a236c0fb81e71c36492c760486b8a52012402391688f3f21ac47288df01f6221440d879f11b614840f382530e661b2c7f788510686495c41c479f90360d6402480450022001c2c3879f118622ac07c80eb1bea12146cf486b91be3b1c2e286090c4a1d9432b91eb25ee21aa763d3711d8e3c6c8f5c8df0c1218943ae86cd067220e48f582e3058e0cdc42850f78b7643da78dc0fb110a011c02485790b06236c76390ef0672147c41c860d26d53b1e02380491d8e441446d857901f622142c288e504064db49b488389d8f21ac155808f013e0aec46f8f1b1d8e4c44472858f0c1218943b2865704064dba763cec726e32394988d31106b13b1e047809f0576011c43582ab00923b1c0228e1d26e212044615371a61e21aa9b7c2ab1e3601249b783df1e1d4dbe2ae85da9e3701240238f1b1e261574766536d90d60aac047809f057614ec310804705ba4db4471936f23d6162c766536f8092011c29890eea6db1834291936ba08e206a9b4c6290ed20ce43758ff310d54d9e10188b9091a23920ffc02f03fd432e08a9366944701dc8654a139446284a78fc5c11e3d130e19484c29c2f02c470b51918b72464273bc0af1ced4d4e2df93528edf04643b74faf82f23eba8fcc21b23f114f630b853ca6cf05ec9a44ffb9ff63fc29b2c2b1055e02a285bc041216d40a630a9028a6c31704198906896b3253c9b08b59088e012c5a753639f264a127a4c5d91b363d229b0c4ed16c94d7e02083a0836b06d49ad48ef91de18929aec3f109ad4d6e19e833b015137966f281171c753de60368f78a6b316bc728857e9efb016402f841c97bf3df45ef84ed17c94d5e34a86608ae315c430052df865e06cc0ba4c11a5be139c2768c10a6ab187c2bd53538a5e07b42a85351830a1b529a1c17502e2034435b527f831205b2628c4b118a145f6113824e8dc71b8c24884a717a1456e93f8afb09c62bba7bec4e109c62f72778c1e325013bbe12283509d53088c9a14ea780b601741924d7d9dde45f47534d75a2b608e26b4cd691de235f41248eb29ad335a4122824b1ae935a66b482471d51297e52c84e714bd04e609c8f7ca69f089c188500f8a561544807934d8086153a9a5c18f0da9439e00e90e69e2f3bac10e8f169b3b4d1c6db811b1b394d260638106a68f045c0908e0aa68b0a5c1204ef78b2a08a21c1c38307f9392672482fe9deb3bd41e48ef68d8f1b1c16a53438b8a16ba099c29b04210386099816f030e0382940d2b722363fba0e6c4690272073497484dc839b135c26c83ff0272073282dd05b2502321a9a0c13709b14cfe2fb92b0a67b187c9928600a52f00a402651d5a52e475474d533b83c6088299cc1e31fdd4cde17f933581b61802999ca6d0946299a807c52b0b66403c2a8532585964c927b7c03d1edd4cc653a8aa509422a2294bc21f252d4c961668022a6373b1c2428e1ca6030a7410852f19dae086c75d52d39e0a4b1610e8edaa57b129c5ca5297a3aa3b12942c04101f1497e09b84dca4a3034c06a8600a4830c0c3195219812a02940de51698b02185c2bd513f80da05c27f0c8c9015201b48d5485d81f60aac42e45dd86a24c4c2ee4f7d88d213627a9c5bb0662393e302863e98f7190c300495d8b763e1246ec8dd09222374255895c895f12bc24884ab1315264e45a8821131b119c1ff42e9866e0ba24b9c98d092212ac4c948dd97c6127c4ad44af92fe127c63942e986860ba224ec49d12e612a42498c3285d312bc46e82e89813129c259897c91bb23744b8c971092212ac48e497194fa127c48d48dd92e22374291898d98f6127c4c348dd91ba2be45ad81eb22d125c624884ab132624dc992894891bb182c24f893503d63d4a409c813094e1244534481394fa126c53346e3979e126c5f14527881e18fa257c2e9095e2a4c257810305d2490489f8a87146e4cac52344af8a4e12bc595898d181112be08184470dc6204c2ff92a5095d204e08184470dc6204c257c4e1095d1b8e58288dd17dd149e08182e92482)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7a8efc47523bd47d613481f2a3d7179c16a51dfa3be2be43028c770c061b1463e51e38c0a180c2c851df8c0a31dc0f38af8a3a71bd438b51d18c0a32240f38afca07740ec3fc48e5882202f447251cf836614728e6c50b08a946961f0919f817a106487051698cd6019a477c60d11dd273e50d80eb139d43b6255898ea15f24dc48180ed12f941fe2dd85310b5d411e308931e9baf14942e38dd69ff33fe499d46f38582184410292b30abe1bcc3614fd98b9616ba360c6c122f93f2615492d0970b089c5c24fad83ca1eea7d4c2ff03264cdc0864f6d83d61b12793c1e70d893c6e2df85508a7b14f492e4eeb8b964972766cfad0a853b1e1fc8820887f10fc21b90d69d83186c2e585769d473a8c10e821b1d693a8e751821f1d993a6631e81709d2f410c92e4e8f818e05ec7e44e8780764422737d2690649390e30686249aaf39bc7218d568aaf16f42ab40d581a2035426c4e6f82aa355a4d1ccb31346124c64b4e5585320902729c6111c9708141714db7885e0f026d4cfb31e81358675e8f0504323b6a6afc0c10a3935666ac8151029635826accd5902aa39526a0cd5f1a81350e6a18da9029a36da6d3cda5029a36ca6afcdb5029a369a6abcd5f0296355a721c1511ca52c960f181e51649214642885de9c3708747114e0b824e046c71d42f5824e046c71841d1842a084417a81d09c13009c0324e03819a041a6fec0cd0261371619781709b37075411c4b6b831e0c8c8624a93886e46ea490cdfd090a37d2476c54b03f10ab60ea82ac91d3191c87748e5885a114a46dc3cf0775235e1b9842107612356013804c919f18343058b46918702440528452917310b495a48b5858e0c4a455c191027d229e0ca8110913b16fc2a74895866222462dd9068910b14a42c08550852b073c14a820e90e710d41be83c28ec70f743b1487186ee4ba220ac5b7082921b61fc84dc90b713f426c4857853a0852429c0eb23a113ee27d842d09ad1b1636285e11c851b16362862483f3010c0fc4845841607c241fc5fb09b213741c292e8907b10dc1fe4837906e2484251891a907712944944837896212ac540483392e22a4a38ec4f902621a5438e482d8b7241a2413c4bb0c61205e2ae8f289017061402d80c11fb1200601480c9029602cc098935700991ff62138e868ff310841b983ae8f830f3c83f4785819205e40984725879a1024857468f8a1e05f4741467f81ae39ba286c0290cfd0d6e1ad863e893302f4216841100f6003c1fe44838242046c6c944158a5616ba101c7cb0dc9068619c8308833b474c3cf8049008a06840ce820306b247cc7b584150f820d6416e80fb0092011c2418101090a1e349018ee68907011c0228e23217247d220ac09d011e4882101c79f034210541018101241d105624b84990f55080e0ce81a105ba01141848e3a833b06843cf84bf1016484408083590f3e13dc30982c105ca1b3c7dd86d909ce0b748f288a7101e06741ac84f50c920274047919f04061c9419b81bd23b9080e050809f013a005418788db069a04ac197817309b641a420a85a107fd06863cf809d011e068427a8359040606f425f920f008a004400384990d21080e101879e83431e7c0d082038672473a0d0c2030f3e1434101808f013a06f490880490022001c2418203011e02740de921103420114703830d0c5e3832241c485022e03e46da41a18f3e126404e808f0f0a120c3fc8339100206f40d0868e8f0b1e1419b8339104d1e163cf8499013a023c0228011000e06f4348c0f91b391a3e02480450ff9120e3cf8499090602740478049008a1a3c34881bd268e1e1443981a10ffb382c2428e948f0b182c9024691808a0ce441f835f0c164d1c902468f858603ec8f9868f0d223edc41593150b0a20ec462883c8d2347cc16191d9262a16144368e990f1221c2347c2c30f3e02740478045069e1a440de868e84071e7c1ac82030f561dfc3c184971bd60d0c3af87851f763fbc25f804704363baa101c79f013a023c02284990ffa080c725811b24423a5a3fec359097d1cee059873b005237123f8c53121ed1fa616e83088fa704ac46d47c188fe11f42878e08840701240228e3d1e5a1204793419d8c2a0674101819d26ce232a3d7c5f70c8a22d20cec7af06b2067445547af833a1ebc30a88ca8f5f18540ce861d0f82186c47685f7060a20fc3cf84f711ae13d404f809d00921ebc1a688b50fa63db474547af808e011424282051c3d120e02480451e4a121471d419d8f82477c0ce84830f3e1ebc3cd84f70f311ebe30e86070f3e189c3b486eb0c421f0404e808f008e06840de8355060e0874739419d8f82120c3d785f709ea136409587e90f3e06840ce87f105ba027c04e8775116a0d323f8c5f709ea181c313875f0db218743da88b511b6209a3f4c60721d91f9637591528f5f120c27a879f0bee18743fc8f450ebe1da436c86eb102213dc40b87af116a1ff426c82c723491ebe7d487ae8ab7478c71e44838c421f04241861d060e156c90b87988ab7120c30e860701c6204491e8832890718743cf86210f820c1c047809d037a186c2ad84830efd156e30d8621060e156c241c6450905156e022880116d61fe2241c049008e011471e8f271db23a3c241811b0f4a156c3c147db81f621f23ebc5a907fd1f2e36c88da8f831f2c3cf88b91186) (ReplayFast.packedGroup 6 0x3f54939539788664512939d2730a394e5627e925ca40f160490353939abe114a9c8c1eb0f114e3e283818f09b5429e9ad8e118a0a429a604ce1109363022708ce11093e12ac60d4e1192d212444b5467780aa19da3b6c51b0ed9352e02083a4848b38441228d4aa71b02fc0de536fa4d20e02385c6030e1549b69369114a52b079c94a52a99ce6046c70f504785563c1241dc657255112562738494894316e48d944959076128424a8a670b0e16145418a850a42177c3a4872d04a628da654c4eb135920ee654883b151112962db936e8943125425084a5094620ea492c2c70ea9129625289248e4f1d2c3939046924b122c48b85870b0a248c49282ab122a3edc48892bf121d128624a848b14ce0aac52c84a10b0e16147db8a83150a291c2908611040a246c51b81e704a60b0439587330d9a1b2c173811905b112866548a88892b128424a8a7ca71707ac3968fbb23d747ac29f5389a5ae17ec436538787be113a9c2c17b03494bde091906490030484400523f81ce03ac4f745eb8a42183c2f54c5b8586316a130c52b25ae16f49b79191007609848a552238ace215a8a6c61b0a02174c3244e298732155a0a2c13f028a064426b4e1180c20914708824b1c5135f603082471af9427e1c08f82a1330a6c84c508d8126427a44dc01d00424b8444d83a49397010484646f793961bdc07480ed127d1bde4c280e7160112de213850f08fa0ebc8e984b6810b1bdc33083af010a01328a4c42d07f944ee1e6868f1fd24de2286c0c90a1939c6211913a9cdb05c401c816e9cd700fc01d81729bcb16ec8f04ca1807248fa64dc5b304fa10e420944ff89fe4d025f8c5b924452ee62f690509093008411c823f053221225b4cb69043e086c7384b699cda08747354b178b7608cc194827c95172c5451d8e2f162d23060cd80e71ff522fe3058c9b06273794305860d0bc6181c3248b69117e2304280850306920d0c19c8bb917e2452464e82ab06a21b9436c83110626088c20a8ca1044e2a2c7f08a1d029e054c7fd8b06a293182c7938b069d630cc40b74de58b8a379425786290eca195c97b4de58c1618345b4833917e1327e3058609193d1ab627789fa896312c450880e715f512c607480eb138909ae13586ad095612c463a499f885a1044200499580be10dc8a446ad84d632ac13584a518f91236356899f131212344ca4981832245324bdcde5023e04946ca46ad92f61ab44c0497b89463ac24bbc97512ee128c4bd5383a60216ba705c5c108a5351e7058d46a70316fc2aa537f8b8a10529bdc5b7046e46348525021819a40825abcb5709da2d7a9b6c5bb046616ca96bc3f9215128be51784ef09d6323a93fc5b90b82040a65dccbb25ae323a8a5c0bd00f1451614f914aa23703dc6d84fc3816e4dea69fc18f24fd34f605d825b228934ee2dc90d69a7334fc69d911b1a7a3f0c9b68d389ee3145c7b85377892e128c5f15205878a3dfa84bc42d240934f669e909726ed4dae28c8f70a12f34f410f936a9a7b425c69e537da0a2114a902c3db0401425e9029096a6f70a1433c536f8a5615528a8c0c108664dba703c3751c0d42e60be91508527030c1494f71886e3dc27c0c4310a2a142269fc21d1a7e34f2320c5a70c8134fe85c8d3e8c83136420145718c821802084c1091f021fe22b7c56f0ae13fb61eb907285270a4c7f653798166049c0264ef785123bda9bbc21d1a754dd60ea8240a6e714c42d48576a6e30f547bf536f87be40b217dc2fb021d4db6061821f1a794cd606c9334a6d734fc8068d38a24f0dec893520586ba34fa88dc2ef1a7d22e620688b89d1b0cac0ba4e0787a60ef26d1c33100da05d26c5d2b722364aca6abc4ab096232226a6cd571b45351e746811f1c0d092608f8125024e362a122cd47049209146a64d479a8e091c70951d1a3a248144d680eb134d481607380e9146d474648d88f301da243a7abc6051ead34de25f8d229a1734dc699855d1a15443602183a68e7302b439c50458c064432663c605001a411221ec603087a331c24684971609331e21e860326d6474221ec6050c0610f48e8849103ce331a21ec6050c06123424b9204878710f41e1536b89222c8a86ec41124513e2630183051a4d38d600183ae9bbf3af410d8eda9aff063c7c449cb9212285c07589ca9adf374473d8d6f043a35fa6b7d36b1add293655d8a4d03d62dea6e8cddf043a37426bfcd7f21ba38d29b5d0dd1c4d4da61618852a6cf299c27789a8a6af441c1cf41f9874a00840fc50138082404a6a1c3cf0a9d339e6738d429b7f09241238dbea12b16ec84a53478b823d722bac5f90bfa15d2960c2271b51356e2de92c107323df26a0cd5b1a81025e04c809708b60d3298fc14d03494c4615d8274913716f444d52698042007c16950358b7a153a799d199227a1ccc2f18f329f1709f413f8f8b206927a693489e909ce2792934c4eb09de2eba932c01f08ce137445584d6a4972f9c27589ee945f286c2738a2ea47b13ac2738a14a4770b4427284e113c90b464f384ef175904f6295801f04660b4487b90851f1210e409e83fca443017402f908485af08cc19484c3058b09f405d807a81cb0b1407282d6a3eb18148fa52119256251c07688f6a41f17cc31d8ea708b53dc62698f70a40b079c64a47c58c1a1f12901cb1d03ca28f254fc1e703c6)) (q (ReplayFast.packedGroup 6 0xc3443590690b7a16dc1ff823b0bae364444544838026001c2418047011e027c15981f11d45120e023809f011e0aec27c82ff0e5201141558595061a1c7c73d91e509051c7e04e808f242e06da2cac047013e023c15d91c51d4513e639480a1013e023c0238015000e004c27c87a10e3e0aec3ba8ea303b607d413185bb0b821e9c1ff82ab1a563c542ca8ef28eeb4e6c27c87a124d61ca42c287a505561dd43bd879ba5a238ba3bac72924d64e6c15585850f4a027c047871f057613e43d0804711c616ec3d385c71a56086c767471fa73613e43d0926b0e52027c0478047000e004c38f877b056607d415281e51d4616146ca87a48e3f067493584f927361e643d087290092011c022927b0f4a1c7c38a82ab2636144c10d8343253e22b238fd26b273612ec3cc87290092011438a82ab0e3e3c5c7888e328e3f4e6c27e879b20d20cc4272877489f3067417f926b09f24c5418644f985fe42f4935447b8b8e4bd2230c4e109f21c7c37c9093075e118423d539d898e04c29cdc30d05fd4e6602282489ddf3bbc7a053978c420c329bec6090b8e06b2791c2c11e454cde19880770b8209fa90bc3310b7e41a28ebc081009943e60f38d958a424b4429f42ff9b2a0bfc3c9479f8cc6013217fcd9505fe139c276879f088e1e3a6cac09d008a004400380f912f63f8c6d848059b2a378c2428de686b312ac24f88a285ff0bfc8f286c685ff066439482ff111a03ec43e835921f11b1e0228db124d50d661ac84a70936228a1acc87d092221da17fcf6b267e49ac07d9217100a1ca41ac8619008a011c17f82bf013e023c15d91d70556076c716811b0d8d485e7b591e50976485a1acd20906b2160404f808f0576011c0038013266d0d6630a8f6b26fa01140088007272e192427a83590a2e49ac07c8db0a72f48249be858d013e02842eb86151ed64df404e808f008a06748f2939724d636c40db85170656418a9cbc5b720d14df67b5933f8976067299bc1f723a948d622e9234a647171c2ec4f17808e3c5a8ecc53110c7172c877485f97e217ec46947298e521e7c43191d909da217a8ecc44723b144fe0d7913ea5f7010497d53178b7643d42f9863e8bf3184c61945758bfa17e42ff857b262e15d2593c297164d4c7e755862f1d654be60fe82e6a4e7172c29e5265873240d23a3d3210e8e176a0e3c52f038e1542918c4a3146d480e77d8459063209fa54fca9f24053c7602d8f1c9ae70e941d085bd246130662768c18899f18041c1c4cf086e0e0a246c05500a2015c6b9426b84d61232788c48108fe3c42231c46317c9492e300921f88d2119c011521b9412281a8f4c02f1d4904260bf84810211469e58c851c880f1cb40fd9199080e463a6ebc6091bad0a1e1d68d408387070c1438228a2ef0ca41198770a2e7160c6a447d788721f5a3a1c05d0e8544ee23f86e6a143030c850843326fa40fa88bc091014a115a883c4a7094629b2852c4f109da27da4a8c4f112e9205e79888171db5251e4a390a512a212444a450a5892612ac5b84947928e2d6c24f8b669b7f36fc69c50a380aa0a0c33c501b846610527eac0770b8247a27dac1e71f574a7c90d4a2789c2289a7d1c1e718b53de684f857e840704ac1014f499c020e642c74e539f56394a791c60d1f7d3b062e590d69c83160c918420384060d4a706c3990949382621c83fc9c07016413a4d5f8422456414782749a8745dc37249cf87ae350a258c4b112fe03b449c48f9a03623e449649899abe06dc28e490d921a273c07480e7160924364c4890d01da250a4e3c4e7138d36e66dc81171c19368e1618da183ce46da4f9d24b09de139c4f942cd8bfa0b3497c4c518956314247ccda113ca03ac47c4da181da039c4a94d758aaa0f4c2a84cdba34e135a595c52b0c7a15448838e80964f17e42f985ff26e92c8606c810e8e1f05e43874b1981824e5a244c4a1091120060bc8800961f00b489d43f587ea49920e6c01d03992c0e1978f78904717ec41142e98a760ba257bc421243d2bb606190a295b7061c7f14acb8a623b0246ac0ad11a91ff623e87fc8f0b052c3c24abf8b6e42920a3c18d028d26060e48cda8edf031c3b74941859a4cda0e6c00b0399208e233933e893b302424e481f89a62602389c03f1f691c3e057931e8dcf05fc70146d3848e3822100c42d04011b46191809101264d2c6ba80d11b451b3e0c791368cef0a642d490f08bd30a6c10a455d8542177a244c1030b8246ca1d5c1af06d10b9630b905d239648c414e831682ef05dc9918b2083b3082c0ec41c5858e3e8a0bbc1c502ed0b861979116838b13f48b98b18835b3684312419f8b8243ea0bbc1ad0916207c41182e1165612ec8148aed12822c0c587845d09da2bdc819817706960cf41a38abf15b62b2c3098101058e0b9436786d30da21b643aa87130dce3d040e28489033e0d4414183ab055219da170c2e1157e187432485c5161e3d244a042e1835a0b842e2848b0eae3d12259c8b502963c8a170c1ad0916179459385410eba1b343878941161e183416e862102023dec1708fa30bd20b1c2448acb0aba0cdc1838e40835b207c4118d5f0a3a3f5456d8339035a250455f8b0f02020cec19b93971e962b2c92e8aed058e2cac25990089fab14746af881f10464e5c7ea925d16553f56411881f1abe14749cb86490c0e) (ReplayFast.packedGroup 6 0x308427789ff0cba1f1e30e84c10b2919766228bd7169a18341618fbf0cba4a2447780e302560aa40cc8eb114dd1e9661084ed18251c8e3918b9310860b643d284ed17221f1c3dac00709fa40a419e90328f4b1c8c5c982d90f4a1ed43e3c4e717311ed65c38603272a171427789e1268e293c15487b48f7b0d2c81947b58bba2e1a3d2cb9309da2e423c1c0070eff112c221935a8e472e6c3918ba08e5f079c29082c124de412a391cf2715851b6e298935885b31c8c397878305b22e4c6108ae1183a1e6453386db09ca27da36dc1eb05861dd4612822723061b6c83b4775865e20b216cc7a50e461dd43bf84e115ca29ac4b682c301d607ac16c86c90e421afc88a8c3920d6094c96c8c3b0a3e088c3d5c5b91fb11e963c1872f0e461e662e091e08f071cbc30187230f0630745c98c21179e2b8416184e513ee4d1c53381eb1fde1b240f58789184646dc61285b90b961e623c1c72f0e461dd43d284e1186e2f4c5728a6b058607ac154878320e22d223c1c4e7186a07ac4b680eb25fa49b461d8c390b7245343c147a78b723b023d2c603268e1ab627086ac8e5f1e843d292828bf30b1c18886db0bf21cba3d2c77f09c23c9c57247a18f2630823ccc6bf0e423cfc29f82230a3e16ba3c9cc270f1f3c9c570478d8b8201dc13e4783800e172c76085310c3a220c27384ef186a27ec2f28f7f0a060d247f093588eff138461b43ab800e0cf49ad936507551dee2f285c50bb11dd62708b968ecf163490445b58a62172c2da473588ba3cda394c0bd08a51c8e3918c0f09c2302a391c4e309da307238fc4ed13e91c5619493168e131c24191886c8e1316e41fc86470b611b1e4698ec70bf60c7211bc0070b6e46cc910852b1fba08dc13046b98e924bd218ec3f925ae2dac26d4237a5ae0e7411b831d24951a4627e85fb0bea135c2d384f88cb3208492785a50ffd16664de81eb13fd165600384fd0f6e469c27c455b88ce1f5c27c454195c6124457045138b961fc227cc4fd0c91120e97a846f85523ec2230d31325e90d5e111937e85670fe42dc88d309b63d6c234813e833b13f428e40fb8b7618fa079d34120c502761958331149d023e30d86490b8a0c442f385988093172c2f24047a6a205d2022c2ef0529005619181428027082c4404011a66a0432003c19d0026027400a8047008a023c18080070efe1e64935927b0a26004402484811c1e079c3d085871c4d012600a809d011e0c04003819d24d649ec2898461008e47f42c38eec8023004c04e8049008e3a740f387a10b0e3ba2003c2b308c2023c07d8015013a0c040ce8011000e03e41ab91fb08de124c079858510ed11be0ce809d10fa49ec4634357800e005400880f908c2067400980451b3a0d5c0d991a124a50ace2308015013a023c180819d0022001c318861701f203cc2378811118e03ac159446f88c2004c0238011000e124c07c83571d45118604780fb002a02741808011000e4cfc317878d10ee3c2c3ed882b01f203ac080881a811f023c7b5809c811f03ec04e933f011e1e321acc5210a821d7c396892508de48aa1abc015008a25ec1b38d9c83ef0cbc7ef409d813a22340fb809d1e1212ac00a84c109de1ef41ab81b303390d5e0228011000e1a420fbc09d24d5004e003801303ee07c217fc5bb0b5d02760ce80150672027417f87b5002a06cc184878323ca48320fbc013000e436400a920b03ed0bfe04e82ff09de20ba17fc33900290b7e1ab863e8253039c7df40ff8d723a7c10f8ec8813b1fa402282df05fe04a404e80ff119504a600880070a2e485204ec48b1e8a0f14022809d01ff04041ef8e3e813b1d9c32c875f0e12142c02288a308c20d6407f809d090503fe07f8e3d02fa04a21acc015008a038c0748db103661f1a04ec50b002a0114008800706b2379c04e855a890700548ed8361238d11860248047008a387c7698ed901fe045c1acc42708c10bfe3c9844709da1e3a16fc48306b2390c3ae860d05ba012402380450f321e4c17f845d1c763b5c79282df0a2612143298f2d0a3e23a2241c7ab06b30054003804512f6004404e8d4685ff0d643cc84910f25023e78480fb10fa00540478049008a004400380f91e160674363897b01d606cc802880481e722cc45180f3105d0ace02391fb1b9903ce00a8047008a004400381011c4647ec8fb809d836603ca00ac2ff09063ffc00a809c813f4cbc6ee409d813a087438a8594813b027427c809f008e479c750872323fd027627c809f056600543918595043a087c8f640158026005400381f70906027417f42b3802a120c27c82ff00261c7c15993988e3f1c5427c804705eb049c5b442b3a1be02762c3830c802b1c5400a84f905fe0044009809d0566045c42e85951bba409486f921706190ace02380451c3638c204ec0150e520aac27c811f024e049417f8045002616546c98e0521be1c7c186401589f21ca404f808f008a0acc3f082a505ea0054702811f1d09005604e87290fc20a94047809f0566004c00a87350b2b13e40238595023e3acc10d8eca8b2b011c022823b9c26086c70e409d8e521f84152808f013e0acc27c80fb008a001c00981f5110e0794709811f1d65005604e808f036e1f8404f82b309f2011400380131ada00541958e19047202866b4811f0489005617f809f09f2028402280150026))) (q (q (ReplayFast.packedGroup 6 0x26ca4cac095014a06da4c9c1510e9d26360f181e515d1259e290929492630ce404b881a808f011c0b949258daa3712490c5010a060cec3ff4917861207da47ed257101e076c474c0e31195239e0f58c5a8e37089c2e392cb0e364bd2471c88324b91e9e1fc87a691974464943933691930a8499b47118d8a1c440bb478d86621e32463cd3f20c522ce8248276915b49a484f48a38bf617fc7bc489b8efe40f4054488f831e4b0a0cdc5c5055606b2079c19b066e03ca3a1c7db24cd001e0038742911b001c78e488b800e492a443c007243d220e00391a68e27001c38942cd800e0b32440c00716311b3e00386ce85c3001c170487d800e429a43dc00726f521de003899490db001c44d486b800e3f6a42ec007224d0a4e003829290a7001c8a24843800e4cf2417c0071d2d20ae00393649037001c9ad41b5800e06d2405c007101520460039032900b001c99247ff800e3f82220c00708810b3e00382ce8ff7001c8c647e9800e464a3f0c007226d1f1e0038dfa8f43001c73c4793800e43a23bfc00711911b7e0038f768b33001c82140a9800e02a22adc0071e95008e003802285b307ec39b419b85b2066c60f87e101e61e8430187c683370b646108bcf01e6156c3c989690c0627dc0cd8ae101ce4294605819f14ce07ac93090068ab70b645e7855b01e630845708599112a0d0c53392a3168918b615490708b33180c3d78c0b09c61b7c60e455b8f420b662ad8bd70c5a03cc3bf86030f5e0b622adc55b0c5a180c079816f033e13bc9b389bd0b320aa41a1907113a51f6e07680e912611f5e0cd83548ab718b42ad860301e61f1e2448c108f4b13f432c471f871e259a36fc4fd10424b344c9462d8c5a1f1c3168c110fae03cc19584e109ce30d409d931d0dbe0ba403b909102e11b7e36f886d25f6119c1d2462d81e61c7c2ad87db0f4a1fec3f4845d09de281450184910a460d0c4e9862d13791fee19484ef26ce28147b689bc8fd316e431f85f10d5a13f446947db82de156e003871f01e60cac2ad87af0be63a9c1a390568f5f067c25082e88ab703cc195872309fa1ebc09d92a51042156c3fd472389c213b4607471f8e3e13bc4ff471f81e60cac2768c1309c230dc27e83470f5e04ec9528ec70ff619242ff8f5f05323e6a2fcc4fd10b6263426d43119efe15fa16cc4ed179905be277871e81e71c8c16c80f302de0c4461085f90f6a307c3f0879914ce1dd4612822715c20b0c0f591830d7a4b622fcc311184205bc079872305b217e460f87db0fc313ac4fb47db979e180c9a38a6705521f6c6128ae103d61b023edd34714ce0fe42dc8ec118462b8429081eb1f9214fa3dec7491e8517e61888bcf0e4625a42fc89f715c21b8e0cd80e7242517e607982d909fa05bc9ca85c520520c445e78c2110f6180c9a38a670bf24a8461245f9800e1b8c2e7834b11cd0c4616c80f302de17e43da83110f8d1b7e2dc83f925710c460b780f30bf21dd416c87b50f321c8c2738c3f14da3104291822706722d2c1638c2b0622117430986de8f6b1edc3da45f98bf21ef43e3c4ef09ce27f23dec5f90f7a139c5ea47bd8bf203cc0b78603268e1f5c2738a6d05520d44372938b15cd19761fc84da8bf303cc16c87230bf219723d2c4ef13f119769ca85c50cb91dfe27789ea8cbb197427788fc8cbb13bc32e89bc8bf30b6439180f302de1dfc2fc478f9242367a3bfc4fd272a171430193470f1e120c3bf89168f1f295c56682c303d64e2c3c487490ef62f623bfc483146a197616188530e9217622fcc60317ae25bc27789ff268e29bc15483510dca4da457445eba18a136a1acc007052607da0b7c7a501e61c8c16c8c1109fa05bc60590a515c20b0c1ac88951dd6299c9c88c2286b33684612416f89fa13b4606896715be117416180eb10a63fc43a486cb0ef617ac60a40f38e460b6432e816f06b203cc61385f9000e223c3bf40f3984e03cc2fcc4e7188503ce61380f309de2812079cc270f8e2d440798a750dc6312c2fc845d18651b8e27e83f90d22136c88f92d68bf3148c11385f881e713f49a38f5f0bda03ca279c35104460a8413d43598cba0d643c784e71e4e2b9a1acc2d902de1edc3c182d909fa05bc3918359179e1b8c279848b0b2a147430e819911de2d12371c60b183513ce00387b70a16101426386230ebe1da436c86eb09e62d1430e84f9053e1ef2279c2c7116a40247d78353019a053c098869309e50d6616c84fd06b2122c24885950a3a18740cc86e311de2d1a1acc2d902de13f426085950a3a17dc7b2885b09ae431c2068df908f23ce20b7cc1106b2309c0b7872305b213f4203833909162d1430686230eca1d7432b86cd0ef6392c611435998220b640b78407091613f419c865d0e4630642768b430c1a0d643118c150eca195c3bd440789fa1f6a0b7c65d05b205bc60884fd080e122c3edc59527261f4e2fb84fa880f302c61390a509fa2b847b6862914ce1d7c3b283310cae1dec6118407184a16ec2ec863f0b8a17b427c416f98220b6427e865d0e46306427784ed13ea2f3456f87db16863db430e8a650b2a0cc42458629200246b43af80e303321b643e9816e8fb7183431288ef0eca066432b851d0ef6122c1ac8c148cbb0b64610865d0fae308427e84ef13fe13048e7465d984219743ebc4e7187d19763918ae905b2) (ReplayFast.packedGroup 6 0x16744a7817716ca03ac7078b7e8b3b038430686230ebe3eec32a87d70b3a249a3ebc0e10caa258c3eb890b0c1a188c3af8fbb130e237c0bb47d782ee261c30686230ed21bac3af8fbb11fa13b44bc46558c1a188c3af8fbb01c219540bb89cd101d195632a860d0c461d7c7dd80e102ee28b4559465581c205dc198916d0c1a188c3af8fbb222603842be8c928b3b28b40bb457d83ce495a070c59d0afa251431487690dd6038495b89108afb03842ce930f155e290c0f1857d01d62cea070d30f01c216744e840e198aa1f5c2ce80e1157a19545b682ab0c164a22070c6290ebe07ec39685230caa35148cc8ab503b60e1c27680e08faf16743eb8c55168120c659f84e716751f5e55786558a46079c6a2459d8fae167432a883092c31da43758ff2906323ec277895a8faf27242ce860d0c461d7c7dd87d7106232323ebc9ef222626ea2cec59d0c1a188c3b486eb0eba1b343af8fbb12c21f5c62a92b714b6243a3ebc9610c1a188c3af8fbb0fae2454516892e94b7183492b8ae9251125864b089c98556183494449618b3a183431187650e62188418587d7056a2584990862114662b641538f031e0a160c26049618c1a188c3af8fbb05824acc8898a588faf31542ce47bb854e296a2cec59d0f76313c30686230ed21bac3af8fbb12c2468c155880f0fae2722567c8f509de24d23ddc7bb0cab0aac32a47bb8c1a188c3af872d0f7616740f38d7c8b3b167415586550b3b16744b0477b89fa1dea2cec60d0c461d7c3969199070e1eec0ed852303f63eec642859d03ce2b3a718c27d239209fa4b0c96117d138be805923f12b5389e49a8e1d89da24ca70dc93b09ce24d26bec9bb191b13bc5684c85990a29845168ad6990b1eec62bc1e703ca28ca567cacf09da2b422aec55d266d312e62b84e919192ace4939113150d258630686230ebe3eec4b0911315ad291e62b84e319091f6e7b68a468e871f6c3a189bc8f2742343c94a1189de2842070c59d15650366087811101b20382392c0ad0e4924c619b8930964f0cb489f46d3815a1b4a320c0190c810e162fd8384802714d40094015831e00520e6c01f039914b62968c4a96430c7c59342f985f22c8264dcc9b0b5d1c9601987248e3b060438e476f80521dba172c58105c921ee02e887a90db0a846be4641801a21b2286c1250a190e161c2864085af16ec16b49a3986a268a70cc5b7201d12b625693308b3b1e342ce8a229c1f05dc6f68b58895b4ccc88384ad150138162de855092ab381424884ab12a938164a9849f175537ee2fb88a28af339542bc4975871a0e2c4ba4df7822e39326f3ca0f09ca31ca6eecddd09de13844ed4ddd96ba13944eb4d958ed21bac95b4b7b96c2139c5bd4d93975a137c5d74797a522139c3cb4c89a64e322225fc4bf1e5d1f1e1a383450f8d118e2318be29adb06cc96f80d11b89034e09d91dd26320074069929a989f260c2778906982302446084c4189da3102580cb1f09ce2c02515c0d101f10af613482bc942313b447f494d8c36165224bc94d0946125c5ad4a099412284427884e5189d285e50b84e709de28aa50bcc8b09d6285a4dfcd6d138213b44df4d6d89de13c45774a119412284490d4c77888a113440d4c69886210cc3244c618c1618345b64b379fde495c59b45758be615d2629cc61183f314c2718c80982731dc5b04bff97fe139c5f44a0d941a307a5afc6091ad925364a684ab16bd2d165a28c1318d1355e91488b907c1307e60f8a14933b355c4ce4d91a5de4baa5abcd9116ad2dfe5bf84e716c9364627484e716a527b692184ef09da27b24e8c9d109de2cea66dccdb16be13ac4eb4a0d89de13b450649d593aa2d4c27889d693ab13bc27689d4945348f45148c889adb182c3068b6e98d717d46354d6994ca138c5354ba9978613a45d44d47a69604dc27e90629a572d742718b5299b713bc93b4c7789c22dd2635c5fb09fa336c27c4c5b89da138c53f4c55866245b254ad32d152a4a3a1e1c3c321121922625c3972069311620a90850b9e0ff2108d1590421308601d803f02e92bf629491cb06ea4ac24e3c9c7138213ac57e428f984231ac2768c8a84230844147827698870a3c6fb4c4189464aaa61fd159270530ee5d58497175d2fce9bb8bf309222f9a61bcc7709c232725b5cb6b21da31da61acc3518f2127c4c24c35895612444c84c2b89be139c6414c2189ce13a462a499d933a128c4c141f58042003c0fa4c1f89e2314a60cc00b00f9304e2768c88982306a41978137181739b403e8dc497af008411c4bd5865e05d25e6c34901510d0619f834101512ef627084e7177928462718a10977f2efc49a849f15f12efe24884ab126d2e86217909e938f13bc4e34b9b832e02a25ccc13926312dae24f84911305289627784e114492d46281855a969b13845df4b4b84164d525a2c4e909ce314a514d23d09de28a2573c4eb15cd2d0e57084e115c905be0b790a518152c6662084e9182d2ba610c92d4935326a42728a6a94eb04547474a6f8d9a4b52502c07702e11ab65cc84e91721053e0a788ee85c306cc3d982e1239d173635685cd13ed280e2718c0a8b9b13bc2728c1c886b17348de843521ad0c4618890d6847f075411f41e983d238ba4ffc22702ed220e441864893a7274c2758b4a93fb274c2728b4893eb230c83149eb8312)) (q (ReplayFast.packedGroup 6 0xce414c49ab8b6e393a14cc9ab16ae0a644ea8005065e18848b689cc90c714ac719886298cb088c20a49ab9356183431288510ebe1d747dd86cd25aa086492b446d88da367a4e6cc77139929de6328a7695472a1c2738aa293570a644ea800518da16fc4d54c6d9b222754002829918ee0a6431089cd939a245a4eac9d50c420a642db86051eba388c70049d58b6e0a644d5c6051eb10a664ea8299137e183416086250ebe3eec4d58c6d09e24acc8b78a7698db26ac14c860d0c4a1d7c7dd86052416392a4d5c60d0c4a1d7c7dd89bf05820a6446f860509da4acc90589aa96bf45342e5861b1d8213e48dd4ab38c1a2142557c6570bbd196e7de925a8ae33aec10f8f02853300147008621094a0a6455783991566163a203c3290466326a06ec3f917e24b5c1188023110e137446980dd0ae10a6600285b70532122c2038e4114122d7c31287690dd635947f98bf2880f0a6424586210cb6101c771465b800a129471d82d70cb50a6600284a51c760b5c3108c6d05310b5e16b803d162d31b670084a507ba38da14cc0051c0214ac6da829918da218a255c4ab1c01196e70086210b1e16dc295865a9c9727044d68a2d13ad38ee0028e010c42388e1828aaf1c4538de1828aaf25e136d63108db5000922ce8ac8209116538ce2b28f6311c1388e15a91d49c1f13c44f2476380da442a0cdce010b6e0ad414787630c1245642a0819b0b5d35f62db852b1af9026602e8059011a02649884df98b9610526fbd2210b9d375e1a58bcc9b7b0d2440843118a620c42531c2ab14c52ace29585b70c36172c5598310846b08d40544db99f2e02a22e8ce6b25c5173e2e885cf0151367e54084e914ed31de3d98c76857b00ec15e465b8c36172c6368ec11ec615fa0eac1d526890f9e30682c70cb50b661f382d894c70a9c5314ab3882a23842c1829526e529ee02485030c36172c27c85311b3e31b41a685910afe0a5c1dcc3b707710b668c782d92641268e7a484a48c230c2c559460f8c222dc43078b828c2318443098cb2906720cc4d1895514f625ca6dac58f1c011d8e2528763148536ce15381ac9b4f0cf409f4da5888e4522695c5cb20fe01241178d2a9b3f186c84c8576899f186c2dd85310092133c76049a1942e171c50c4287920e2684143898e889311246a54d7d857215526b2c59509fa06742fb8989030a13626acc1011c6d353e81485d69a8b10e43244d419ab2369c69c4d2b8a060d320a1c18f028532de283934086f736fc6de42b986f60ae24d9c0a51365324e94984e109da318a646cc8d09de139453f4c6da132012261dc8b518da3d025ddcc3b0922128c5dd469982f203340988699038532364d684e1135d0c7627e86910639322e2738bc299132e3c2738b8a990b13b45d74c2b985632dc2708c8a98db088c095938898cb138453c45799df615e2625c4ff01512f860c78324848b045c122496f8c7e145420784d68e3f25a438f896e943b13842778a1c97272e4c7444bab8276119c1fd84dc909314dc42483f6858b0b1413b4985930a237664384e5143507860f088dc847316e485482390b592e4e1e48e8a96e7060c73246359a9e13bc270890487ef0fdc85443b9877214c431a4b6584ea09fc2dd937496ab16445594b4187160e3453b4ab3898a2aca59fc51d018610c42294ae99bee37e2573cdb90242046c6cf4909840a242256ccd410792356469c8ad9029a369256ccdb3079236d2562c01f07492ace7718f2e955f0a54911841494f7089c6eb4a6f80860e8a52dc7990b21291e76b811f1c3d0a667bf856511c108e614c8238948747c4765821f1d41027e521821d013d290e6e681171c4528f61e48ee883f3152c0fc4a279e020f2477f4a0f9dc20f2477349dd89160f341e58f07043e3afa4e8c4310a39273606190c29393421c8a3925c930b13bc51347278e4e17624bcc61d0b29258e93a8624929f0d2c30e834309fa13e42f5843907fe17e44a3c01f027d251652984e114a1249e49389c509c22702493c4ef09ca2bea488c61d09f123764f784e517c91f5e5128c8109ca28523e4cb551a551cc64ee84e516e51b867f78b328d074aec8cb465598ca291a328cc4b09da139c63641e189de07822ceca6f0eb915062a08bdd09d22f9a2a0c4e709da2f820efcc89264e077a24dc541094e126c57c45579726126c5d544ab8c42163a236c4e709da29ea232ca3709ce28f2231c4e91745117e9948b1c86e32b142738ac886ab22d40a588ee85cf2b9c4de41e189c227c2094c45f08c5046627e85e481c316f49178556800b00144b980e0800b0384310894701c200143108833177e039630687c881971d7c7dd8a2c806b24042488902800b04640708129177e183431287650e621d7c7dd862105821f1440781db000a468c2df803511be12747209321130900d63108d651202390423681671211001630686250ebe3eec40787c5006a0b040fd852321d644f40f080cb09de1d5407284f109ca0dc4328800508ca1b8424d839082530464070849f0956183457c8a0f058204a208cc0e1177e038408c860d0c4a1d7c7dd880f02920b0492b80cb18aa11d44c140cb806a18943af81fb0a4643ac89e81e10eaa032c1b8868320c90466070859d177e183431287690dd61d74366875f1f760b0492b880f0232048c173821906a9167646e80e181c2) (ReplayFast.packedGroup 6 0x2fea258c3f9026e136a1f9c26906b201c2134c03103b609a41f986c5258d0fce314875f1f7600c40ed83f30e5a47aa1f9cd9104d301c429d80750062188413443f180423f2a134c1b3065e0c249a1826903ed0d563108c5112ed0c760d987b3239e067419b8920846b09c49a141c38cf614ca0a7c1c9268901d60f9803080e3155c1f880050f9601d40a781c30c1a18947b687c503b601c425887650cae1d7c39685b9063a0fe411a8ec1070e48ac2758aa0838718343128f6d0f8a1d7c3b281db0e5a195c03884b10b720fe411a8ec1070e48ac4da414f829e01d43e5860d07e200142ab86251e461d7c36c81c307e60d5491d41c38c1a18943af86d91e4603b418e89f306aa13ac5d7414f8f960fc40028557029e284c03a83f11eda00142c987cb0aae053c1f9850b2476045630686250eba1b343af86d91e460b8c7a083e711de4a240e18115016e1ad4351938487e70fc40f0414f8c1a18943af86d9063a30ec4f440758f9618341f886250aae001403a814f124e1d9432b875f0e5a16e418e83f91d8208d41c3922b09d62c7a11ac3f90b7246447be80bd0bb2171442f938f0b62141411a414f80ea1f2c30683f10c4a1d9432b8557000a26ec49382cd1e86269a03ac3f10f9600142ab877b0c1a18943af86d900ea13945638ad3029e22d203ac60d0c4a1d7c36c831d09d630ec56440718b720ca41198b1700ea01c41d58059059e2f843e385cf07e616c23e5cddd07e2155c002831d19b51eae46f89f087e30cdc3d587cb26560fc466d47cb938e0fc679383f08ef71eac291877a87e3155c22d892709fa112c19e85eb07e2206a3bdd2c9137226dc4e089c3058e1dea3d5cf2702ee271c2ab831d124d0b361fc936d0bf60b32398c73109d6137c4ed44b18962249a38fc1db0d891c261a5861d0b9e19242808bcc89873ee426146d18a2634aa363cd95147519165088951120112fe4ba871e89633db464641d98a6a07621fbc5310f550e1621c8384875714dc1fb4369865a0eaa11bc605046d0d663d98782859b1c2436342c5829223e2145c149096109be16582cc802b1b4400a41139682096204bc947245900c619c865b066e025c018811306ba0cf422d835918bd044e323833d22f20a4a04bc031012e196c197862122d60da42e98309075501b619782c48063196c04b83370062044c8a0826f00da0cf42f284bf05160cdc19e832f1036016c02c8e991f1512fe2dd9095087e20aa137c19b0cb6025c19b803102260d7419e86210b16349c62f892504de3d62145d14d18bd044e310865b0062245c62f406d865e06bc581806d1d3202ee0ba80d1269500c619b833d012e066c32d832f0c4202ec0e68113097e0ac48a080310bca141440d805b21c900c68a0835d048605242c585e908b63a446938ebd1db63cc471f882b1eb20a2c0bd841f04ba09bc77c8d8700aa00c4057902e897f196c19b833b012e0cbc8b583690c361794282881b16062c9c03686391a122d921b4c5e90c42066c2c583091ac10b161848368817716ec5818f8522c617b443e40978cb6025c19e8337058a317a04bc0970336196c3108c110176170c7ac920f097e0de205dc19b012e18842e58309017512fe1848358812f025c62f865b012e0cdc19e82c5924a02f4884853300164d2a04bc19b0cb6025c2e18f590bda13e41bc40bb8b1612fa04bc19b0cb618844e682c5066e025c197862110663184312875f1f76489c07183090f96191443e81af17aa02ec1b447cb906e04ac3e54837a48e19223e5c6250ebe1f2c5d4465b8cb626fa419ca3f157a0a9c559477b892248d227dc7b309f6312a32dc19b1e4e283232ac5e30e923eec9594595801a44c22bfc3c91d7115c615382568aaf3c9c4df44bf8bd2377a1eeca9f03ca079c9184379968a0b167938d90853349a48d8419b833614a4108938113aa16fc72082990c0a0f741bc82c50662228a1bcc5bf1c8214a425f9380858b4b8430f8e31007a0de41d082c504ee0dd403682bb207e08342bf44c58aae124495e44ab974613bc4f14211833612ac604862113aa0c340cd82b50422188426244bf96be113a255c58313aa188415a830d051f3af410f8f0484fb138c62642118c5208445ef8d9518b629da108c6290eca195c3bd419b8336188432a826a833716540cd83310b7e275414c83dd042212949c0852f04f9084631089d50caa16540cd833109560a64108828e84fb0d249a2827d04ee01b415d43dd86860a62147c30d097d066e32a819b094a0a3a0cdc65503360a3e41988370ca20a3c153937c83370a6432a819b068620dc5dd8d91051e196c99c419b895614ac4ea82b51c020f7432a819b0ae112ae25586550c423b8c419c6290eca195c63b46558b2a306462a82990c4219541a188328cab306431487650cae22cc32a9323192522ce14c8c191165326e8678648916724441a490ce842316fc1ee830d1d76086c76b88b30421302e2608c0a98331884700858f094a0f6c7004c0b8b1e0c3479748a39146282a2caca0b0532228c50584a51c020a6425583dd0c3a165450448a3929e282233dd34b18322492299c1b3065e302a1bcc61f25c20e841bc83750a663bec72a857e898b13142b841d98596076211fc61f08b208f433d823f014e228a63bc65126460a3a636c2a723a124960d98d6d124926ae19789aa93ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9431f86d9063241dc5ca46d78c124a2235cc311185a406c5ca8311185a105411186d720ed0c4629d80f28417082c0794295934e1b22110d38b0d71082e14a8bab0416160461988450e961d8431482210b8a1814571865514d216fc1888ff108ea306a422c2210b8a176c11085c515c6082c2c08c330caa29a4155916f17a10c4636486570bb60aac18846559b661954984420b84162eba3f8cc31172a1aa61538ba884170a5430f85290c0a21fc2969035073a4ac44218c1b0416221c5f0459d8c3e14a42969035073a4ac44228d72852b0a5453486a90b3a30cc3f88bd115c60a9c11085cb18622ea419b8b948fe3185c1a792408b3b0a5453482210b8a1672354c29514d208842e28581186616764678db2852b2d1c14a85811866390c3af8fbb0b3a076c92b8ae28b3b2d1c14a85811866390c3b486eb0ebe3eec2df860503362b8c60d88df13f223f4188cf8517a10a562df8b470a52088478d854f26a6076c57187c51866185c9738afc84432e046198ae3044229a414a8f6d18590a56571822114d216742db841504460a5430f831103fa078c15392d926761aa435e429595c608845348b4701962e046198e43168d08862ce82210c360a52110c59d0b7603cc3f88b9515c6187c18881fd1776076c7f786c90d560ce411082ab17a12eee5c08c330b3a14c40cd8bf117752f862708c288dff079c96c86bd1f3a1bfc95985e704a52ebe60684ed18350a562dd907f052a0c422f2ce05033516762f28bd1067217945e8859d01e6186c88286050c9210ec19b88ac8b3b2d1c57181fd01e614f4619859d1c851796155834f10fe03cc30d853d186600145d78a69068617945f0850109f20d2c1a48c290ffe13944fc4be198662f7e771930e97ab3fbc557caaf0d912f3621d85e4977730a42708c1a975f30c45718ba917570d0c5ca4ba983c62e668be905926712e0629e80f294c30aac1538a6096e73abc1e58eb296cb45346eb4abb83de07b401145759576139c55a40b9817249120e8c29d03a215bc2b382ed0ae92d7e02b84210cf12b5e62b8ad703c62982559d22315652d5654181e315fd08f6081823c968301b40024b27997e08145bc4b239702139c5b343ab8b7a3cd2167c605059a14ac80d82331e3e0eac16790f51afe3d1c63d4b1f865e2162456c8ad1f050ace25882b284e700ec72c8e8704e618fa58bc09301220d32588c565228d02c605890a286430c848954b038d0a1bd424284271c6a1fba574d2ed03952b2615382ab122908ee11d8cd9043e08748684ac7824a47e408f8d8e849309246ce43c387020f0a11dccd9090208ea562d00322710bd617a8a428f770aac3dd4abd854a391a2dac5b51efe4762559d09924b92426053903091ef242447b4a7b9ba204945744a77852a389413a4a4d80162b1251fd1b107f9284690c9090941b360c1e48d8093e3378c1e48de08d4b02b48b486a493c7421c8a3864893b7489408d83c91c7115fe2bf8eb693ab10cc92e4671850619c2459c5f71165273676984271db118ce2c0863284d7122c170826a9383353c92e452f8b7e14bc0f68554937f13b464b49bb8c0a14ac78f80dc9373421c43983bf06fe135a4dac5c5136314ac5f849a78cae4c223a6c52b128218643018e490e9a456461f8d7d094a4b5c97049418c32180c00e8c3f128120161cb839d100925de1c3919092eb32642738cca92a308d45b2494797d6139c600477b8ef62a0427789b0924b07940f384649243079c0f28a3a8e9b1d34724424b9a7236fc1258dd2922f07940f3890e91f3138465f48d38c32180c459c5fb0bfe3ea2451c0931021165e1c6859690bf2c8c2738b0490672fbc2738c0487773dfc1dd841c8fb72c8c5888b048f97139c49d423987f2464411c800d22951dee2738ca88aaf2fd42ab45f397da139c6014497869636f21eec5f3268d04d6004801b074a3df202ec05d1c05011e03680050b7201c4310853b008e04d419884470b223e2431f428f86624d0a09ac62100da0c2c15a804700e2001429d81f3026a0a3c1958a7b0b1504d629d81f300da0014310830b056a3f74822821f1a2904565d58848808f01b400280710c4214ec08a861103b60f7402392c70f8a125a023c077060e011c1f99190808f1844710807706624d0c35b8173008e04d49c691768c231e3499b822f21690fce1ec83db1e5d0f762c88610822b0f7403680050b720fcc1fc8ec100da1884314875f0db214ec0f98305000a01c42c58ebd153e139c27581150a0b141451b4557a2aa2f92282c7650cae3d0c56844eb8b720cac92684ea822b3db40368a5f000a164c03881490a7614142738a4d022a2952282c06d000a294461d87da87e72a547b68b12855f14149ae426990ee3512036c07104d2188429d83f300da0cdc2ab82af0d6b170419b8f951ebe01dc88c8dc501a24d2c5f8864711a5155e0a783610aad053e13d814f266d155e19785c100ee44646e280d10aad01b6038806d0a7609a41f9862106122d54197801703520cec22042b7856e2dcc6ff42b782fe060471e406d80e20adc310806c8ba714142e985e487bb14ec24b92c707ba1f1215bc0c306760ada33dc0c3219117662c58d26855f0cbc00b81a906122d542ec82af0881176613d822f0881155e9a180f9001a38c2299c197031e2e62224c06f17aa11248c844eb87f2) (ReplayFast.packedGroup 6 0x12b611c84f3194a2ffc0ef84e7095a00142758bb104062bfa256c23909e632945ff84ad266e0a846bb899d194912b611c84f309ce12b457f45119b9e144481c44ad83b608e42798ca506862ec4161899d211d0e663c683990446038c465817323821b921cccff10d863f9416183310f1a4cdc11182a1062a3fec095819914090d4e6378cbb04720cc409d8e75140a038c0cc83530dca3eec0f382da872f08fc101885e847f2edc2738bc881c311b41298a5f11923e942de849508ca08e454a89a104c203841cc917f072e1824312875f1f763fbc0ed823e81c3094c54a846d0472268424a8a5f11923e942328261058612b484781db01c208fe1cb849508da268c155937d15450386302861b0f4e14a40028d5b01c208fc1ce880503b2222a464c4951e4e119224aca8909ce2a92129c253056a297c4648465055626d40ed89251f4a11b42de8885072e26ec2c389b913e6139c24a8a7d14ce0eb44f449f3950229b454689b9075a123c4f4cf01138f18bc78749bba3e638a425e49b5847211b44d089f704c12686275810284a708e49b082528a4701dc308919103b60e1c766425384720cc430180fb22da19445a285230a820aac96882531b2123e69958d9088c7118c6428ba688c7139c23148c98472317c9b08a948ef7076c46445db977a364a1cbcaa109ce2a12130ca5109ce295211cc9c70472336c5058a130582098451488c52656285c3d38a1884c308e466d8a13141618142de863f04c227cc19683270ef627a437986a9142e28642e589b084c318145098a0b0b7a08e466d863f05820aac2ed8a2f04c227a41948d8b0ef5098650585bd0472336c8388e5303b6221450b423784c208dc1cb89bb0665176e155834f0c1a00144da81ac847308e451785db1416271c793885914511e6e0f982b51d6908e63cd8a290c06176c505823906023f744e389f3143223c683582ab25a108e6478879b145223e419a8239138d23e63bd82a70f3628a40f282b503e63aaa478c6030bb63d34505479b8c06176c82f8a0a838f16f430c86031b2e436c294839d100a180444581c71045176e4e385db055623e22edc8f920ea1e6c0f38a2911e2282c50987510bb617144d889a08f371e6c3bd832913d223e44fbcfef1f7626fe3728ff28f3723c450b88f90f3628a423789be8f370a943cd49bf9416284c23d92f5136a2862478c8f111f30ce44f9423993d20b0c3bd8a0b142607ac7f786c90e4245ec29f92fd070e147c11c8a1891e318f45098a0b11e223e450c48f1937e18f450988f10ef6271c19489e90586282c1fa861f0c76368451490db0a520c5c44285811e3e4ac417681ed1ab6222a4dfc9c7141628bc7938a2921b62f7a47cc3f91d8123c64e388f114521ef69c587bc91e3090c50590db0b3a16047718a2f11d33654314488f95a2139c56a48498c2e18c23a1c74312d227dc0738ae09073124425381568f4b37dc2eb44f38c0a4d1a22ec60520a101be5848b2509e62e040378bcb14d21e9422e44f380de2f2c19589bf18e23d3c64b92a511f10da60ed86eb11d101be5848369165201bc6038b810407080c0718ff10d863eec7f286e509e641da101c077066244640b9819904050da6594806f180e2aac1b48ccd16ee4a02307cfbb0f790da65c0806f180e2aac1548b2900de301c1a886e50db241dc1118227199e325c29592d711f101be0378337179501be037916f06d211765a38cbe86d3325c037845d0b760cb419c88f110923e3c708830906d111766668339199e325c594845d0c1e148c41c872b20d5117622e8cb2909313bc5184571945a078c36486bf0ae101be5848b29164a0cbc55588f117022b8c6668b830d921b0c35f8fe5155221242dc92df1f2a0184037859b0446223c2e7913295532aac6678a6915522f2a5c1cae3199a0ce492c8b829703325c2768c70964b2c946644b4789c2325a592c4e7192d2c2651884ef192d2b8e594832f0c0a3f7466792ad0d522f2a554c2c3269d21260d986b5088e0cbc42c8ccd16ee2aa44248c971fba31246a5838d03e633e2554cc9709d623e2534d2ad05d23332515c40d073d27e60598fcc875303ac1d449a78a960e7a14ec567053a455a4b5cc1d15ca03b44fd423b8476290a47ec4bb11c5237e27e85f10bda136427c818f053e204241ec4d31079233e1b784091ce22c24033437b88622e6a125d109145605d2122c24504960dea460c055213521fe61081f08c6734f40ba4407880e2c940f38a40880f2c9455443178c2e18ca16bc5bf0a563d4c11984a5080e4b5c16b420b8a52160430b92b1062e029c14e8f8320b9055e571815717a2082c19c8b46852b0a5499c420b90fe082c534487f82ae2f44188916f18591fc60ed80308417082c61786f3854e08147fc8a2c8d730a945d441578fe21ae4618820b185e055c53485c70a4a1bcc1a18b468fe3055c53486b90fe11d2e1a1800482af0c4461685bf0d7230c41058c2f0b8e1814155937d0bb630cc3a487510e963eec37589f922a6055c87d8ff117291ae61888c2d041630bc35c8c330c1218943af8fbb0b1e38040ed87c511811ae615586b910fe29a40f192f50e923eec51688c19fde2eac5a3487f8e9627e443f8b95118225aa43fc311185a16dc422c60521f51d2e188921718591ae61888c2d0b6e18142e2841504461ae453482a906a2)) (q (ReplayFast.packedGroup 6 0x53c08181150c1e322208ac14f022a06a477880e0835306bc047814f01c20aa44ff8da8829f03840a781a903be26c410385c50905081e0a781a901c21e9c04782110de606ba0efc14f03521e9c047800701c2077c163825304222ffc9c881ae83bf053c0d487a701c2090c11c89a1011e0b741038355008e08fc11383708353001c070855703be06a42ed41df811e0b740a7823904ae32ec02392ad03bd095e301848884a70aa47d98c3a811f023c2ba808f0472053c07082430f2e268412c82c304ae1ae40f192b316fe1b241fc86bf0f4e4b641298223272242145bd4257811e001c4184253811e2d8c2738b7c8423001c4a341a99de22c4a08ac115089206ba08ac0070be5023e0a780e1047206a40478605022a217c2448b13035e0dc46ad82a9038e2c0438d8177136217142308350822b023c302814f000e038411c81150912084464485db08de356c0e39309040e17142e389b104c1084607082af2671071e2c081c6822b03840f18cbb07ce001c419928101c1023e07081150422023c65d8ca507ce07ac7d5408f8c0608e40a78489044e0d5404780e1000e4a045ff42278c0608e40a78489000e03840f591150e661b2c7f78fc91911084608a845f035e03840478fc92229045608a8b0110be117c0a780e1048608e430187af162606bc49283710f4e2e140bb411586d20452103c239029e03841218c2b13420de208ac14f000e0384121823917fe077c08a89a10f4e0d5435c8396835306a410381af1b2a0382103d2c70c5106be003888e8353053c202800701c2090c11c814903c606a42ab89a119123fbc365876917e618a20d4c1e3054a3654312925b0bc64acc36486ab0d7e4cec1278257040e009c352414f81c2053c0f18d90829f364407080070a82317c11c814f16ae06a4778846283530cac164813b064a088c55e414f81c2001c3168540800f001c0a780e1048606a40368b57168a094c10841a9800e03840a78621066a0d4c231875f1f764ce46c8408f81c2090c4928a9f09ce2d52003c295047206a407082431342053c58f80070672116c036835516f60e5c30682c7044e420c2e9833b0db207ec04783150a0e04ac6dc41159986139c6484007963e04542dc83f9035e0acc7ca8f5b0b5a16cc92f8006852b0a5411c81a901c2090c4d0814f08ca0ce45bd8e430ebe3eec1cc845e88cb038479381e524e22c021ccc0e11e4e4ce41aa4295963e08e20a7c29510be0a546c88239065e41a42de877507320a54070817708ca139c0a78b1c88cb053c57f41e9854e07940f44399852a06a411c80e1048636444d08370852b06a411c832f01c2090c1cc8605052a0f9c834905f0b6e040c23143e781c2090c11c8c6f134208fa14ac1a9073203841f38c6f089225d44d885c50529112635480e087cf08e4302832f01c241a482f85b70d5219421ccc369194a08e45a28775072e06a4070824313421aa41aa43979e7a33120d7c1af08910de65d984e717890da6070938b0e920a9c2ef42e3945a0abe1538aae84c308e4070824302062ed42738bc684b32cbc2738b34835306a411c832f04b241a465d425998be08e42ae8b1f03bd06a662f80e1047216e42de927f1972077c2ed814f854e079436040e1829e0ce4070414f84b20b8c11c80e104c2053c2e086b520a2458c0d781a90bde173c5f8426181c20964171845d04c232ec03681de829f096417185c101c208e482891630be20abc65b83371056053a1aacc8b17610b8e11c825904c2125407084651e4e2c7c7d2426185c60964070860304720cbc82f8fa5091209843ba8aa308ca0b0c49291b685c708e49b0825981c211b41718b5704720cbc12c916d168a379447c865085c708e4197825922da2d146f28651066a118c6d18d9084b331bc1a9875f1f7609642318d910fe23fba12cc33500da2d5c5a2819b04a7076c3e28d9081c303841a1825908c6094c12c835305c61d7a1a9cc6f0c4a18a43058355188213a463a417382e6088c8df42e39f7631bc6c88fef03b6066c1bc40e184b2317c263854104a631bc0708239029200145ab85930c1a18943af875d0db21b34150846307ce3d0445a82e30d3223ba150c13b0e29096612982a104b2139c070883306d2217c1a9823f058620cc65d83690472079c15591b70a463262150c25904a603841b4823900ee0e5c15081db0d8a4b1c3148f5109590a861b484e705423c9c56842a184724cdc1508510872f08e42ab8b130d8a1dec288425984a603841b48259008e08e44198397164620cc65d836904720cc4275813b1cea217c6658a0501c622940cc880f03b63eec99b86e52221096612980e106d209641cc8ccb068608fc6d1885e8733323c65d8369047201dc2759191047e0e1c1cc872b0f4e217c655806f05861cd21ccccbb24561e9c037425984a603841a18399171e155c5f38369047201dc56a8259180611d423c8473200111d6799919908ea2bd212cd1910f4e0e1c12c8c008abb3c9c589439984a603841b483991e4e0dc21ccc25301c20da411c80770662157458986c503b60e622aec25301c20da4793823900ee4b1c314875f0eca1cb432b84ad03b61572256c54312ee1c421b4c23909e62ffc65284ad11920d0c5e18b1d047213cc4ce82c30c52400484783690ed12326256823909e632945ff81df000a13ac5e182031639) (ReplayFast.packedGroup 6 0x2b400380891dae02c470f8033070e052428580f50082146c73993850d421a7c331866b11aa019c8c48edb080a03362178ff48163022476b80070292142c07a80cf203a3b6428d8e7302fa0694350866301622352044c0892102387a044c0330292001c28580f50112120423f8ed31db203340ad8e73270a1a7c3358067080a10248d78ed4819b00cc0a480070a1603d4066840500ce19bc351938503ff146473940cd9cb603340bf80330292102c03386690d2604c42638f6309963b52044c00709160b84019814901ea07fc37d866f0112019c769840508123b547b184c7040e396c0bf9020840f05248d7815b1db22c3c73941ff8292001c28580f50d161a8c37393851cb6056c739408986da0f1c019850b01ea1ff41d983af0ff23b642ac808908523b5428c8edd1ce63a941218aed1d8a091c6c28ec283eb235405690ac820f4b1c3ed40038dea1a141d78003020d077e2188454835f474c25c414d8796120408ad03b11a903d608a8e73029a053c08a8e730082146c07a9117037103d608a8e730a3603d46b58027015a01040a4814f1422115c22780a7083e10bc2168433080a3b4c76a806706e619a437683eb1db6164c8c3823d08ba296a0d4c8db1da5053e1ef8eda81eb03d420d81151ce6053c0b28dc91a0e045c0928e1f1dae0d6c56d40f581ea113c08a8e73029e05946e481251dae0f7c0d482bd1bbd06a608a8e73029e05946e481251dae0f7c96940f5822a03d4739414f822a39cc020814f037203d628d8ed7148e049407a8dc8829f045473981871c3e045c0a741598672044207ac03901e9053e8278dc8829b3b5c5238125202a372208ac1992552064c0cc81a88163033c9428ed1004e0f148c48f7f20e6397c76a87591cb60524467408d86220e4a034d0151c3d01060558d07018602f40608ec51ad639cc0288027011a3b740a78041043e013474d83c5040e4b140348ed3231204542a589810cd63b0c51582831daa10847e74069811a3b740618ec5017a35ac0a78041258a009c055804d078a2c42020c14f011a3b740608e73017a35ac0618ec501560254049865f0cc2198c376866b02b20f1410382111b9206bc76c804111b63b4476d8565077a443c2eb836b1daa164c204842307d501061e280272312273402080b11db63b0c0348e9b1c2e41342028149029a3e4c8a78e5a80d3269c2a5840519ca090c03441af835e3b5c0138515039246240208edb270e101470b80691d36090c123854b19ca3b0a0e4c3c516223b6a0d7c3cd07963b4476d8e071da505660468edd018239cc10386610cd6197c34980c11ce602f46b580c31d8a024c0ac8dc902aa07fc73b86d31d36090c761914303920c3c88e812f1cb505660d78ed70cc219ac32f86f5029e023476e80bd1ad6009c0608e7301863b14055809103be07d47698239080a056411f83db1da21ff476c825300ca41343698243044d094e0a4814d1cb603446ae423f8cc219ac33183e11aae3d842d48ec321461b4c4e6814d09a6396a0acc0c31d8a02f46b5808d1dba053c330866b03be08e40d78ed70cca1a8c0608e73080a113c28581591d0508e639c8e170486091c113ce9b0cee3b0a0facf7f01860f5c96941df9daa077c0fa8ed283bf06bc76b865f0dea023476e87f908fa077a0faced50cc219ac0468edd017a35ac0618ec5258a381c0fa8ed0835f053c0468edd018239cc05e8d6b018602ac10382111b9206bc1ea8b1125a5084633286a30cc219ac0aa90791be5081e0be81df8c8e3b620d7ced3029e023476e80910cbe191c76c8b030ed6387a0a7c0c11ce602440d4408d817a35ac01380c11ce602ac0a781df1db206bc8c4808d009a4aa4090901f1b9102360d78ed30852077c76c80c31d8a0a1405e8d6b00a2030473980ab0cbe023433a81791cb506be0d78ed703be3b640a78ed101863b1405e8d6b012a02441ea8f831f023dfc1b584c71daa109420483e90e0a19cc0fac2a721a9077e0608e7302fa02f46b5842b01863b1414281af1dae053c7688e930cc63b6c1ef809103be46248ea8fed1efe3b5486982431f31077e73988d503534aa409081a8835f053c76880c31d8a0a1405e8d6b004e01440608e7301560f349bc865f035e3b64215817d0ce906be05580c3017a35ac0608e73029e3b4401383cd26f24754330866b0cc6049c76280950126341c0468e5b029a05e439286d300ce01942868e931daa3b0c20282431b9210a41c1914321e200fc769831f0b561694672837d139e158c2a7408d8cc219ac32f814f1da2030c7628285017a35ac0138051018239cc055808d0cea05ec70f80d7035e102476a84d30cfe051c0a486d303970c8c76141af80d2019c1238149229e3b0a046c0910126023421484251da63b548d784d310223e1a0a7c0c31d8a0a1405e8d6b004e01440608e730156341c46d8ed30852053c76b83cb26f2197c33a817d02f205ec76c8e5b1c3e475406b8091011a044417c82fd10ba072c26892ec829f236c769842901863b1414280bd1ad601440608e7301560f640a78fcf0cd604548ea41a98ed6372208ac043004e4b142a5811503ea090c0348405134d053e0608e7302f205ec72d8e5f1c3d04561d18d4b080a37cc6e440e199ba18fa047c4f92695001e11c80e10486053c081811506e2038404782c12566038400382390486))) (q (q (ReplayFast.packedGroup 6 0x1fe20880611ce600bc9b8822480c300bc02080611ad610b4208818080c3017c03083c51efe4622030c03300be37240308e5b02a23b4401b80f503ea101411e406180a200bc0198dc901ea018470f80c71ee23b640c1880b0502096476989cd090a02b47eb407d8fde121434686fd2125018606b901680bf00bc123842d07b208fa017c05f1db2018472d802f1ad63b5c1f18041016202d4762842d0822096415e8ed3079601f40a491cd011101f623e80331b9203d48cf865b1da211dc0d787fc80bf00bc6b58411086e00cc6e480611cb603240178d6b1dae03d4020805f1da202dc03f807d0292003c832850d07fa19f404084c720f502de0198dc900be3b4401b843700c2396c0648053005e35ac76b8041048602dc007803b07fa4ba474d84c70b260f344008e7310ee0a041178ec3038208a4359864f06da098205bc05f1da20e0c21b80331b92018472d80c9005e35ac76b80f50082341c03d814920ca19f434980b71ce6062c20081cd107e131c098817f1c3e422c08540b78066372476b80611cb6032407a90650d0202dc0ca820683170cc468380fa80bf01840178d6b00be00cc02081d7007a0ddc43890e11d620e9c43b818b0b9e398a0b2c51908a9019e06b8147068242aa030c02f1ad60f8c0208d07085a10440308ed900ce052403d8d890162003c05a83ff1d8a16ec136863e80cf019c26a8041005e35ac0308ed91dae05949a08185233e39cc5878ed082cb00cc020802f1ad610442168ed71b92059403d8d89233e4914005800f1da2196c09f83ff08ee286c194889082cb01040178d6b00c23b641f1815d1ce602cc0584067808200bc6b580611db210442168ed70066372407a849908263d8c1fe815d1da23b4c1b58e7308ee0f1c25b40618822017c2698191107a267c00f800f0a6e1b5403e85cf21ed00be76b80331b92018401780671ce602bc0aa82951db2059472d84d31ec23b4423b82111c3e29d4285881e8423134c113867e82cb019c73982951db200cc6e481551dae03240bc8207032a02dc34092f704223b4434f8f610d2a4e7205bc6a1016d019e76b805f0066372407a80ad04a63b4c1e588d50506396c0a8850d00ce0594768428387c60a0c9b58ed884a70f8c1418ed904a64dac72d425386fa00cc6e48151240a094a14ac3e3050702b405841bb87ae3b6a058ced51dae010421680b108aa00cc6e4802901ea01046838405082210342078d6b1da20f340fa814902aa05447398e5b06b606ea058ced70066372407a80b1088e10347688273879a11dc4b4412fa61a1362058c04104e6425c10092d31bbe0f3c15e8ed31ad604bc0588e5a84e73b5c0198dc9005203d476883cd009a197c37a87fd04c33b4c12cc37d1fda3b6a12bd03b0099094e02f80331b9200bc07a88d503ea10147b1883d098e019c72d424787a23dfa11cc51b047239ca11fc40d044a1db47394067806637240a880c90cbe1984349866b00ce04c211ec0331b92396c0a880ad00823b442868ed7085a060628d845480cf00cc6e481510082060476c84370fd21e8403342279d1a051a112c2251da600cc6e480f5008202cc113865f0cca1a8c11e814902aa35ac24c919f09a6462476c8b031c3e06348669121067e21aa11ec42d0082115411cc0f50a1614540d2817d1db1089e05980331b9200a421680f5008201341e28452844b00cc6e480f51cb603240a58179005202cc11286a10d3e198c34a804d026205948c44225816600cc6e48e5b02f2052c21680f5008206942858451078a137c4004211806637240a582111dad02de020886b016e0a4476240b78066372406481790d2e04c4263804110d60a7c76e80f5016e069414b82251dae089c769837d07aa3e3489a8531077d089e0bc805308523f0a112c50b085a143c2848ed8842300cc6e480b30d1e143476c8ed10f823d8476984c707962002103c179006637240648e1f01661dbc28686971da204c40b2c4c71ec104be216850b00be00cc6e48041005e04bc739851b030a223414081650102060c70f829710a61e8406b8ec31d8a091c1038065029204fc1a0810a840f3b0c76b866d0cd21be435787fd1da20ddc45c840d0b261054891910d1d35059676b8051015a11f421386790e321be426387fd1ec23b42097c051084e00cc6e480f5008205f405781551f9a069414086a110d61a240c68e1f090a4d22058c0331b9200bc02884270a1603d4064818102a2022476b851b1ce602bc3878ea51f9a1a7c12182810d2a04c409784c7061e08948a48bd71d8502260198dc90192109c07a847d0e3a131c7b08ed10ffa4c0c8324069a4524374223840f077500e60169378806703dc013c0331da2009c6b581651ce6057c72d817902d6001c0a4850b01ea0104683802d016606943508663009a0f148c4842f0eb500ce0138d6b02d600e468380331d36087c76282790c7d00ce20c8d0704e5009e0138e5b02c201a473980331da2341c0448ed707b218fc20b839f0a9215346ef408980b6052407a804111b63b4c1e588d50cc2199433586a30d1e3b6421886cf0b32019e76186d31d89009e0348e73004e02b40198ed1000e052428580f50e1e1a8434f86630cd6235403383c5080a4d8a034c0331da20524003815b1cb601a407a817f0a32146c76c8ed722761a1c34a8dfd098e13347b08ed48067) (ReplayFast.packedGroup 6 0xc01a800120a639ca01ac0011ce600dc28d80031a0e00d201bc0011ce6000c0c38041037100d645980331dae00047398187005e372407a8041036e044472f83351f6e396c26e890d006a12bc0968954803700047398003030e006c088851b000239cc02083390379006e0008e730006061c0ac8ed31dae11f476c801b000239cc0018187008206f200dc00103fd000e70f8ed3005e3b540198dc901ea00a401b800300361fe2001c0370066372401480031c3e031c0178ed51da60dcc21080011ce6015c07a83c507963b5c76d91511dba00e476c81830fde41bc343868d037e1c0437e83eb076a164c8c385c91fae02d40568ec51ad6096c146403980023da47394037806e000c70f8ed3000239cc24284811db23b5c01c83c51ed100e676980011ce600bc76a80f51ee600e4263841915ee35ac381866311a900de0198dc90052000c70f80c7005e3b5476983730842000473980f51da2462403e80371db2120476b8f73098e2bdc38186f1072614ec76d83df01e500e60008e730a2e01040ef40038066372470f80c7005e3b547698421000239cc07a8041080a000c768918900fa3b642188164806f00dc849801b8df61bf4345866723ae4d22001ce1f080a3b4c0018d6b005e3b5407a801b029a3b5a00dc001007239ca001ce1f080a00bc76a8ed30842000473980331b9203d4683919f02ba396c0bf801b1d8a00a405a80031dae00e61ec90ba80070f2c240804d0006197a00dd19f007a09e40b44001800205f40178ed50066372407a805f1da200dc00d803900c20f141ea80891da5018600d805f1da200040178ed5006637240308d6b015e10246f990b90cd1018602f80611da64624045406181060182045c01b0066372402f8ed1006e00040be802f1daa03d4044c0b30f3e2d7a041c02f0082341c839837f001e007c217807f0c7e058c0a290fb00f101fe20d8e0b22110186030802f1daa017c768836f000200cc6e48e5b099a1e1434d87051ce20e2440040618066372402f8ed1006e00040178ed501ea018472d80c90296133403f80f080c302cc04180611c3e142c00d80331b92017c7688037005e3b54000842302fa13d402b80f513f219e40a48663217e013426b918908ce41ca030c0830a16006c0198dc900be3b4401b802f1daa0004211817d00ae03d40208d07018e29d40308fd7029235ac2428ed320e6007c007837f028a01ec0cf80788107006c0178ed500be3b441b780331b9200dc000842302fa015c020844f08ae101421780b30cf21bc48c4839080733b5c0178ed500ae017c7688001084605f400d8038810310bc81b407f9bb61e1200dc01b000201fc0dd8ed308fa053c76b407f80be00bc0208d0700fe462476d842f078215947fa85691dba34ec84f828916423b0a03fc05f0112020c0198dc91da200dc07a804d0cca1a8c25e823902921d0a00dc0830066372402f8ed1006e00bc76a80f500fe387c040801b1da6462412b401b850201042179073003642ca044ced10066372407a82731dad02060198dc900be3b4401b802f1daa000421180f5078a013432f86650dea1c1c8498ed307aa3b5c287912e80ff00cc6e490cb0d16199434486a101060a040198dc900be3b4401b800102fa03d4020804d23120f1421784570a1602040d3405f800205f40198dc901ea017c03f8e1f0116432c34486a101620a0404180888163000403f8e1f011600cc6e480c7005e3b54211817d00ae03d40598fd6811712140d4407f80fe0f1402f802f1daa0004211817d00ae03d4683808b1cb6063405884c7217e051c05b89f90a16122422740b780b6010414080a908663b7414481ca8163236c769808b1cb60664058802f1daa01fc05983c500be0004211817d00ae03d44fc8fcf0a161c0457b8405089d02c606b818d00b600cc0208281015210cc76e828505123b1476190b5229e0cbc319408b816600cc6e4805f005e3b54000842302fa015c07a84cd0f0a3f44349808b0d3a0a04044c1a301030d3c15190b51d8901fe02f807f1cb6016c040818d005e3b54000842302fa00cc6e480f5008200a4059804d0cbe199437a86ed21721a8c14081a5015210cc2178edd1da60dcc3fc88d709ee17241f64081800200cc6e480f51c3e00a4059804d0cbe2c0c0d4407f800200bc76a80331b921334400406780524de47f48e8280bf00cc6e4814902aa467c6b54001805e3b5476c800108423b4c02f87c11da1017e76c805f005e3b5400084211da6109476e81c91dae00cc6e4802926f21984377841f008211dc1b7839108120f946b5880100b2396c0c8829f015101862048d6280730f340598fc50071000602f8ed71db200bc76a80331b9201040cb84310fc23b0c0008ed1006e11dc1b783cd016600e432f86610cc61bb43778391081235ac02c86df1dba23043a9817902f6131c72d80671c3d000602f8ed700020f2c0d44001816600cc6e480291db2065c02084310fc23b0c02f8ed726f2198433580011ad6055403286d3048619ec76240018cc23f1c32f86af0cc602cc0198dc90052065c02084310fc23b0c0178ed501ea01647b7919f0dbe0dec2cc824302923b748c382811d8a3bdc460822b224600040bc86b080bf3b640208431029e419a017c02f26e201fc6b580611ce600cc6e4815500be3b4401b802f01ea0894202918903e9)) (q (ReplayFast.packedGroup 6 0x10b40b0896f1f1e01948dc83fe80cb00642db80fb005d009627e87b7003613e401284d710b613fc0b0855b1022326c88783fb0b4218fc83486050b124d7c0798d33079234ba012c01f09f210cc00d84fd0292067406a80190f6e17c42ff83c3026e05840c7815f027618fc2ad8811052602a48318c9b216e02ac2c985b70b461dc407984c104961adc012814f144e28342bf886d00ca19a435791231de904de2ff85f1078617ec00f84f9003613f40a480d5033a006428584db1936361432c83f90b4218fc198816b15da04dc048844d162e42dc00880f90d6e130401284a501e605340a7c2ef0c5e3a8a0a6c2b71726289c506886d13b63a9209bc01b003e13f426d886b0bf6035494286b7218214cc74c83310aaa00a627c80190866006c3db84fd193612c422988fd005d007e3db84fd003e04dc0d8815b10b6136c2fb801b04d200a209bc0f7003f007c28d897881fb18bc724915701eb09d419940b183e63a8a044cc17172229943548ade806b243403891a2803f03040c480190f6e13f400f8853053e10e41a68821036d007e0c4801f0162006427e84f90bee17d426b885b223e00d405381b7011203d417f827b04ea0fc41ff40f589fa006492e802e806b13f427c85f710b600643db8035015102c600c87b712121e8200fc01909fa007c26d84d7030a17dc831801b09f2447c09d9085132a175a00fc01909fa007c0c484f90bee216c92e8307223e1054002806f2242146c405898912f60d1462a892912ca256438d89a4811305743c94035814e265409d89ea803f10e406087b710a500663db801f036a007c27e819d00324974498844d09810066044801f066e13f40588091089600d402480190bf100d627e8089066e02c404885eb0126007c2eb85a1089a112c0ce8339006a03dc260860305be03be6d886448163007c4984089803e24c4226819d0f6e0cec19784fd067a226c06181f702720ce426080f90d6e18bc00691311d45007e00f84fd066e029c04a80a5085a110c21980b10bd5007e27e8337011203f407784d7085a13f419b808901fa03bc26b87b701ea0cb400f80fb0bda13e443e85a9056202f43b840fd81120ce43db8137028a20ac0fb80fd0c2a0c2207ec14d0f6e022409b833b065a0cdc19c8145113620ac0fb80fd03660c243018950829b0c743db84fd011204dc19d832d066e0ce40a2889b105607dc07e855b036604e42f885f712ba22b411a84c101f2326c13a862f001a15e20a2c7d318d103d646f9050803f13f419b808901de135c1ff801f027e024440d40ef88d2369a044c32d09fa216c26d88370be2119c7a7843912ba0ffa040c35f1ed500f6040893d007a389c58f8ace807b389c044803c811704c498a4089800e24bc045893f126a0224077892c81130aac729892b01ea0222077ce27010224f49568ace81170204045893c807b250c5df8935007a24f407784ef11e9022e49a87cb126a38742c0927b0f0216f429688850416071c04440838b022122040c03d1286180c49a8acf09da24cc9a3890f0116020a01ec145007a02020a2c0471c4d020649d878101020d2c38488a31c4d02063108339010104f62258708826312ec003412fa4f6001a08ac34902170d0c3ff40f5922203c62e285dc810746144974081928602042e280830eae1892040c03d010224ea077c4f3260a243a074d14d0c2a209c90486030a5214f4074859d01de4b9457e8f9305da0ae2077d0e71f3211ac7c181d1256103a630a8827241216fc6cb82ef15f9025e30a84c08033025c8624009803200248b581f081cb1d0c37b83ad215d03669a6855081af323449380e51bb900de48b803681933fdc98680d8818f03a40738ab4816f05c4736807f817a01fa058c649038617dc27d40858c0a172c19d80490c360212057ce0d0335008e295936d03da07bc09e83fb004502b62de860509e63d6400282c92515023610280008117386c49a8e1d0f6a02262708938810b14a42db8df90db610fc7288d9b228635d46fd40838c1624da040c0050c3a13e449c84e1126901f6198807702e61e32030c60912c6157a02fc5bf1b2e22141728043204d01060e2915d1cad00e62e382ab0e8d00d689088a7025d00ce1e98fa6805f0ad40f9803900660a9c0174033807200d401981f3056a1b1451982ab005d00e656b82ab007100f62858006807300f401a81e7007100f6019860b10a100e60f28a38806b0ad45308035007207cc1868eab1cfe00dc08f81251c5a40546ec4039806a29840f982b5061a3aac09380379246078c49e403594c20ad41868f051e060f7c2c8403394c607cc20382b5005f0c3475540298efe006e14f84f8801f210c8da4001800206ec00d4001801e00dc01a8ed1000239cc02083cd205a3b5a007c01b006e3e0c00780331b92000473980f50082341c014929711aa02d46b58ec500fe05a48368824805300bc76a8039006a3b441b780331b9200a433086ef011900e600d8041010100de217801a806b006c1ba8f83255e3e9c5e6801b800239cc00181871da6341c00d83cb23123b5c7f18035082e0d6a01ac0011ce6006c76983cb1dae3b6c28d9386803700cc6e48029006a052400d802f1daa3b4c1b980011ce6015c07a8d07022a1fe40428d6b0dfa3f1c0ae86671cb64a5c06480b50c9a03bc76281dd02d23a6c01d8278806b) (ReplayFast.packedGroup 6 0x36b46e1811d1b1906fe6a083cd19cd048e6db81bf00d63edc4a481c5024608142f48157039203dc1e58dca839303dc6e641c5837e01ac85741bf8096055a0cecab701ce2762091c1570096264203fca4302460672035c07f00d606fc0c38b0c837f01ac03f81bf23e616149b081ae837f01fc7db81bf0c62185c5b782e3152106fe035807f1f6e161c2c28cad03222dbc54882c1145a4bf43648cb10e421dd42a18c5d071e31e20d7cc5d09da31e2035c06b000d06460f381ae80d70cbc834806b036627448e787b3065e03be05b819106762042035c32f000e06cc4e89069016e01ac0688337028901fe3018559037e01fc8f9858d0b7e3d6203fc1bf02ae3edc077804b038901ae197906925be114c035807e837f03bc7db81bf23e6161c0e386f316da231416183371661071e52492bf151d07164a486f3123903be8f98fb70ab217a47db8ab7040a1564077858716163edc55b81e9147206fe18e8006837b13b457c40ef8b1a055c07785491b6e06e20ddce210d6d06e650783cd07963b7a0dbc4ef13bd06be0f18a8e8353001c00c84af0352138c27081b718a6066c0d781db0c162bbc3e2862516a61d7c7dd8fef06862e8a0dbc0070c42111c24e41a992e6001c0d4847309c20c4c89e41a983523c9c8ad41af84fa31ca0d4c1a9035e182c312875f0e5a3eb44b841af95f23db453e41a996821874003834b0352122c9a381af070e44f43058af923be3cca0d7c3dd00ee0cc42e08fd514463df422583ef11061f1c28c91aa835305940d48a1d1bcd06a60b2849f0c69069e5638a42834b068418641a38182092207fca4319b208ec25a87170dea1fe407f419da4aa371a0cac56520fa49720c9c2a72615063e513818b843a00020c3c61724c5061619880fa8307254c270816512ad028e29485810676481c02f855301461904107418182f64d840bec0190c6905ee48b816302f6150c1c6891a82f7245c39986cb1fde244c37583371fe624520b1c969000e13840b141799f3a1d848ca82d482e7017c44241698a52028a0b2c019000d058e00c896c82c3468c1e2838b071a12fc50380e715dd056e25d931482b317d493241558be237ea011d221004502b627580ac82a3385453b414d86621d8a0a2c019269504fe29a8b4a8273063c19041379efa110208cc863159503f602181f881eb1604074405f8b02082c296805f1f3103be197906881bb13cc16740d5a0560442051c6170b022bf42a940858b9e1052034c6250ebe1d9435d80658cae012679f835725e900d619b808480530e548bf402784320182012c3f501b9008e01182d6803f242484e401b8716079c924857c8033006400d894d0982111c00c84fd0036253408c85d5009245343db85f9031e053200cc01b02321edc44087b70036453408c85d5003e02a4061894d0976180c30d8019102231ac00880250c5e15942c080f3073e009c07b8db1007a289c4f882ab1c5d009e00d894d004a160408c85670c5e007c3db861b0baa20448a684fd009217e405480c3003204e409d8d4711a6135c91683f123a9009600d914d09fa012408c85d5003e1edc40885f918d6253425d86030c3600649048025027204ec6a382eb05de2e842bd40258036482400f87b70232175440884fd009200644a78302803f00641a58347158a006c4a684bb012213f40c784db0402230c2078d9701e6180c29388e507c6216c234804900d20d1c1a581190b8a006400f80250d6e0c0c9048567004e289c10c857e804b006400d894d09fa012408c85c509760d1c0c7885b09b601a4461840f07c6239404882010c06149c07b801f9b2e03cc0c78193031234fc56c801f0c5e36c448389010b2e242a00fd2091046403490180f4803713f400d801f033a12ec3db86150c0603540a28019138200a401a829300ca028c31780250c7a0c6c83182eb05de180426a85b31a5a3a8a012c01b003e067405184bb09fa006401287b7028a270401a80d5205241a444d85a125e617aa051c01b003e067425d84fd20521edc0a289c1006a204400c80250052035414980650ece180c30a8011097627242db90690636418c59582dd0c5e25046d8874d027e0b2c17b889523aa2b244768e7f1bb238b4513873a80cb035400d84fd003e05144e084db0b4200943db9029033a12ec01a80a9017a05b442d88110052180c30a8011052627242e2801900ca45dc051862f01dd028e881935701e62b9c56c816d007a23cc143822111f5019600d80d509fa007c0a289c109b616848348d8510b611a42ff80250f6e40a40ce84bb006a02a405e816d0052180c30a801105260064831833305ba03f4121827522ae35ba01ac18f0cba230a014c1450bea1a44032401b803e06743db80290696187400d814c805300a442b80d48053007c0ce802907be163a014c019060e035400f8145004a067409b80a3012213041ec85d7157e190c0c78de9006a3ac4014413781aa1edc1498136829b156c260413780320c1c96940d589fa244400c84f90bee216c88f85f524ba04dc18384d710e617a440b806f000a0bfc06a802e826f035427e925d003e06741ef858881ab13f492e891100320c1c27c85f710b6447c0c784d710e6007c0ce87b7082a0014260806f0ab60f7c14d8816804b009407b40658036175c27c4025803e067427e80250bee17b430a84d710b6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc49a3906901de09940918e6102be05746ea8e7d023a043c77e83c500cd048e44a8603268e048a077c603112a4d1c077848d0247006496740ef80a2015c077833120d2098c6b3825d043e35ea077c331112a41a4131825d00a601440778d5502e235440918efb0432354a091c1b1035608b443540ef912a180c9a380ef02764c1a077c895003203ba08ec4bb034d03be87191c30da9034e07780d2821f05744e8872881ab078c98f40d381a60cac06a811d1019035606a84e10032206206ac10f01d6138406a81118032213a087c05100aa1e2c3be87870ee61b7435f88ea81a7180c834825101a60474276810f0efa1e4442c8fdd0221043e07580d50fba211c42c810e823b014c02a87eb1096078c0e9411182a2043e028805501d6095406a885481a741a4301805100aa034c0cc810f09da047442c87af10de04443fb411d80a2015443087e7022323ac2439006821f41a412881910fd5034e12880d30fd6043c44984e3115204ec0ac9319115e16dc0e640d3861e0944028805509da138406987e70f22044407585b704aa2262069c8591fba1ebc06988d081df001c0778603001612ec091819d034e1fac3ea877d01d6138406a87dd09da1f9c3d7811c834f22543019217268e069c43c88b7115e224c875838b0e81069e02b805509da21d444c8f55113d067600380ef033a048c0d7879909da069a0d7c4ef0f59069e27787be833b001c07781230fd61f0c27887991125048e0288055024620343ca819d0f86039c12a80d5115e212c193885909e2224a0cec123101a0cbc8348191821e224c0bdc4e3003222a20acc05300a201540f5825503a6038c8ee884a821f16e442c88b7021e22ba091c60309de048c1288f590f61048e27781230eee0cbc83484ed0f2216e442c81518f52043c3d1412389de090c028805501d6095407584e101aa13b408e87b90fa21efc1938858823b0cbc0d99069023a215444c88d10b72034a08ec1b3065e26ac42c8111908e034c44b410f80a2015487591010b3503be003801911b2039627088ba81ab43fc3b940cd8ace4c02064c621005d031e29d802e8173406413f409f804216ec29c82310101023e1a181d4810316bc70485b280f3335c31f400b8016001a01dc09f20f9002e035803b010206cc4e8800b0e524b7a005cf6b00d6002c0b180810366274419791cf0076180c8dc935f20e634c47ac862b016e03443238337011d002e04081b313a23edc005807b065e01ac01d860300f246e47ac8b3f20e602dc06886b701f2165411d4081807601ac322804b02dd01ae04089d1089a056c035915f103501ae035800b1f6e3dac03d927b01720d7411d40b99f6e17a2035c44d007603348f9403b81923edc7b5800700f602e401e824906ca21640648f6b017200f47db800b000e01ec12483670f3200ec22380c700d6012c55840c9819203da035c101009601ac70940c78096263451a40b98c0641440038447000e02e4040851c8173001c7b580e5019202e401d8fb7001601ec7b480f701de09246e0816323a2031c8d182c1054e03545b98363105903be0f3870d09de2d52072cf6b019202e4003803b1f6e01ec3018db720e6185c3ac936f070218c419382bf0ad63f740888037189e035616a86c90e42058c0bd91b71c8a261a064c007088e06cc8e7832f0c0627443d980ef1eb102e67db8007017201ee829807a81733dac003803b0b7a111c00580831b6e3edc30190b10bd208ea01dc60303e6439c2de8f591ed640947db810f0172152c2de870b088e020c6db8e150c0621646cc83651156092401d8163039206e205ccf6b088e16f40418db71f6e3854301807f1eb242c43fa8dd114f60392050c6030c2a0f0a04fc43b211216143a2407f81ee1adc9a390e680f7229c28e40799f6e0cbc06481b3049101ae1538a348017002c30b86310b0a3edc0ab806b00f2079c025894905820b5436487210a860e344be40798016185c318858502ae1604025898e80d7002c30b86310b0a055c00ec04b0079002e7db8f6b00d601e40058e21021e385439e801d00f609241b3809e80f701e47db81ca803b00747db806b00f2002c0ed807b040a38840878e150e7a37346c7811f039501ee55b8949033a49b45b6401d803a06ba005c06b01ee3dac1af8fb71ed601ac03c81cb1fd6002c5108b0d195a039c0f381c48017007400581bd15e1002e7db8f6b00d6002c03c81cb1fd601ec0ce80e7257e287a03dc1c50322079c0a88b6d040a36bc6e6811d1b1d01e698a8122803b048c00e858702b218c200ec01d0f3207ca00ec7991f6e002c00e807901aa069a03ccfb7001600740e580791fee414c03f40799f6e002c0d3801d842e084c70a8e2502a200740e5810f01422a440e38a388017048c0358fb70172002c10b82131c2a0854712800d012601ec82a80788173161c31891a50bea49946c485bf139d002e0358fb700161cf40f98e21021e1e6405c81d0801701ac0eb800b034f01ac7b58fb701ee044401e8949120626444c7897d040a079c0768dba822309241b381a680173edc0878111001602443cc807883af3edc7bd8f6b00d63edc65081d706ce290c56381ca83af32840e8c249039700f44a48991257e263a04fc125013d00ee05e803b23c201e2063d211018e275c07589b680ff01fc5b441c98492058c0df88f6838b) (ReplayFast.packedGroup 6 0x2712063c0c7069e048c01a838d25a224842a140c795f61ef453f40538a76014c0638055124200d41c685430e661b2c00e80350016122c49083a9123e28b419c894a818f014c29d81f3124200d430183c517ca2b4c15a8123071a3ab40f0839f0f5e031a029c0350a760f14029803d15f62b4c19c838d00162ae47bd8799160e0e7c6ac40538a7600d402981e7022200d41c681e70016122c1d48fa3066e060a088c95f09520ea2063cfa3171901f6005920080af13bc4d74035806a015c063807d000d038e92b86e080fb01ac18980ed00fa3154071844703b60c4c088411d8c4a1d7c7dd8fef05a10446312875f1f763fbc4f384f11749038e223819a80fb2e5c16186251f7e1d7c0718fbb0db20b540ed819b00fa25aa076c5bf1089031e02b806b01e6001c79380c681a7024c04a87fe818f111c629405780ae30f4003844718cd02b602b803500d633040568cbd11e22ff2056c5bf0c0a3d744c2403580d6015c01a80d3018e30f4076811100de0d0c0564111a1b6319a076c057005d031e01a80c700d6034c02b80ed03c61f141a18b4881db00bc09180ed03363e640888313117e144494c41118336076c312875f0d76093c1118c450e9503b60f190db0f8a327c96e834316790356111928c818f00d45358a5d018e2a5c09180d521b61b5c54c40d594f213a445f9288818f00d402b80c681a7015c03580d3005e0354076819b015e048c86d811115364df454c411183c62f5408840ed81aa2a745e08bfd0552078c5cc8cc10a560eac63340d583b6035454e8bc117fa3fbc15486c917321afc32b8049198103560ed80ed14a63fbc365876914ba048c06a862481db03b4088cb8d0552144445f92dc81db076c1538bd481a729ac5e980d3172d035628888be81a73bc4035403580d6015c01a8c3d066e2e5c06989fb09de3072069c2c301e62c7c607819b03b60b5436584e90ed222fc312403581a600d419c833701da044458f80d4822300c40ed87c50d0503b6189862501ae1d7c58f8fbb0062076c7f787c51665035606a81e30f8a1cc206aca4b135e3c8c0768a7e806b0ce454e82a7015a01bc01a8cc117520cdc5e040d381a62a7465e82a70dfe088c9c586a7267607f419c8b79164e4cac66085cb07724762069c0d312421b12069ca9703c61f1419c8b7480d701ac572408b800e1b44002406ba2b6111c003405781a6015c035815115a501ae04582ab069e2bec0358585023a13b45799361124d01ae30a811080af034c30a806b069e056406a80571902161c92040d582b20aac098834f0c2a180c273808b196a209c64e84930fae314c9a382b503e6035454b4159855614ec02992d1000e13b491b927b088e318a098c131262a061c4cb8999055643e2035c0d300d60546098800a80d7034c4af800724f612ec035815b17f22f945fb80eb12cd034e0a8834f02b20c0c069415982a22b9460e896d01d62b941a18ff31a862e5a0a8c0f317a6028c61c833917a603cc5a48ae50de645bc53540d3969203cc18b80d31871048e15382ab14b9047654592d115a504464138006821f0cac83440efa63203da004c0091d45039630d861500de187418280d38bd20232056cb790de62a72043c1db1831019e1d5819a80af001c30c88270b0e015657d8053990201545d682c303ce3fbc00386c90d961c843b4853f0bc21894643805700a5015664080551e4e321a02acc8103ce014c02a8b5d0582001c02bd27b0f12320a02ac1e7066a2f94003927b190625fc88a926d02421f943994053983a012c4bf405196d632ba027c6f300dd00960b2899a8047008c4df80568047043c1a1802300a6047431240238db2021c02780e5015a008c449811110960b3401280dd115d009601180e5015a1da4375880d00a61c7c012402381ca02b43b486eb1f76021c029805100aa138401180d303b6048c0b288d100ce03bc27782db0466011c3e680e3067e01dc13d91191ece35c2091c4e10db2021c44b88090ee613bc42382a10f7d034e0b28025810e015c26180ee8047138405686d9010e013c302852b004613cc78f8024804714ec0438809112e1dcc011402581ba009407740ad824602b40ed815901a605420acc6bb00ae014402a87eb054a0932091c6bb00ae0144091815923161faa0acc1230d76015c028918b02a31f9c3ea84e10fe61b64043877309de1f7427587ac815b1b64029819b01a602b2091c6bb00ae014402a88eb0fed0396276817b000d021e043875f00a6015c1a780050686043a02bc05301ca189402b8339023b014c306860b106904463b9880c81df1b6403381110ee603ba088c6d910961dcc03340ef89c2213a072c75f0db2015c02980ef00da03948b7881d0ee60cdc42a40e580a601b43af86d901ca1fdc3ec8111033602b63ea87eb0ee613bc27087dd0f5a02b43f941118ebe3eec0ed92570fa9043e08786d90ee6212c00386d90ee61384088410f901a13840b2881881df0ce402b40e58ebe034e35d805100aa43f202bc0e50ebe1b64069834300ad039602986250c1621a2069c8031052014c791886501d61e2a043c053035218a2033c81909c22032029c16500a6019c27284ef1151019e3e684e10f85008e42380231131014e029800700ce006446c406781ca014e029800680af21043b9880280a7180c0a4808700a6015c02a850b01a6)) (q (ReplayFast.packedGroup 6 0x2b4400f8be90ab248e460c408d803e2fa4003815b0131018603081ad003601443af8fbb15a208647f7808b86862e2a00fc01b0686036200dc01f17d2006c06d8bea803f022c5e780df004e2fbc00d8beb167618542f48205011a4904317801f17c627241d68cd9134e06e206fc01b17d6037c52c8b3b0de62b4206fc4f313de16f40138bef0c06006c5f5808b179e2cec00385e9003218fc1028be5065236dc5f18b8b02860eb40968e5c804f2cec56882c10116006c5f58621004d006e00d8bef1676183404586250eba1b343af86d91f76001456882c125aa07f42da822320ee2e2c28992b314b1006e003808b179e02bc5f48b3b15a20b0406f8a5925fa1bfc00d8bed04460fdc5ee40df815e2fa43688bed15a24cac59d40af8b02185c920408b815e2fbc045858724f102be0458005015e076c59d87c515a1022e06f8bef17d22cec30686250eba001c00c8ad102520b047b6865314b214840458bea81bf037c0978bea81bf2fa406dcb3b257e2b4204cc09912b5009e4628be90ab22fbc2c7925b0ebe3eec16a81db0bca380428f8bed0b8e009c9be40d995a23ed45c5409980962f3a033ca3d1dc9003e1a1800e805303b4007c00f005201443af8fbb00ce02640d484c513563fbc0ed819b0c22078c4094099805201443af8fbb01b23fbc0f18067013213cc58f80db261e1f7a06dc099000e112c5b240d98132019c279800701b200644a240d981b2078c01440d98052019c04c84f300a2036c06c8a5081b701443af8fbb01b503666ca8b1f1715026604c802900a21d7c7dd819b03b63fbc06c8ba2813300a4028875f1f76066c0ed8fef0a52181430f84ed09c60b544268bad057e1804233846915764c145284067805201443af8fbb00ce066c0ed8fef095613b470740678052019c2de80eb013216f429481db0aaa20141ce860500a21da437580df01ce078c4d68f851fe627ba073c4e50c3e01443af86d91f763fc40a980e721e6088c0ec888b12fd02660ed860503c61fb47c2809881d713bc270800701d600643e740eb892e001a06fc1652475019e0b2802900a21d7c7dd8fef2475003e00780df0a52019c2c190db0052187c07582c9224a0cd47cc90e708d604140848f91027627b2084c6051c3221ec73741058052003c294806721b6160c06f80eb066a0cac4f640eb80a21d7c7dd81db1fde04144aa80ea820b3fbc5c584ed171103ae028875f1f76076c7f790e705aa1adc0c185e323de076c7f7818305b60b1400389e5065e06cc2e88e5f15cd003e007862122de0c3206fc00f069e4e5a014c0070672006402887690dd600a44938c551fe628ca028c1050c52037c312860b0c4203ac24e90db00a103ae0828629035203ac8a680190c4a037c3058607186e172c30288e102320bdc51f41058c4a18a43048c3481d7189431486090c1603ac65384a318f103ae06f8629133a18a40d485cb0c4216dc771917311b645fa06fc53b0c5206a431286090c1618847938b0d01be1894305862903520ce440a8621005e4b1c384834b00320c4c06984e51385037e19c8513005d036e7f780d985b603ac0c140d5a4ae038c2708b2e8103076c32a81790b8a1af406a4029800e00645df86291b2a2b44011c4e115a5004e011864a801f00a42c180131e52003c06d90db078a156421980d907b20fcc95a86371e56235c37e86670102016446688bd1b0e124c46a40818b06004c79483c50ab2003c219802921b6036c06c92b51e56235c37d868b07360e54294813f0c0a187c3fd8081108503662949355113a310c9048f050672298a014c0130b0600a470040138a52004c2db89ce8027160c06d800f21b648a479585730b06436c29483d5079e18dc972889d1e423a1c6c3840925a622848158292801f036c2c190db0a52187c2bb8d4900260834007922907aa0f3c31b92e5113a310c7438459230235e4556400f876e14a42c1857721b618142db922111c2036400788871ec5036e0a581510b8a0424433408185ba031406d80df24a238fc7338de902fe045c08240298b0614a49aa820d027e436c1e286050c3e16dc9108abf086a0364014826f001e1fec44580db01be49441fe80811c7e399c6f48e192022045c12189931b0d04262c1852926aa0834794813f21b60f14302861f05ba122c0d483e10b6e48841ca839b04de003c3fd888b018a036c06f91491c7e399c0848f2a82a3160c0a585c50a52181430f8573000205440d485b7244209bc7d441518c521d9432b8fc08297160c6a483d5079e3cbc55f81a881ab035420a41318c7e09c489641238a021f82088c52f094a4d12063d37525da0902029c053018e00d4025899681eb0a4c41740c7818e044407a80c7022200d41e289c9024601544af879d131626641d68131056a24243d08c55068624140a18151029618bc07b828b1be9052e4828e951cd2052c07b8df082a300d402a8151131504c601a82ab131604c40a8c48f12fd04c64e38f12824700d402580c702220d2401a83c51392257c4c5899905560eb485a8f008223185492083030b0217a402a894b011a2662063c00b006a0f140298055132e262c051899913920eb419c8999129617a410280010c5e3ba202ac04b0069014e29d805500a600d41c680c70222079c95341118556014a063c0530556014c01a80c725a2466c0bb889509de) (ReplayFast.packedGroup 6 0x189402880470032013a028c019167a365452540478032018418986250ed21bac0658ff314b9009e02384e1001e018401389610c49011e007860b0c1a13845ad400f8686011c037805700a21d7c7dd801900c201c47f882c300e601d401a8a9b14fe129c2389233001e2a6203ac06100a2011c02b806f00e201cc16184e1150e01d40078a8480eb01443af81fb02ce13248c740738ebe3eec99c4071803225146ca801b09c22e32037c057008e01443af8fbb003201a40cd81db01023fbc4a24069a44204f202bc0510032018428284e1009f1b1c569404780c20322014c04f00c200a4023805710b20d0c199405780321f5c014804f00a21d7c00c892727163232027c07100321f5c023800510b20184014833300d2013c02b406986320fda02bc0290032018418986250ebe3eec034806f1b2a015a037cb3d0f562b4a034c019005201840138d9514fd013e0028c1900ea001403080290032076c270808d004d011e00c8a0880530064504802922ea04f402340298352018400c80470c42013c0148a09088e302a027c0191412011c2e084970093111c09a4047808e01c400c87d6808f00646ee8061000a1b4460c81db00321f144934023800e0064037915b00de01240038023003218540434023800e01bc02480190c3a008c02384e11629008e30386150c3601840038049009e01bc00c89a30046315449340238046076c2708069147501be0278049000e006430e861b0c2a181c2f6806f00e601dc03f84a10116025c0ed89a2812f188c3af8fbb09c2038a03fc073000e01bc024807f0117111c41c407f800e0064037806100fe323447481e080ff001c03b804f00e645d403780490032186c3038c5501ba30640ed84e1023901de2f6800700e601bc02480190c3a01dc9a38071144901de003807300de006430e8047186e01bc30e800700e600640238c1300de012424885ed0c3a001c02780730c0e186c00c804700ee37ac3b486eb0eba1b343af86d9243a01fc2508b4d1dde3e84553407f809201bc00380730c3a00640238a2480ef018400c84e117ed01ce0378049000e006403b807f00de013c30e86070bda022c039818500e2196c0ed9171166d022e03f806f0092001c00c861d0116314c27684e103d629e203fc06f000e006430e807f0336076c045d21d0f9101fe03780070092006403bc4a700ed01ee4708a93136646ea037c615000e00646338007088e001c037804f0c2a187430d85ed004a025c03d89a3061201fc4bd406f8176185430d806f013203cc7b280491b6e130404540998092001c00c809881771854003801920b6186c037861d16e21cbc6574099878a01da045c48f1e75013e30e8005009d01de2708034800b0184002404f800e185430d806f0c3a013c045809900ee2b045208bb900722b7203bc0070c2a006482d861b00de012430e80770a4a181c16087550e6e4c8204cc61d0c2a2d645568bb901c9022e30a80070032319a027c00700321854024804f010f138458d404f800e006430a80490c3a013c03bc4e116f1013e30a861b009d012630a861d0c36022c024806f160a2d9c3798a888093001c03b80190c3a17b403080050b6e021c02491b31411012603b80870336076c30e8061000a022c00380270032181c312875f0eca1aec7dd86570091021e0458061000e01dc30e8027000a006430d86070bda18943af87650d763eec32b80990942021c024c0491fde035204cc00700c2181c045861d004e006431287650cae3d0c646408d8c4a1d7c3b286bb0cae01243e28ddc8093012451b408b800e01dc00c861d0c36185462a808b00c200140138c19060a282442c844704ce163c823408b800e01dc62a80190c2a237203bc0070032185430e861b00ee01bc82d8b0516ce1cbc64a4077800e006403b8c1f0c3a0184303808b0c4e1d7c03b8005000e006430d85ed00e202340c280f301324e2c8ad409982262a12045c61d00c200142f6808b00e2061404688131eda126a046c077000e1874030800500e217b40c280190c0e0f1401a86250ebe3eec271915b25fe1f22045c077000e006462940778c3a011c5b5861d00c2011c0028aff16c2009c3038627243a37b43af87690db21bac03b8bb100e62d5203bc4b31dde28541018a8280e717d432190f680c301848b7833900c205940398b1f01ad01d63068609036e4b6a039c00702ca0cdc0398095014a070c5044073866e0ce422d8061000e066c039860502ca06d45748a09065e21fa039c07700e601d203bc07700c201cc0cd8165065e0cdc610833d221246a203bc00700e606cc03ac165141101ce0308b1f02ca187406b406180c2001a036c32f01763712030c06100da0cf43d98165066e034c0398c69103501ce030806d067a05940d98337235601cc03b832f0bda04c4018406d80c21ecc3c1807480c3059419c806d0fad007e14c84028037006c0458bef00c2007c5f5808d00522fa2046cad101163c9c5f7408b803e2fac097809880c3022c0308be914b2007c5f582a703ca1e6c2c28098811701845f48a5917de3db45684061803e2fac00d8061001e2fba030ca59003e2fac00d82a724e62b445f68ba90115007e0308ad10b8e2fb400f8be90ab2006c1a18b8b011a2fbc028875f1f76021c7f74061811a2fbc304808d17de01842f3852517da006c028875f1f76))) (q (q (ReplayFast.packedGroup 6 0x22000c001003d01a600080c680cb00040474063800228fa030c00115d1017e0008e2a80af000407d40558002133a029c0011eb10046000801080a30004828404f80024282026c0010e25011e00084a08087000484f403f8002272a01cc0010add00de00082ac806b00049284031800243ea016c00104e100ae000863e804f0004300402589c2002200ec001268d00260038053000a319c0038001004a2f0400e9347153a416c6518c87163600d40138b79005632f4034800880570e344734027800200945e0801d268e2a7458d8613004e2ff41978b1f1fba32f463f8cc0804f0aa49608da925460d446608223197a1ba441d8414804b000400e87af255a32f200ec0550c69004e000819e80131aa46604001809a00041ef802500610006000804d088a001a000c025000200e467e4001804a00240008013008633d2009c001043e086c6824009804a0134004803700620f6c01583c50026073c7e9801d004e197c37a8cef0166049c6908d1f1e321ff42148d250c8e34a2013c00126f233b410f8cea803b03043f4401385360f6c1e280010c7618e413b80130cbe00fc1e29379000218143018639043e33b40c48407008e00ba009c3db078a1bd400e80131a1a343c3fe836d1a220ec421486471a2500761e28cfb19f20db43fe83b119fe10a43238d0280271bd41e280010382087c68c8d1706da36ac0098481018a0bec6704009809a0094000800907ae00b2004c04d004e0f840128d010ab200042f6863b003a111c66381330012342c3238882804f1564013404d804a000430286030b2200b2021c21d19e500fe0008cf5016a180c10e804d19e6047c67b830905e6337a01cc001043e346a01bc0250062181430183d70b2100c6000802d9a3a087c68040278c0a180c2c54025804a180c0d24025804a347c02180010c0a18ec31c81f307e243641d384190171009600086050c06345469385910b160f5c1ef85591a42348c0c580011a2a02d431d8639053a009469480790852049478c4001804e0004301849d098234d2015c02d005633e2013c00123c5009601f8f56803b18143018107087a079c4ce8cae800300740008361017e408a000c01d004e00c40a48603061a009466891f5208a086c7fe8000804b180c18683c50c0a0f7c6918037004a00f43a78f6d16d500de31d8639023e0494671901500f100c630183670061007630180390c06012c00e803680970014012403986ba0c3200eccef0c7618e400e8121031a01e406780ee806f33bc31d8639003a04843b58078806306cc1358d36804f180c01382910576068469340278c0618140498091012a02fc02582b1007200c4012840719d6009c090876b19a900c63028639006204dc68080370c7618e46788121023603848098ce88097180c1868d26808f04dc01840398c0a457c41581f2804f1814090811b19a606ec66f401d99c6046c6774017804e005c61180270096001a00bc039003a005c0b980f28073001c0138039008e308c025c01909c230e2023c017062e03ca01cc0170602001c0b1804b004e00e44448bd901e600641a18c39173a1b8c5008c5514e21aa462384e30e12112c60a403981e6005c00380298b0200640744027803a005c01380f322de41a4197936700721bcc19c8046804f009c0b280f318aa1732013c02702ca00a2013c027009705945a14039937a0b9c272801900d5009e01c80f3004e012c1a18b8680970074354933917b61b2429586bf0cae4a347549308804f0d0c01381e301e64c2423d85c51de22af46328b9e804f078c3a487511f761bac0139006805300a401a4039803a005c3018039148a2ac459c80f303c618fc023832b165a1aa499c8b4f0d921afc032404793a600644fe4039803a005c301861501e618fc0c980470de61f8c52b80391ca629cc04e816f046e26a2023c0170c06007431f80f30c2a201c56680391ca605dc561832b02de26f411b84e5006900a62708a66804f0b6c0908162803b03cc2de80270052005c31e80f30b7a45b42db801d0c4205bc0238019015a1c8c50140479632040c35486ac805303cc2de863d22da29946b484e9003229b200ec029003a16ec2e08c1709da309200ec0290672007407985b7169e29cc37982c1145a311c36186cd02c6005c0ab805f0202184c97c8168803b00a400e8176805300a418785930672005c079916f0b7a02240238ab1000e0064051803505b22baa023c01701e6011c3548a450096028c538404b8a4a1c9a023c0f3002e17142e3853d14e21aa45754029867218f4079916d0b7a00a419b8b2d1586293c5c889e100c615c2014c5bd0c7a45b42c9802902061ab2014c5bd003200d419b84e31721009e56f84ed15c100762db80f2802f0014613800709c2006461e400f897603cc1a7800f241216348a6801703ce009c155801c804f400c8b080f4803b122c98f83f11f0649f4513401789760074079400f800e001464a8aff1162003c541801701e649ec64886f316c20d2c00c8dbd18a5005e0258982801f001c0028c950032180c3eb934718a50016003800f00520cc400b8005008e009c011804f014e140464d404f801e00a41988017003200141a58114808f0d2c00c8349229a042a002c029001e00140c280610da23154310830b0bb1009e1a1834b0032034c384400f8032018400780270626) (ReplayFast.packedGroup 6 0x460028c58801f00145b3400d800a2a22005c005176d000e00282e9255a000a004c007000a006494e400382ca00242708c948003000c00080190c2a145492e8013001646e47ba800f001a004401a80270d6e0bac17b91d48023000c28a800f001a006400591b91eea000492e8013086617f400880150ac200e40584015800612ec00591b90a2a497421980191eea003c00680111a961854000803720e603dc0a48013002e27042c9859f0a72169c0158f9f02d6107422980ab029e28342bf8a270ce23bd2008c5fd224a14ac4e0400f8032002c00191b91eea03dc28a925d086640a430a851b097600041a3832b021e459c05b88110272009c2cf89c10a52170a006c0190016000c8dc8f75097641cc28a925d086618540008037001a17f4007803f1ec2151c17290851381003e07b84330a2a146c00780d1070a004431e80b6802300ac029816b162e1074229400f81ee00640a290c11d320e14036841d13e9003601a802701f20034169400b801e002c001851524ba10cc814851b09760004008844b005201647b788e508364184015810f005a0084037803c8023003c001800b0002146c00c801100ee0d0c0b68147002a00866d8862f15cd005648d84ed1231003e00580030a36005401e800f00220d0c0c1807702da04ac7f340118c2a000c28a925d0866002c008851b00ee00840ba400f8006145492e843300160044814851b0976000401480591ede239420d84970056043c181800f005b365c4e08e810949003e00180190012138400740158006145492e843300160044814851b002a112c0148059092e41841818db0805305b469f805b10210056001851524ba10cc00580010026146c25d801900ee114c0ba816d002a0cac0a3814521ce0912010c32b118d00463d9881b017a4b7a005c0030a36002c9048feb15ce05f2005c0030a2a497425d80010c5e2c440058010802710cc061893115d9004600b804f144e31b44f8400b80061454317925d086612ec00080191ec2004407e800b07420e9420b844b062e151442c8931138216cc18c83328017000c317851524ba12ec006800a8023497401088ed0017013c06691d4800701f400891f3000600cc1ba83d30329000e009925d1ed60bbc7f580030016000415a801904763dcc03582f5230a2472009c00100163dac1778feb00061714576823b00d61eec2ee40119ed6002c18186150022004c01489e2802700440058f6b0606061c17580a08023000400582b51ed60c0c1a580030c42004400b8187089a11140098349002e1114226834b00320024285904110d6138407f4029a29a0bac0214013826608248ce40119ed6002c18182ef00e9000e8f98001001607cc15a815b002e152c7cc8083077e3c1c87391650032185447185031ee604340018f750099000e1248ac880030114016804500063dac8f9801900224974806800107e200ec00991d90b76015c2c6825f1b4a16c2009c04500063dac8f980011c42004492e819700323dcc8af83f1021a1cfc0148031002601c45a840139c42002400b828f002500c61ed8a6e8053000c008925d008a3dac8f9800107e200ec80685c1088e10742c691290a6a43ba000c01124ba140400191f3008a006430a85bf0a9645b4018825f082a00a42258f7d083a375c00040298022497462a80190b7e00c40ad80030a023dac0058453162e0bc407b81a30c69004632380108027050404340118022000c28e4011800610cc02281890a32030481488e322be020c3d24003808a006430a80610976005c121850b0a2a146c92e9029005a10cc028828f01ee004c2df916d22de00c412f814300060d2c01489c10f4a4214295844b00c63d8400882eb15b236c415b8a0d172647a44f8400381ee3dec89880af060636c40018d4d11ed004e022851b005a0a3c00c84bb0a2a1854028925d0866018400b801300ca18bc14e804908a6030c0c740498a2a011428d802d051e185425d801900c2004c02885c100920172009c39f149a017c00985c10092125c16940658a2a0114904900d0976014412180650ef203dc9048feb0a3612ec00b806715ce01fc461816101ea0874786406581ee011425d851500a2005c6f783c91be9017624b805c80a349744e488db20e62c442b6889d07e1004630a8f7b06960042022c04501860114148805100160aea028c04500a2026c05280f480a312ec148845300a20aea02ec0f71ef612ec00b8243010218bc6d8807f13e101160398275008a015492e843300ba01cc13a804500aa23f43f0881b068e01e422940558a06048a022c44d011247cc039827500ba024c04a8f6b11c6112c0058303008a0d0c30a80190b1a191c088807b00d1011630a82eb00aa191c022815500c90226225851b012a024403982750032145400a814d011218bc045408981ee497400486152412353404689c10ac20224008911a811b3bac04f8d5f23a9022e13a9209008a3a8a007c00f0035022627188fe810f03dc0df824909c22402040c0f700320024573807f09c21e3c4be407f807a12ec0c091a280e70174039801300a201e630a84970606490455991d480e701cc03bc4bb0a2a02f44ea845280e7017447185010a0601cc03b4071801601c203bc0bd015101d64ee8a4280e7002c7b5807186920c0a037c181124501ae00d8007004b0064012401f8032)) (q (ReplayFast.packedGroup 2 0xc01280128007001c008800506b2007c2708011000a00740178011003a003400d82a90046005c008801d0006005402585031022024c281800d0016005402a8085001201041a4800e8007011c0014011800e004400f401781e21922008c4e309c20042002c007003200144c24015800a22f2009c00518f9) (ReplayFast.packedGroup 0 0x600040034003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28942 : (runProg 6 (evenMask 217) (s28942,get4 s28942 0) p28942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h95 h104 h106 h107 h120 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28942 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4262 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z919 20),Z4997,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1921,Z5633,Z1921,Z1921⟩,⟨(R (R u121 Z2964 121) u125 125),Z7181,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4482,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5270 u106 106),Z1129,Z1129⟩,⟨Z2198,(R Z5762 u106 106),Z2198,Z2198⟩,⟨Z3415,Z7436,Z3415,Z3415⟩⟩,⟨⟨Z503,(R (R Z4741 u76 76) u106 106),Z503,Z503⟩,⟨Z1427,(R (R Z5377 u90 90) u106 106),Z1427,Z1427⟩,⟨(R u127 Z2435 127),(R Z6394 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3663,(R Z7690 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4861 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,(R Z6993 u28 28),Z2694,Z2694⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4299 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5024 u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z5666 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7219,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4548,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5293,Z1182,Z1182⟩,⟨Z2253,(R Z5792 u107 107),Z2253,Z2253⟩,⟨Z3471,Z7497,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z557 4),(R Z4777 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 Z1485 95),(R Z5399 u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u57 Z2509 57),(R Z6542 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,(R (R Z7746 u28 28) u52 52),Z3754,Z3754⟩⟩,⟨⟨Z777,(R Z4889 u76 76),Z777,Z777⟩,⟨(R Z1760 u106 106),Z5530,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2748,Z7052,Z2748,Z2748⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4371,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z5206 u90 90),Z1075,Z1075⟩,⟨(R u104 Z2057 104),Z5689,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3254 127),(R Z7256 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4592 u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5325 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5833,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3534,(R Z7550 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z647,(R (R Z4795 u76 76) u90 90),Z647,Z647⟩,⟨(R u95 Z1591 95),Z5437,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6894,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u1 Z817 1),(R (R Z4942 u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z5564,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2818 126),Z7088,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z247,Z4427,Z247,Z247⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨(R u57 Z2091 57),Z5726,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,Z7337,Z3352,Z3352⟩⟩,⟨⟨Z436,Z4655,Z436,Z436⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5353 u90 90) u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6190,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3613,Z7608,Z3613,Z3613⟩⟩,⟨⟨Z684,(R Z4832 u76 76),Z684,Z684⟩,⟨(R u95 Z1640 95),(R Z5467 u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2640,Z6938,Z2640,Z2640⟩,Z3860⟩,⟨⟨Z873,Z4967,Z873,Z873⟩,⟨(R Z1868 u68 68),Z5601,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u57 Z2939 57),(R Z7129 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4271 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,Z5004,Z954,Z954⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7195,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4496,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5275 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,(R Z5768 u106 106),Z2213,Z2213⟩,⟨Z3425,(R Z7445 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z519 u3 3),(R Z4746 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5383 u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2449 u107 107),Z6422,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3708,Z7708,Z3708,Z3708⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4866 u76 76) u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨(R Z2713 u120 120),Z7018,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4319,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5672 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7227,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4559 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),Z5301,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2257,(R Z5798 u107 107),Z2257,Z2257⟩,⟨Z3510,Z7508,Z3510,Z3510⟩⟩,⟨⟨(R Z569 u28 28),(R Z4782 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1535 126),(R Z5410 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z6566 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3764,(R (R Z7752 u28 28) u52 52),Z3764,Z3764⟩⟩,⟨⟨Z787,Z4925,Z787,Z787⟩,⟨(R Z1764 u106 106),Z5536,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2761,Z7064,Z2761,Z2761⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4382 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5213 u107 107),Z1082,Z1082⟩,⟨(R u104 Z2069 104),Z5700,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7279,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5333 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2300 46),Z5845,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3568,Z7582,Z3568,Z3568⟩⟩,⟨⟨Z652,(R (R Z4804 u76 76) u107 107),Z652,Z652⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5446,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2598,Z6904,Z2598,Z2598⟩,Z3827⟩,⟨⟨(R u65 Z843 65),(R Z4946 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),Z5570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2838,(R Z7097 u28 28),Z2838,Z2838⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z270,(R Z4435 u107 107),Z270,Z270⟩,⟨Z1114,(R Z5249 u107 107),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7379,Z3372,Z3372⟩⟩,⟨⟨Z453,Z4678,Z453,Z453⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5357 u90 90),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6226 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3617,(R Z7616 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z692,(R (R Z4839 u76 76) u106 106),Z692,Z692⟩,⟨(R Z1658 u128 128),(R Z5473 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2647,Z6955,Z2647,Z2647⟩,Z3864⟩,⟨⟨Z881,Z4972,Z881,Z881⟩,⟨Z1893,(R Z5611 u106 106),Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4278 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5013 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1954 104),Z5656,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3033 57),Z7203,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4514 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5280 u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2245,(R Z5774 u106 106),Z2245,Z2245⟩,⟨Z3437,(R (R Z7451 u28 28) u52 52),Z3437,Z3437⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4769 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5388 u90 90) u107 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2467 46),Z6482,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3718,Z7715,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4871 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R (R Z2718 u84 84) u120 120),Z7041,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4332 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,Z5049,Z1056,Z1056⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5676 u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3118 u128 128),Z7244,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4568 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z5315 u90 90),Z1222,Z1222⟩,⟨Z2261,(R Z5807 u107 107),Z2261,Z2261⟩,⟨Z3519,Z7516,Z3519,Z3519⟩⟩,⟨⟨Z621,(R (R Z4787 u76 76) u90 90),Z621,Z621⟩,⟨(R u126 Z1546 126),(R Z5422 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),Z6638,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3780,(R (R Z7768 u28 28) u52 52),Z3780,Z3780⟩⟩,⟨⟨Z799,Z4930,Z799,Z799⟩,⟨(R Z1788 u3 3),(R Z5545 u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2769 u125 125),(R Z7072 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4394,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5225 u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z2078 104),(R Z5710 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3323,(R Z7290 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5342 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6062 u28 28),Z2334,Z2334⟩,⟨Z3575,(R Z7589 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z657,(R Z4811 u76 76),Z657,Z657⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5452,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2608,Z6918,Z2608,Z2608⟩,Z3832⟩,⟨⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R Z5589 u107 107),Z1846,Z1846⟩,⟨(R u127 Z2866 127),(R Z7105 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4099⟩⟩,⟨⟨⟨Z289,Z4450,Z289,Z289⟩,⟨Z1119,Z5253,Z1119,Z1119⟩,⟨(R u46 Z2143 46),Z5745,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3378,Z7412,Z3378,Z3378⟩⟩,⟨⟨Z462,Z4704,Z462,Z462⟩,⟨(R u95 Z1373 95),(R (R Z5364 u90 90) u107 107),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6342 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3635,Z7639,Z3635,Z3635⟩⟩,⟨⟨(R Z702 u110 110),(R Z4845 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1668 1),(R Z5479 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2657,(R Z6972 u28 28),Z2657,Z2657⟩,Z3881⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4983,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R Z5617 u107 107),Z1899,Z1899⟩,⟨(R u121 Z2952 121),Z7154,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4283 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z5017 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1963 104),Z5661,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3048 121),Z7211,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4531,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,(R Z5784 u106 106),Z2249,Z2249⟩,⟨Z3446,(R Z7484 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z550,(R Z4773 u76 76),Z550,Z550⟩,⟨(R u95 Z1475 95),(R Z5393 u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u104 Z2489 104),Z6506,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3729,(R Z7728 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z758,(R Z4878 u76 76),Z758,Z758⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨(R (R Z2741 u54 54) u61 61),Z7046,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R (R Z5199 u90 90) u107 107),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z5682,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),(R Z7250 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4582 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R Z5319 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2266,Z5819,Z2266,Z2266⟩,⟨Z3527,(R Z7524 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z632,(R (R Z4791 u76 76) u90 90),Z632,Z632⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5431,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u121 Z2551 121),Z6887,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3787,(R Z7813 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R Z806 u76 76),(R Z4938 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,(R Z5551 u107 107),Z1797,Z1797⟩,⟨(R u126 Z2806 126),(R Z7080 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4403,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5237 u106 106),Z1103,Z1103⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5715 u106 106),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3337,Z7303,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4643,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5347 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6138,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u46 Z667 46),(R Z4824 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u95 Z1634 95),Z5460,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2613,Z6924,Z2613,Z2613⟩,Z3841⟩,⟨⟨Z859,(R Z4957 u107 107),Z859,Z859⟩,⟨(R u104 Z1855 104),Z5593,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z7118 u28 28),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨Z294,(R Z4475 u106 106),Z294,Z294⟩,⟨Z1125,Z5260,Z1125,Z1125⟩,⟨(R u46 Z2154 46),(R (R Z5756 u106 106) u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3385,Z7419,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4737 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u95 Z1379 95),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2423,Z6370,Z2423,Z2423⟩,⟨Z3645,(R (R Z7650 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z707 7),(R Z4855 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6985,Z2662,Z2662⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z4993 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1905,Z5627,Z1905,Z1905⟩,⟨(R u121 Z2957 121),(R Z7168 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z922 20),Z4998,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1923,Z5634,Z1923,Z1923⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7189,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4484,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5271 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R Z5763 u106 106),Z2204,Z2204⟩,⟨Z3417,Z7437,Z3417,Z3417⟩⟩,⟨⟨Z509,(R (R Z4742 u76 76) u107 107),Z509,Z509⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5378 u90 90) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2437 127),Z6398,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3665,(R Z7693 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4862 u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,(R Z6994 u28 28),Z2695,Z2695⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4300 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5029,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5667 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7223,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4554 u106 106) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),Z5294,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2254,(R Z5794 u107 107),Z2254,Z2254⟩,⟨Z3472,(R Z7499 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z559,(R Z4778 u76 76),Z559,Z559⟩,⟨(R u95 Z1487 95),(R Z5401 u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u57 Z2512 57),(R Z6554 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R Z7748 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z779,(R Z4896 u76 76),Z779,Z779⟩,⟨Z1761,(R Z5532 u106 106),Z1761,Z1761⟩,⟨Z2749,(R Z7058 u28 28),Z2749,Z2749⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4376,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5209,Z1076,Z1076⟩,⟨(R u104 Z2058 104),Z5691,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7268,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4594 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1242 57),(R Z5328 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5838,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3563,(R Z7568 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z649,(R (R Z4797 u76 76) u90 90),Z649,Z649⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5443,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u1 Z823 1),(R (R Z4943 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z5566,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2821 u120 120),Z7091,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z267,(R Z4430 u106 106),Z267,Z267⟩,⟨Z1109,Z5245,Z1109,Z1109⟩,⟨(R u57 Z2095 57),Z5727,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z7355 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z440,Z4658,Z440,Z440⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5354 u90 90) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6194 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3614,Z7609,Z3614,Z3614⟩⟩,⟨⟨Z686,(R Z4834 u76 76),Z686,Z686⟩,⟨Z1643,(R Z5468 u106 106),Z1643,Z1643⟩,⟨Z2642,Z6939,Z2642,Z2642⟩,Z3861⟩,⟨⟨(R u20 Z875 20),Z4968,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1871,(R (R Z5608 u106 106) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4274 u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5005,Z958,Z958⟩,⟨(R u46 Z1942 46),(R Z5653 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3021 57),Z7198,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4498,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1148 7),(R Z5277 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨Z3427,(R Z7446 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z540 u76 76),(R Z4747 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5384 u90 90) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2454,(R Z6442 u52 52),Z2454,Z2454⟩,⟨Z3712,Z7709,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4868 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R Z5511 u106 106),Z1724,Z1724⟩,⟨(R (R Z2714 u84 84) u120 120),Z7038,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4322,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1047,Z5037,Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z5673 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,Z7234,Z3106,Z3106⟩⟩,⟨⟨Z334,(R Z4562 u106 106),Z334,Z334⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5305,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2258,(R Z5800 u107 107),Z2258,Z2258⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z599,(R (R Z4784 u76 76) u90 90),Z599,Z599⟩,⟨(R u126 Z1536 126),(R Z5413 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),Z6602,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3775,(R (R Z7757 u28 28) u52 52),Z3775,Z3775⟩⟩,⟨⟨Z788,Z4926,Z788,Z788⟩,⟨Z1770,(R (R Z5542 u106 106) u107 107),Z1770,Z1770⟩,⟨Z2764,(R Z7066 u52 52),Z2764,Z2764⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R Z4383 u106 106),(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1088,Z5214,Z1088,Z1088⟩,⟨(R u104 Z2071 104),Z5703,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3317,Z7287,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),(R Z4614 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z5336 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2304 46),Z5848,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3570,Z7584,Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4805 u76 76),Z653,Z653⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5447,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2602,Z6905,Z2602,Z2602⟩,Z3828⟩,⟨⟨(R u65 Z845 65),(R Z4947 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),Z5579,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u127 Z2862 127),Z7100,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4090⟩⟩,⟨⟨⟨Z284,Z4442,Z284,Z284⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨(R (R Z2131 u106 106) u107 107),Z5733,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3373,Z7398,Z3373,Z3373⟩⟩,⟨⟨Z456,Z4695,Z456,Z456⟩,⟨(R u95 Z1368 95),(R Z5358 u90 90),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6294,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩,⟨⟨Z695,(R (R Z4840 u76 76) u107 107),Z695,Z695⟩,⟨Z1659,(R Z5474 u107 107),Z1659,Z1659⟩,⟨Z2649,(R Z6961 u28 28),Z2649,Z2649⟩,Z3866⟩,⟨⟨Z882,Z4979,Z882,Z882⟩,⟨Z1894,(R Z5612 u106 106),Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7148,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4279 u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5014 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z7204,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4515 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5283 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,(R Z5775 u106 106),Z2246,Z2246⟩,⟨Z3441,(R Z7466 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z545 u107 107),(R Z4770 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5390 u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6490,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3722,(R Z7716 u52 52),Z3722,Z3722⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4872 u76 76) u107 107),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1735,(R Z5522 u106 106),Z1735,Z1735⟩,⟨Z2719,Z7042,Z2719,Z2719⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4334 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5195 u90 90),Z1058,Z1058⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5678 u107 107),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3119 u128 128),Z7245,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4570 u106 106),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1229 u84 84),(R Z5316 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2262,(R Z5809 u107 107),Z2262,Z2262⟩,⟨Z3521,Z7518,Z3521,Z3521⟩⟩,⟨⟨Z626,(R (R Z4788 u76 76) u90 90),Z626,Z626⟩,⟨(R Z1547 u90 90),Z5423,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2547 121),(R Z6646 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,Z7799,Z3783,Z3783⟩⟩,⟨⟨Z800,Z4931,Z800,Z800⟩,⟨(R Z1789 u3 3),(R Z5546 u106 106),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2770 u125 125),Z7074,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4398,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5227,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5711 u106 106),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3327,(R Z7297 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z5344 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2336,Z6102,Z2336,Z2336⟩,⟨Z3578,(R Z7590 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4816 u76 76) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5454 u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2610,Z6919,Z2610,Z2610⟩,Z3833⟩,⟨⟨(R u65 Z853 65),Z4954,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,Z5590,Z1847,Z1847⟩,⟨(R u127 Z2868 127),Z7107,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4114⟩⟩,⟨⟨⟨Z290,Z4462,Z290,Z290⟩,⟨Z1121,Z5254,Z1121,Z1121⟩,⟨(R u46 Z2147 46),(R (R Z5753 u106 106) u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3380,(R Z7413 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4734 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R Z5365 u90 90),Z1375,Z1375⟩,⟨(R u46 Z2370 46),Z6350,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3641,(R Z7641 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R Z703 u110 110),(R Z4847 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),Z5481,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6976,Z2658,Z2658⟩,Z3955⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4984,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1900,(R Z5618 u107 107),Z1900,Z1900⟩,⟨(R u121 Z2953 121),Z7155,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4286 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z5019 u106 106),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u104 Z1966 104),(R (R Z5663 u106 106) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7213 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4535,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5288,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2250,(R Z5789 u107 107),Z2250,Z2250⟩,⟨Z3449,(R Z7491 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4774 u76 76) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1476 95),(R Z5395 u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u104 Z2498 104),Z6518,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3742,(R Z7732 u52 52),Z3742,Z3742⟩⟩,⟨⟨Z770,(R Z4881 u76 76),Z770,Z770⟩,⟨Z1754,Z5526,Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),Z7047,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4346,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R Z5200 u90 90),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z5683,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),(R Z7253 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4583 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5320 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨Z3528,(R Z7527 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z635,(R (R Z4792 u76 76) u90 90),Z635,Z635⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5433 u106 106),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,⟨Z3789,(R Z7828 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z808,(R Z4939 u90 90),Z808,Z808⟩,⟨(R Z1813 u107 107),(R Z5552 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2807 126),Z7082,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4406,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5238 u107 107),Z1105,Z1105⟩,⟨Z2083,(R Z5718 u107 107),Z2083,Z2083⟩,⟨Z3339,(R Z7322 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5348 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6142,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3593,(R (R Z7595 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z679,(R (R Z4828 u76 76) u106 106),Z679,Z679⟩,⟨(R u95 Z1635 95),(R (R Z5464 u106 106) u107 107),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2629,Z6925,Z2629,Z2629⟩,Z3854⟩,⟨⟨Z864,Z4958,Z864,Z864⟩,⟨(R u104 Z1856 104),Z5594,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7121,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4198⟩⟩,⟨⟨⟨Z295,(R Z4476 u106 106),Z295,Z295⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨(R Z2160 u58 58),(R (R Z5757 u106 106) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3386,(R Z7421 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4738 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u95 Z1384 95),(R (R Z5374 u90 90) u106 106),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2429,Z6374,Z2429,Z2429⟩,⟨Z3647,Z7669,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z710 7),(R Z4857 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z6986,Z2663,Z2663⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4994,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1914,Z5628,Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z7169,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4266 u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 Z926 20),Z5000,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7191,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4486,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5272 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z5764 u106 106),Z2207,Z2207⟩,⟨Z3422,Z7440,Z3422,Z3422⟩⟩,⟨⟨(R Z514 u3 3),(R Z4743 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5380 u90 90) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2441 127),Z6406,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3670,(R (R Z7695 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4863 u76 76) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,(R Z6997 u28 28),Z2700,Z2700⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4307 u90 90),Z35,Z35⟩,⟨Z1025,Z5030,Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z5668 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7224,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4556 u106 106) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),Z5296,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2255,(R Z5796 u107 107),Z2255,Z2255⟩,⟨Z3500,Z7501,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z561 4),(R Z4779 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1498 u125 125),(R Z5406 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2518 57),(R Z6558 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R Z7750 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z780,(R Z4899 u76 76),Z780,Z780⟩,⟨(R Z1762 u106 106),Z5534,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2755,Z7060,Z2755,Z2755⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5210,Z1077,Z1077⟩,⟨(R u104 Z2061 104),Z5696,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7270 u52 52),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z387,(R Z4598 u107 107),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5330 u90 90) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5839,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3564,(R Z7578 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z650,(R Z4800 u76 76),Z650,Z650⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5444 u106 106),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2589,(R Z6899 u52 52),Z2589,Z2589⟩,Z3823⟩,⟨⟨(R u1 Z830 1),(R Z4944 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨Z2825,Z7092,Z2825,Z2825⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z4431 u106 106),Z268,Z268⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨Z2105,Z5728,Z2105,Z2105⟩,⟨Z3355,(R Z7359 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z446,Z4666,Z446,Z446⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5355 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6202,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3615,(R Z7610 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z689,(R Z4836 u76 76),Z689,Z689⟩,⟨Z1644,(R Z5469 u106 106),Z1644,Z1644⟩,⟨Z2645,Z6942,Z2645,Z2645⟩,Z3862⟩,⟨⟨(R u20 Z877 20),(R Z4969 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1873,(R Z5609 u106 106),Z1873,Z1873⟩,⟨(R u57 Z2945 57),(R Z7133 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4275 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5006,Z961,Z961⟩,⟨(R u104 Z1951 104),(R Z5654 u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3022 57),(R Z7200 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5278 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,(R Z5770 u106 106),Z2243,Z2243⟩,⟨Z3430,(R Z7449 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4749 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5385 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2458 46),Z6462,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3715,(R Z7710 u52 52),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4869 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5513,Z1726,Z1726⟩,⟨(R (R Z2715 u84 84) u120 120),Z7039,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4326,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1051,Z5038,Z1051,Z1051⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5674 u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3107,(R Z7238 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4566 u106 106),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u56 Z1202 56),Z5308,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2259,(R Z5802 u107 107),Z2259,Z2259⟩,⟨Z3515,Z7514,Z3515,Z3515⟩⟩,⟨⟨Z609,(R (R Z4785 u76 76) u90 90),Z609,Z609⟩,⟨(R u126 Z1541 126),Z5419,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6614,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z7763 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z794,(R Z4927 u106 106),Z794,Z794⟩,⟨Z1773,(R Z5543 u106 106),Z1773,Z1773⟩,⟨(R Z2766 u125 125),Z7068,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4055⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4384 u106 106),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1097 u30 30),Z5215,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2074 104),(R (R Z5708 u106 106) u107 107),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3319,(R Z7288 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4616 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5340 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z5855,Z2310,Z2310⟩,⟨Z3572,(R Z7586 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z654,(R Z4806 u76 76),Z654,Z654⟩,⟨(R u95 Z1600 95),Z5448,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2605,Z6906,Z2605,Z2605⟩,Z3829⟩,⟨⟨(R u65 Z847 65),(R Z4948 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1833 4),Z5587,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2863,Z7103,Z2863,Z2863⟩,Z4091⟩⟩,⟨⟨⟨Z287,Z4446,Z287,Z287⟩,⟨Z1116,Z5251,Z1116,Z1116⟩,⟨Z2140,Z5734,Z2140,Z2140⟩,⟨Z3375,Z7400,Z3375,Z3375⟩⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨Z1369,(R Z5359 u90 90),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6306,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3620,(R Z7628 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z700 u110 110),(R Z4841 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5475 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z6964,Z2651,Z2651⟩,Z3868⟩,⟨⟨Z897,Z4980,Z897,Z897⟩,⟨Z1897,(R Z5613 u106 106),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z7149,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4280 u90 90) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5015 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,Z5658,Z1960,Z1960⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7205 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4522,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,(R Z5777 u106 106),Z2247,Z2247⟩,⟨Z3443,Z7470,Z3443,Z3443⟩⟩,⟨⟨Z547,(R Z4771 u76 76),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5391 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u104 Z2485 104),(R Z6494 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3724,(R Z7721 u52 52),Z3724,Z3724⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4874 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R Z5523 u107 107),Z1741,Z1741⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4335 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z5196 u90 90),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z5680,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),(R Z7246 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4571 u106 106),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5317 u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2263,Z5817,Z2263,Z2263⟩,⟨Z3522,(R Z7520 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z628,(R (R (R Z4789 u76 76) u90 90) u106 106),Z628,Z628⟩,⟨(R u95 Z1580 95),Z5424,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u121 Z2548 121),(R Z6694 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z7801 u52 52),Z3784,Z3784⟩⟩,⟨⟨Z804,Z4932,Z804,Z804⟩,⟨(R Z1791 u3 3),(R Z5547 u106 106),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2771 u125 125),Z7075,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5228,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5712 u106 106),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3333,Z7299,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z4634,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5345 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3579,(R Z7591 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z663,(R (R Z4817 u76 76) u107 107),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6921,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1849 104),Z5591,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2869 127),Z7112,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z292,Z4471,Z292,Z292⟩,⟨Z1123,Z5256,Z1123,Z1123⟩,⟨(R u46 Z2149 46),(R (R Z5754 u106 106) u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3382,Z7415,Z3382,Z3382⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4735 u76 76) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1376,(R Z5366 u90 90),Z1376,Z1376⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3642,(R Z7644 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4849 u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1689 65),Z5482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6978,Z2660,Z2660⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z913 u84 84),Z4991,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z5625,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7156 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4291 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z5021 u107 107),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R Z1975 u110 110),(R Z5664 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7216,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4538,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2251,(R Z5790 u107 107),Z2251,Z2251⟩,⟨Z3469,Z7494,Z3469,Z3469⟩⟩,⟨⟨Z553,(R (R Z4775 u76 76) u107 107),Z553,Z553⟩,⟨Z1478,(R Z5397 u90 90),Z1478,Z1478⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6526 u52 52),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3752,(R Z7741 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z774,(R Z4883 u76 76),Z774,Z774⟩,⟨Z1757,Z5527,Z1757,Z1757⟩,⟨(R (R Z2744 u54 54) u61 61),Z7049,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1073,(R Z5201 u90 90),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z5685,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7254 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4584 u106 106),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5321 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5826,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3530,(R (R Z7529 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨Z644,(R (R Z4793 u76 76) u90 90),Z644,Z644⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5435,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6890,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R Z809 u76 76),(R Z4940 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1814,Z5559,Z1814,Z1814⟩,⟨(R u126 Z2815 126),Z7083,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4074⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4422,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,Z5239,Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z5720 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,Z7325,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),Z4651,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5350 u90 90),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6162 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3594,(R Z7596 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z680,(R (R Z4829 u76 76) u107 107),Z680,Z680⟩,⟨(R u95 Z1637 95),(R Z5465 u106 106),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2632,Z6928,Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u20 Z866 20),Z4959,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1858,(R Z5598 u106 106),Z1858,Z1858⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7124,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,Z4199⟩⟩,⟨⟨⟨Z296,(R Z4478 u107 107),Z296,Z296⟩,⟨Z1127,(R (R Z5268 u106 106) u107 107),Z1127,Z1127⟩,⟨Z2194,(R (R Z5759 u106 106) u107 107),Z2194,Z2194⟩,⟨Z3412,Z7428,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4739 u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u95 Z1386 95),(R (R Z5375 u90 90) u106 106),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u127 Z2430 127),Z6386,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z6988,Z2664,Z2664⟩,(R Z3983 u76 76)⟩,⟨⟨Z917,Z4995,Z917,Z917⟩,⟨Z1919,Z5630,Z1919,Z1919⟩,⟨(R u121 Z2962 121),(R Z7170 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4258 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4268 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z943 u3 3),(R Z5002 u106 106),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u46 Z1929 46),Z5645,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3018,(R Z7192 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),Z4490,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5273 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,(R Z5766 u106 106),Z2212,Z2212⟩,⟨Z3424,(R Z7442 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z515 u3 3),(R Z4745 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5382 u90 90) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 Z2443 127),(R Z6410 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3703,Z7705,Z3703,Z3703⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4864 u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5509,Z1712,Z1712⟩,⟨Z2706,(R (R Z6999 u28 28) u52 52),Z2706,Z2706⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4314,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1032,Z5034,Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5670 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7225 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4558 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5298,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2256,(R Z5797 u107 107),Z2256,Z2256⟩,⟨Z3509,(R Z7502 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u4 Z564 4),(R Z4780 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u126 Z1530 126),(R Z5408 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2524 57),(R (R Z6562 u28 28) u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3763,(R Z7751 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z783,(R Z4921 u90 90),Z783,Z783⟩,⟨(R Z1763 u106 106),Z5535,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2757,Z7061,Z2757,Z2757⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4379,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5212 u106 106),Z1079,Z1079⟩,⟨(R u104 Z2067 104),Z5698,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7275,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5332 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3566,Z7581,Z3566,Z3566⟩⟩,⟨⟨Z651,(R (R Z4803 u76 76) u106 106),Z651,Z651⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5445 u107 107),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2592,Z6903,Z2592,Z2592⟩,Z3826⟩,⟨⟨(R u65 Z840 65),(R Z4945 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5568,Z1820,Z1820⟩,⟨(R u56 Z2826 56),Z7096,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z269,(R Z4434 u107 107),Z269,Z269⟩,⟨Z1113,(R Z5248 u106 106),Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R (R Z7360 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z452,Z4675,Z452,Z452⟩,⟨(R Z1365 u28 28),(R Z5356 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6206,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3616,Z7614,Z3616,Z3616⟩⟩,⟨⟨Z690,(R Z4838 u76 76),Z690,Z690⟩,⟨Z1649,(R Z5471 u106 106),Z1649,Z1649⟩,⟨Z2646,Z6953,Z2646,Z2646⟩,Z3863⟩,⟨⟨(R u20 Z879 20),Z4971,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1879,(R Z5610 u106 106),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7134 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4276 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5012 u106 106) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1953 104),Z5655,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3032 57),Z7202,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4508,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5279 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,(R Z5772 u106 106),Z2244,Z2244⟩,⟨Z3433,(R Z7450 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4768 u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,(R (R Z5386 u90 90) u107 107),Z1447,Z1447⟩,⟨Z2461,Z6466,Z2461,Z2461⟩,⟨Z3716,Z7714,Z3716,Z3716⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4870 u76 76) u107 107),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1729,Z5514,Z1729,Z1729⟩,⟨(R (R Z2717 u84 84) u120 120),Z7040,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4330 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,Z5040,Z1053,Z1053⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5675 u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3117,Z7240,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z336 7),(R Z4567 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R Z5314 u90 90),Z1210,Z1210⟩,⟨Z2260,(R Z5805 u107 107),Z2260,Z2260⟩,⟨Z3517,Z7515,Z3517,Z3517⟩⟩,⟨⟨Z620,(R (R Z4786 u76 76) u90 90),Z620,Z620⟩,⟨(R u126 Z1542 126),(R Z5421 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),(R Z6622 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,(R (R Z7764 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨Z798,Z4929,Z798,Z798⟩,⟨(R Z1787 u3 3),(R Z5544 u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2767 u125 125),Z7069,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z194,Z4391,Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),Z5223,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5709 u106 106),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3321,Z7289,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4626,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5341 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z5864,Z2332,Z2332⟩,⟨Z3574,Z7587,Z3574,Z3574⟩⟩,⟨⟨(R u46 Z656 46),(R Z4809 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1606,Z5450,Z1606,Z1606⟩,⟨Z2607,(R Z6915 u52 52),Z2607,Z2607⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z4950 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1845 104),(R Z5588 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2865 127),Z7104,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4092⟩⟩,⟨⟨⟨Z288,Z4447,Z288,Z288⟩,⟨Z1118,Z5252,Z1118,Z1118⟩,⟨(R u46 Z2141 46),Z5736,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3376,Z7407,Z3376,Z3376⟩⟩,⟨⟨Z461,Z4703,Z461,Z461⟩,⟨(R u95 Z1372 95),(R (R Z5363 u90 90) u106 106),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6310 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3633,(R Z7633 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z701 u110 110),(R Z4843 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5476 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z6969 u52 52),Z2652,Z2652⟩,Z3875⟩,⟨⟨Z909,(R Z4981 u106 106),Z909,Z909⟩,⟨Z1898,(R Z5615 u106 106),Z1898,Z1898⟩,⟨(R u121 Z2951 121),(R Z7150 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4282 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5016 u106 106),Z969,Z969⟩,⟨(R u104 Z1962 104),Z5659,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3046 121),Z7207,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4523,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5286,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2248,(R Z5781 u106 106),Z2248,Z2248⟩,⟨Z3445,Z7483,Z3445,Z3445⟩⟩,⟨⟨(R u4 Z548 4),(R Z4772 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5392 u90 90),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2487,Z6502,Z2487,Z2487⟩,⟨Z3725,Z7727,Z3725,Z3725⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4877 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1744,Z5524,Z1744,Z1744⟩,⟨(R (R Z2740 u54 54) u61 61),Z7045,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4338,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R (R Z5198 u90 90) u106 106),Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z5681,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3121,(R Z7249 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z342 7),(R Z4575 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5318 u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2264,Z5818,Z2264,Z2264⟩,⟨Z3524,(R Z7523 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z629,(R (R (R Z4790 u76 76) u90 90) u107 107),Z629,Z629⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5425,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u121 Z2550 121),(R Z6710 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3786,Z7812,Z3786,Z3786⟩⟩,⟨⟨(R Z805 u76 76),(R Z4937 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1794,(R Z5549 u106 106),Z1794,Z1794⟩,⟨(R u126 Z2803 126),Z7078,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4402,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5235,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5713 u106 106),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3335,Z7300,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4642,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5346 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6130 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3589,(R Z7593 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u46 Z665 46),(R Z4818 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u95 Z1633 95),Z5457,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2612,(R Z6922 u28 28),Z2612,Z2612⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R Z4956 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1850 104),Z5592,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2874 u120 120),Z7114,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4194⟩⟩,⟨⟨⟨Z293,(R Z4474 u106 106),Z293,Z293⟩,⟨Z1124,(R Z5258 u106 106),Z1124,Z1124⟩,⟨Z2151,(R (R Z5755 u106 106) u107 107),Z2151,Z2151⟩,⟨Z3384,Z7416,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4736 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u95 Z1378 95),(R Z5369 u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2402,(R Z6362 u28 28),Z2402,Z2402⟩,⟨Z3644,(R Z7645 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z705,(R Z4852 u76 76),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6984,Z2661,Z2661⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4992 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1903,Z5626,Z1903,Z1903⟩,⟨(R u121 Z2956 121),Z7159,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4298 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5023 u107 107),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1977,(R Z5665 u106 106),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4539,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5292,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2252,(R Z5791 u107 107),Z2252,Z2252⟩,⟨Z3470,Z7495,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z555 4),(R Z4776 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 Z1484 95),(R Z5398 u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩,⟨Z3753,(R Z7744 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z775,(R Z4887 u76 76),Z775,Z775⟩,⟨(R Z1759 u106 106),Z5528,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2746,(R Z7051 u52 52),Z2746,Z2746⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R Z5202 u90 90),Z1074,Z1074⟩,⟨(R u71 Z2023 71),Z5687,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R Z7255 u28 28) u52 52),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4590 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5323 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5830,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3531,Z7539,Z3531,Z3531⟩⟩,⟨⟨Z646,(R (R Z4794 u76 76) u90 90),Z646,Z646⟩,⟨(R u95 Z1590 95),Z5436,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6891 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨Z811,(R Z4941 u90 90),Z811,Z811⟩,⟨(R Z1815 u107 107),Z5560,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2816 126),Z7084,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4426,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5240,Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z5725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5352 u90 90),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6178,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3596,Z7605,Z3596,Z3596⟩⟩,⟨⟨Z683,(R Z4830 u76 76),Z683,Z683⟩,⟨(R u95 Z1638 95),(R Z5466 u106 106),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2635 u52 52),(R Z6936 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨Z869,Z4961,Z869,Z869⟩,⟨(R u104 Z1861 104),Z5600,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7126 u52 52),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,Z4204⟩⟩,⟨⟨⟨Z297,(R Z4480 u107 107),Z297,Z297⟩,⟨Z1128,(R Z5269 u106 106),Z1128,Z1128⟩,⟨Z2196,(R Z5761 u106 106),Z2196,Z2196⟩,⟨Z3413,(R Z7434 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z499,(R Z4740 u76 76),Z499,Z499⟩,⟨Z1391,(R (R Z5376 u90 90) u106 106),Z1391,Z1391⟩,⟨Z2431,Z6390,Z2431,Z2431⟩,⟨Z3661,(R Z7689 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4860 u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5490,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6990 u52 52),Z2665,Z2665⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u20 Z918 20),Z4996,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1920,Z5632,Z1920,Z1920⟩,⟨(R u121 Z2963 121),(R Z7178 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4259 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28942 ok28942)
