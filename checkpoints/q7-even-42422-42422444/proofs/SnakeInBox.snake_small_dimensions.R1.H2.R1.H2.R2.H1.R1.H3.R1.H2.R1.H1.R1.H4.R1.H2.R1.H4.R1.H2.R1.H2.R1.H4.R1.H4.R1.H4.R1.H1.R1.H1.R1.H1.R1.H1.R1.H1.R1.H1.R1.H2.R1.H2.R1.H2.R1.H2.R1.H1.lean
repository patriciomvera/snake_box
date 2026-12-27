import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s13631 : Store4 := (node (node (node (node (node (lf 155653) (lf 105565935485086) (lf 7449862207) (lf 1130525565012131902)) (node (lf 1450129) (lf 1679437) (lf 3285391) (lf 6493992585651732906004)) (node (lf 15101075615) (lf 1777753) (lf 1572928) (lf 15101075615)) (node (lf 97318390243469) (lf 136904835916005) (lf 138001461198910) (lf 97318390243469))) (node (node (lf 2483134469) (lf 5033746499) (lf 3293453) (lf 1130534363252768862)) (node (lf 237589) (lf 5436465223) (lf 3473789) (lf 101166211055654)) (node (lf 15235113123) (lf 6241820749) (lf 125358553464916) (lf 15235113123)) (node (lf 7449468971) (lf 15906676909) (lf 1130494776941264932) (lf 7449468971))) (node (node (lf 9887797112474236461060) (lf 15369674949) (lf 3375413) (lf 6125057697579801018376)) (node (lf 18791202836) (lf 14966972615) (lf 123155772080156) (lf 7969786163542802956324)) (node (lf 15436406946) (lf 6913040483) (lf 1130496974085505032) (lf 15436406946)) (node (lf 11215908654132681342992) (lf 2023603) (lf 1130517866820010022) (lf 11215908654132681342992))) (node (node (lf 1695903) (lf 15638143173) (lf 3195211) (lf 8191291192222633558024)) (node (lf 10537361549) (lf 14295916691) (lf 126455380754476) (lf 8191237171017337569328)) (node (lf 10994520702001000833058) (lf 9003074083391570215076) (lf 1130507969470382092) (lf 10994520702001000833058)) (node (lf 9224227824150620029098) (lf 25233924184) (lf 1130511270421233712) (lf 9224227824150620029098)))) (node (node (node (lf 548883) (lf 12953575613) (lf 17249018081) (lf 1130534361507938372)) (node (lf 1812111379) (lf 42336231399437) (lf 3375481) (lf 8560036929110215540756)) (node (lf 105563720745104) (lf 8120967257) (lf 116561923440716) (lf 105563720745104)) (node (lf 6936768500368374268044) (lf 7449976875) (lf 138003608682590) (lf 6936768500368374268044))) (node (node (lf 11074084997) (lf 13624729795) (lf 3244303) (lf 6493920521460625080328)) (node (lf 117108525670547) (lf 6375989323) (lf 3408255) (lf 972874286602321968)) (node (lf 827429) (lf 794719) (lf 1884262) (lf 827429)) (node (lf 11879702699) (lf 909391) (lf 1130507971080994852) (lf 11879702699))) (node (node (lf 112710479093893) (lf 8412670172895966150788) (lf 3522869) (lf 8781388844198808289288)) (node (lf 1270046982769180699) (lf 1712209) (lf 105564659515436) (lf 7969849213937586257956)) (node (lf 2617548809) (lf 15369789635) (lf 1130511267736879112) (lf 2617548809)) (node (lf 105564995960976) (lf 1859795) (lf 1130500274902138922) (lf 105564995960976))) (node (node (lf 1140957193) (lf 15638077577) (lf 3490133) (lf 999881590044344332)) (node (lf 846763051944411276) (lf 12544200349672429731860) (lf 116560715481146) (lf 8781695110963702595632)) (node (lf 102266125508770) (lf 56631493189671) (lf 1130525561656688652) (lf 102266125508770)) (node (lf 12685107373) (lf 9445854497302812360920) (lf 1130522265537675312) (lf 12685107373)))) (node (node (node (lf 1597573) (lf 17248559295) (lf 3195139) (lf 1130534361642156102)) (node (lf 12013707411) (lf 112713566560397) (lf 3473785) (lf 8560262109091584475156)) (node (lf 123158188490896) (lf 8120967257) (lf 8486511192379956658252) (lf 123158188490896)) (node (lf 8707709974640019669132) (lf 6644391979) (lf 1130496975293464602) (lf 8707709974640019669132))) (node (node (lf 13221601413) (lf 55531042086981) (lf 3195163) (lf 738672811387944968)) (node (lf 116558702747794) (lf 7449862223) (lf 8412490002516081475612) (lf 972881983183716414)) (node (lf 94569074278532) (lf 123160269275294) (lf 126459138850916) (lf 94569074278532)) (node (lf 11745452199) (lf 131407076245678) (lf 1130525563267301412) (lf 11745452199))) (node (node (lf 918828891648401540) (lf 14027382981) (lf 3375425) (lf 8560036922513145774088)) (node (lf 86871888846994) (lf 123709085573325) (lf 8412670155297269645356) (lf 8191147093527231856678)) (node (lf 7046750217) (lf 13134568226422339960868) (lf 1130525561388253192) (lf 7046750217)) (node (lf 2523156) (lf 2040053) (lf 1130512369530224682) (lf 2523156))) (node (node (lf 5435957257) (lf 1044953874766020744) (lf 3514795) (lf 1071957875780075532)) (node (lf 1302683) (lf 1098997070630109380) (lf 8412724206189379584058) (lf 1302683)) (node (lf 26941055131661) (lf 131407277777063) (lf 1130507970007253012) (lf 26941055131661)) (node (lf 12684992669) (lf 2056379) (lf 138001461477438) (lf 12684992669)))) (node (node (node (lf 106663500726404) (lf 17248559281) (lf 3383707) (lf 1130525566220091472)) (node (lf 14161207443) (lf 1062962225558880396) (lf 3375485) (lf 792723704437407780)) (node (lf 12013838499) (lf 16711950553) (lf 123159530176596) (lf 12013838499)) (node (lf 4228259887) (lf 893005) (lf 1130514567479771162) (lf 4228259887))) (node (node (lf 1122313) (lf 15369543875) (lf 3195179) (lf 855766401699790856)) (node (lf 10604437650) (lf 16040730831) (lf 8412670146501176623132) (lf 6494001601647080685604)) (node (lf 1368103) (lf 15101321425) (lf 137998776729608) (lf 1368103)) (node (lf 16040452263) (lf 2007267) (lf 138001058676774) (lf 16040452263))) (node (node (lf 1302673) (lf 14564253833) (lf 3342661) (lf 8781442887394336833544)) (node (lf 1286173) (lf 1008921229322190992) (lf 1409068) (lf 8191291208715307974694)) (node (lf 7046832137) (lf 130307497435301) (lf 1130493675819008012) (lf 7046832137)) (node (lf 2031801) (lf 16645021926) (lf 1130525563669954602) (lf 2031801))) (node (node (lf 11879456909) (lf 113263389532354) (lf 3506533) (lf 855766402505097236)) (node (lf 10671579287) (lf 1098997070629994644) (lf 112163071557696) (lf 10671579287)) (node (lf 97318390292621) (lf 9076870067985174806694) (lf 137999850586150) (lf 97318390292621)) (node (lf 516155) (lf 2056381) (lf 1130511271360757822) (lf 516155))))) (node (node (node (node (lf 286725) (lf 105015844126878) (lf 25636487262) (lf 1130531062570352702)) (node (lf 1712273) (lf 44535388921925) (lf 3482023) (lf 828752501322055700)) (node (lf 12953297041) (lf 6510288981) (lf 123158187999296) (lf 12953297041)) (node (lf 130304007577765) (lf 15638257893) (lf 138001998069830) (lf 130304007577765))) (node (node (lf 4630618117) (lf 5570617411) (lf 3326221) (lf 1130534363923857512)) (node (lf 5704491029) (lf 6376005711) (lf 3539325) (lf 972868789044183078)) (node (lf 8338730055520019054755) (lf 6241820701) (lf 126458065109076) (lf 8338730055520019054755)) (node (lf 4228243495) (lf 15906480301) (lf 1130496975964553252) (lf 4228243495))) (node (node (lf 9887797121270329483268) (lf 125908377247941) (lf 3391797) (lf 6493992579054663139336)) (node (lf 1269787) (lf 16040714439) (lf 7822257251347178405932) (lf 8560081973902582349860)) (node (lf 15436464295) (lf 827491) (lf 1130500272620437512) (lf 15436464295)) (node (lf 106114751783085) (lf 2056419) (lf 1130525563401519142) (lf 106114751783085))) (node (node (lf 1695919) (lf 15637979273) (lf 3178833) (lf 8191327221019652587528)) (node (lf 86322065875085) (lf 116562394103954) (lf 105565599039546) (lf 8191264192615101841456)) (node (lf 102816082665643) (lf 9003074085041038983332) (lf 1130512367516958732) (lf 102816082665643)) (node (lf 9224227824150620029082) (lf 206716307046488) (lf 1130512369932877872) (lf 9224227824150620029082)))) (node (node (node (lf 1161964990027153412) (lf 106115691389105) (lf 17249018049) (lf 1130514570432561222)) (node (lf 5570256915) (lf 44535388872717) (lf 3408249) (lf 828759098391920660)) (node (lf 123155906789520) (lf 794713) (lf 123158993305676) (lf 123155906789520)) (node (lf 8707709976289488486564) (lf 7315480619) (lf 138004682424430) (lf 8707709976289488486564))) (node (node (lf 13221568645) (lf 14161633475) (lf 3293455) (lf 828743704423596040)) (node (lf 117108525670533) (lf 7449731147) (lf 7527046286976412385308) (lf 999895884366594096)) (node (lf 6778363941) (lf 15034212558) (lf 2031736) (lf 6778363941)) (node (lf 11879702695) (lf 16040902862) (lf 1130512369127571492) (lf 11879702695))) (node (node (lf 112711552966797) (lf 1630279) (lf 3359031) (lf 6494001586253917896712)) (node (lf 1270046982769172498) (lf 12396644407632502292496) (lf 112161729380396) (lf 8191327236412815376420)) (node (lf 7046750245) (lf 15369789603) (lf 1130512367248523272) (lf 7046750245)) (node (lf 12550824099) (lf 1859763) (lf 138001058709546) (lf 12550824099))) (node (node (lf 3288473613) (lf 1044953874766020804) (lf 3539285) (lf 7969732107153134878732)) (node (lf 4228112411) (lf 12544200348022960848916) (lf 123157785346106) (lf 1071961177267748926)) (node (lf 102266259726498) (lf 61029808136231) (lf 1130534357749841932) (lf 102266259726498)) (node (lf 12685107357) (lf 9445854497302812360888) (lf 1130525564072607792) (lf 12685107357)))) (node (node (node (lf 1335443) (lf 12953559225) (lf 3318163) (lf 1130517869235929162)) (node (lf 14161191059) (lf 1062963875027697860) (lf 3539321) (lf 855768601662570522)) (node (lf 2886000675) (lf 15101272277) (lf 123158993305676) (lf 2886000675)) (node (lf 8707709976289488437388) (lf 1630363545496207434) (lf 1130500273828397082) (lf 8707709976289488437388))) (node (node (lf 11074183301) (lf 11953868503918561476612) (lf 3277083) (lf 747680010642702344)) (node (lf 116558232961156) (lf 14027448523) (lf 112160655638556) (lf 999903580947988542)) (node (lf 125355869642914) (lf 123160269275294) (lf 136354877866086) (lf 125355869642914)) (node (lf 12819226795) (lf 24831082578) (lf 1130534359360454692) (lf 12819226795))) (node (node (lf 918828892453732493) (lf 15637995717) (lf 3408193) (lf 7969786148149640167432)) (node (lf 102265185861787) (lf 15101206735) (lf 116559775957036) (lf 8560081975002093977638)) (node (lf 3288637449) (lf 130307766132933) (lf 1130531058946473992) (lf 3288637449)) (node (lf 20669825044) (lf 2007269) (lf 1130514568553513002) (lf 20669825044))) (node (node (lf 5436219409) (lf 1044953874766004360) (lf 3375461) (lf 738672812193251348)) (node (lf 1302679) (lf 1098997070630109332) (lf 123157785346106) (lf 1302679)) (node (lf 24741897609229) (lf 128108608413863) (lf 1130517865612050452) (lf 24741897609229)) (node (lf 1564735) (lf 25502253148) (lf 138002669437008) (lf 1564735)))) (node (node (node (lf 872488965) (lf 9445602264933595545776) (lf 3178765) (lf 1130531063778312272)) (node (lf 14161240211) (lf 1062963875027648652) (lf 3391869) (lf 972867689532555300)) (node (lf 15235063971) (lf 6510321749) (lf 126458065109076) (lf 15235063971)) (node (lf 7449485359) (lf 892973) (lf 1130517866014703642) (lf 7449485359))) (node (node (lf 9664798852) (lf 125907840311491) (lf 3260715) (lf 999881589775908872)) (node (lf 1237138) (lf 13893198023) (lf 8486457122796149047324) (lf 7969741127546529169444)) (node (lf 843815) (lf 15101272273) (lf 1130488177992351752) (lf 843815)) (node (lf 16040583343) (lf 2056439) (lf 1130507971215212582) (lf 16040583343))) (node (node (lf 1433745) (lf 15637995657) (lf 3211591) (lf 7969849198544423469064)) (node (lf 15944730714125) (lf 1728595) (lf 8412724198492798189612) (lf 8191327237512327004198)) (node (lf 1333122666856742920) (lf 9003074085041039229124) (lf 1130494775330652172) (lf 1333122666856742920)) (node (lf 16644571321) (lf 2039929) (lf 1130531061228175402) (lf 16644571321))) (node (node (lf 14026940557) (lf 13826097355) (lf 3457383) (lf 891795199524126740)) (node (lf 12819095707) (lf 6376071239) (lf 116561118134336) (lf 12819095707)) (node (lf 130304007577771) (lf 1908841) (lf 138000119021610) (lf 130304007577771)) (node (lf 105565935583406) (lf 2105581) (lf 1130512370872401982) (lf 105565935583406))))) (node (node (node (node (lf 548869) (lf 1581121) (lf 25636487230) (lf 1130534361105285182)) (node (lf 14027202705) (lf 51132727140427) (lf 3359091) (lf 7969732111551181389844)) (node (lf 15101075613) (lf 8120901717) (lf 125357211287616) (lf 15101075613)) (node (lf 103915460010125) (lf 16712016103) (lf 138002266505290) (lf 103915460010125))) (node (node (lf 9463472261) (lf 13356277955) (lf 3162383) (lf 8190984947447971807240)) (node (lf 696341) (lf 7449747535) (lf 3359103) (lf 972870988067438634)) (node (lf 1351717) (lf 6241755165) (lf 1835104) (lf 1351717)) (node (lf 7449468967) (lf 1957999) (lf 1130500274499485732) (lf 7449468967))) (node (node (lf 112710479126669) (lf 117111747289221) (lf 3424565) (lf 7969732104954111623176)) (node (lf 10404224882845128286226) (lf 16040845519) (lf 102266124582956) (lf 8781442902787499622436)) (node (lf 126455515504802) (lf 843875) (lf 138001058430984) (lf 126455515504802)) (node (lf 106114751766673) (lf 2056403) (lf 1130531060959739942) (lf 106114751766673))) (node (node (lf 113261375897744) (lf 15638143185) (lf 3342673) (lf 8781623031379431981064)) (node (lf 10537312397) (lf 1744981) (lf 112162668904506) (lf 8191291214212866113584)) (node (lf 95669055742114) (lf 1892455) (lf 1130514566540247052) (lf 95669055742114)) (node (lf 9224218816401005428890) (lf 136905775456441) (lf 1130514568956166192) (lf 9224218816401005428890)))) (node (node (node (lf 1204357) (lf 12953575609) (lf 17248821441) (lf 1130517868967493702)) (node (lf 10134659219) (lf 114912724082885) (lf 3424633) (lf 7969786154746709934100)) (node (lf 123158188507292) (lf 991321) (lf 126457528238156) (lf 123158188507292)) (node (lf 8707655931444491223180) (lf 7449894955) (lf 1130493676758532122) (lf 8707655931444491223180))) (node (node (lf 10000375941) (lf 15235375299) (lf 3326223) (lf 8559955857719852957704)) (node (lf 85771907383428) (lf 6375989319) (lf 7822194192156302082076) (lf 118759605059672)) (node (lf 125905692565667) (lf 123160269275294) (lf 8486529217773582450784) (lf 125905692565667)) (node (lf 12819243183) (lf 16040902830) (lf 1130514568150859812) (lf 12819243183))) (node (node (lf 774704907479523460) (lf 1468229558850871362) (lf 3359035) (lf 7969741112153366380552)) (node (lf 87421711769747) (lf 1513254010252525584) (lf 112161729380396) (lf 8781695104366632828964)) (node (lf 3288653833) (lf 13134568226422340206660) (lf 1130514566271811592) (lf 3288653833)) (node (lf 12550824083) (lf 1728691) (lf 1130507971483648042) (lf 12550824083))) (node (node (lf 5435957261) (lf 972891882010476680) (lf 3359063) (lf 8191102043237306908684)) (node (lf 6375596059) (lf 119311307530437) (lf 126456320278586) (lf 8560289160376162697290)) (node (lf 1417261) (lf 13208364209916567371814) (lf 1130496974890811412) (lf 1417261)) (node (lf 12953559213) (lf 9445854497302812229816) (lf 1130531061630828592) (lf 12953559213)))) (node (node (node (lf 1597587) (lf 12953559217) (lf 3350935) (lf 1130525565817438282)) (node (lf 10403111059) (lf 936861435992506508) (lf 3187075) (lf 999883789738688538)) (node (lf 11208532131) (lf 136904298930389) (lf 125358016593996) (lf 11208532131)) (node (lf 3288719403) (lf 1941613) (lf 1130507970409906202) (lf 3288719403))) (node (node (lf 13221666949) (lf 13758931139) (lf 3293467) (lf 765694409152217096)) (node (lf 116558702747780) (lf 14027448519) (lf 112160655638556) (lf 1044953870872936536)) (node (lf 125355399856260) (lf 14966964382) (lf 1130480481410842632) (lf 125355399856260)) (node (lf 16040452267) (lf 2023669) (lf 1130496976098770982) (lf 16040452267))) (node (node (lf 918828892453707908) (lf 15638077639) (lf 3440961) (lf 8191147077034557440008)) (node (lf 102265051635858) (lf 15101206733) (lf 125355869110316) (lf 8191237165519779430438)) (node (lf 7046832165) (lf 130307766132901) (lf 1130534357481406472) (lf 7046832165)) (node (lf 2539582) (lf 2007253) (lf 1130517867088445482) (lf 2539582))) (node (node (lf 9731940489) (lf 1663051) (lf 3391845) (lf 747680011448008724)) (node (lf 1564831) (lf 9002984002601856041108) (lf 125356808634426) (lf 1564831)) (node (lf 26941055082509) (lf 131407143297191) (lf 1130534358286712852) (lf 26941055082509)) (node (lf 4362592315) (lf 2105595) (lf 138004280049768) (lf 4362592315)))) (node (node (node (lf 1409359877) (lf 4765294659) (lf 3195149) (lf 1130534362313244752)) (node (lf 7748434236364146507923) (lf 1695823) (lf 3416479) (lf 999889287296827428)) (node (lf 11476983971) (lf 6510321741) (lf 1736788) (lf 11476983971)) (node (lf 3154468903) (lf 7315693645) (lf 1130525562596212762) (lf 3154468903))) (node (node (lf 42334217805837) (lf 14295867589) (lf 3309867) (lf 1044917586049695752)) (node (lf 1294487) (lf 14966972619) (lf 116558702215196) (lf 8560036937906308562980)) (node (lf 11678310562) (lf 17248821457) (lf 1130493675550572552) (lf 11678310562)) (node (lf 8781505959783715651750) (lf 2023651) (lf 1130512369261789222) (lf 8781505959783715651750))) (node (node (lf 1695889) (lf 15638077637) (lf 3227975) (lf 8191237149027105013768)) (node (lf 51129237069837) (lf 696403) (lf 123156845821996) (lf 8560289142783976652842)) (node (lf 1400875) (lf 9003074085041039229092) (lf 1130496974353940492) (lf 1400875)) (node (lf 34638576050203) (lf 206716307046488) (lf 1130534359763107882) (lf 34638576050203))) (node (node (lf 1187977) (lf 13691871426) (lf 3391851) (lf 972859992816943124)) (node (lf 12953313437) (lf 1540282755513466950) (lf 116561118134336) (lf 12953313437)) (node (lf 95119232770189) (lf 7047274597) (lf 138000521674800) (lf 95119232770189)) (node (lf 105565935583390) (lf 1941693) (lf 1130514569895690302) (lf 105565935583390))))) (node (node (node (node (lf 286739) (lf 21475369022) (lf 25636356158) (lf 1130512371275055172)) (node (lf 1204243) (lf 44535388921869) (lf 3252619) (lf 6494001592850987663380)) (node (lf 15101075601) (lf 729173) (lf 116561923440716) (lf 15101075601)) (node (lf 130303739076749) (lf 16712016101) (lf 138002669158480) (lf 130303739076749))) (node (node (lf 10000343173) (lf 13624713411) (lf 3211535) (lf 6124985639985762959368)) (node (lf 5704491029) (lf 5302214727) (lf 3383707) (lf 891809493309505584)) (node (lf 368677) (lf 1826911) (lf 1867876) (lf 368677)) (node (lf 7449600047) (lf 909415) (lf 138001058660388) (lf 7449600047))) (node (node (lf 112711552868493) (lf 125907840311429) (lf 3473717) (lf 8560027915313891016712)) (node (lf 1270031589472165906) (lf 8781650092566125297862) (lf 8412553061706957799468) (lf 1071957877390688292)) (node (lf 3288653861) (lf 15504023779) (lf 1130507969201946632) (lf 3288653861)) (node (lf 97318457409680) (lf 2056371) (lf 1130534359494672422) (lf 97318457409680))) (node (node (lf 1187857) (lf 14564335753) (lf 3375445) (lf 8781695088973470040072)) (node (lf 12684861581) (lf 48933972254741) (lf 112162668904506) (lf 8191327243009885143088)) (node (lf 102266259734699) (lf 57731273252903) (lf 1130517865075179532) (lf 102266259734699)) (node (lf 12953559227) (lf 141303956185305) (lf 1130517867491098672) (lf 12953559227)))) (node (node (node (lf 1335429) (lf 12953575601) (lf 3187075) (lf 1130525565549002822)) (node (lf 10403094675) (lf 114912724082829) (lf 3449251) (lf 8560081965106489327636)) (node (lf 123158188507280) (lf 66526963769429) (lf 1671244) (lf 123158188507280)) (node (lf 8707709976289488486540) (lf 7449698347) (lf 1130494776270176282) (lf 8707709976289488486540))) (node (node (lf 11074117765) (lf 1613893) (lf 3408153) (lf 693636815114158088)) (node (lf 954848892909928580) (lf 7449731143) (lf 94568469331996) (lf 891817189890900030)) (node (lf 125905692565637) (lf 15034212510) (lf 125359358771296) (lf 125905692565637)) (node (lf 16040468655) (lf 16040706222) (lf 1130517866685792292) (lf 16040468655))) (node (node (lf 918820095555379332) (lf 126457663250626) (lf 3350935) (lf 8191102041038283653128)) (node (lf 102814874558611) (lf 1513262256791076880) (lf 116559775957036) (lf 7969786164642314584102)) (node (lf 7046832167) (lf 13134568226422340206628) (lf 1130517864806744072) (lf 7046832167)) (node (lf 2523172) (lf 9224480056518695862450) (lf 1130511270018580522) (lf 2523172))) (node (node (lf 3288473609) (lf 1044953874094915720) (lf 3318163) (lf 8191147079233580695564)) (node (lf 6375858207) (lf 117112149942421) (lf 1523770) (lf 8781695136252470034526)) (node (lf 26941055131685) (lf 131407277777095) (lf 1130500273425743892) (lf 26941055131685)) (node (lf 12953559197) (lf 9445854496202495295672) (lf 1130534360165761072) (lf 12953559197)))) (node (node (node (lf 1597603) (lf 12953526449) (lf 3449251) (lf 1130534361910591562)) (node (lf 12013723795) (lf 1062963875027697804) (lf 3219847) (lf 747687708163620900)) (node (lf 11476967587) (lf 16711885013) (lf 126457528238156) (lf 11476967587)) (node (lf 3288719399) (lf 893029) (lf 1130512368456482842) (lf 3288719399))) (node (node (lf 13221798021) (lf 14295802051) (lf 3408169) (lf 792716006916489224)) (node (lf 10604437650) (lf 14966989007) (lf 116558702215196) (lf 7969732114849716273178)) (node (lf 125355869642884) (lf 1843297) (lf 1130484879457419272) (lf 125355869642884)) (node (lf 12819226791) (lf 2056437) (lf 1130500274633703462) (lf 12819226791))) (node (node (lf 1216014783430770704) (lf 14027382921) (lf 3547567) (lf 8560081958509419560968)) (node (lf 102265185853586) (lf 15101206673) (lf 126455380754476) (lf 8191264187117543702566)) (node (lf 7046733833) (lf 128108474179749) (lf 1130488178260787212) (lf 7046733833)) (node (lf 2539558) (lf 16712130791) (lf 1130522265135022122) (lf 2539558))) (node (node (lf 1187981) (lf 1486230763086635074) (lf 3457381) (lf 792716007721795604)) (node (lf 1826975) (lf 1098995421161226388) (lf 126456320278586) (lf 1826975)) (node (lf 97318390292645) (lf 9076870068535266394310) (lf 137999045279770) (lf 97318390292645)) (node (lf 532543) (lf 2056429) (lf 138004682702958) (lf 532543)))) (node (node (node (lf 2483101701) (lf 5033730115) (lf 3260685) (lf 1130534362850115672)) (node (lf 1220629) (lf 5436465227) (lf 3441021) (lf 792724803949035558)) (node (lf 12013854883) (lf 6510321693) (lf 123159530176596) (lf 12013854883)) (node (lf 4228243499) (lf 15906676941) (lf 1130534358689366042) (lf 4228243499))) (node (node (lf 9887652997286160605188) (lf 15369609413) (lf 3309873) (lf 7969687068957837836296)) (node (lf 5972860937) (lf 16040714443) (lf 1277980) (lf 7969759141945038684196)) (node (lf 126455515504802) (lf 1153045214564909264) (lf 1130494775062216712) (lf 126455515504802)) (node (lf 3288702993) (lf 2023635) (lf 1130514568285077542) (lf 3288702993))) (node (node (lf 1433759) (lf 14027366537) (lf 3342663) (lf 7674737322161552801800)) (node (lf 10537361557) (lf 14295916739) (lf 125355869110316) (lf 1071957878195994672)) (node (lf 3959791659) (lf 9003056068993060733092) (lf 1130500272888872972) (lf 3959791659)) (node (lf 172627486793770) (lf 25233924200) (lf 1130507971886301232) (lf 172627486793770))) (node (node (lf 11879456905) (lf 13826089154) (lf 3457387) (lf 999881590581215252)) (node (lf 15100797085) (lf 188022797303890) (lf 126456722931776) (lf 15100797085)) (node (lf 130303739125925) (lf 8121032805) (lf 16845832342) (lf 130303739125925)) (node (lf 864796144299262110) (lf 1153058959936815292) (lf 1130517868430622782) (lf 864796144299262110))))))
set_option maxRecDepth 524288 in
private def p13631 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16da409c2b705821832408c1ab00c9203e381880d8ace05e42ea480b8bba05e42b54809857a1f1c198827b0f160b543ed407984fe089c13d83f703561fd403c806486eb06e41ba47a1829a05443d0480785820b14308480580ba018c0e3480383720eba400c2c50f151de615b82c50c390b2e3bc82ca8fb31df43ec87ff8f8e0cd23ecc2b70f5e17523b5c7c703fa16f2380c7d50f8e1c042db876b00c60cd23b5c3f102d6045c3b5470180ae10a4243845d0f8e0dac3f28335056e1f620d3c1a701d6015c214848708ba1f1c2e985b50e0207f42e847018f8e0dac3f287010ba91e4e2ee877d0b8e05243c947fd816e162a3fdc7fb0c16174414f87cd0c191fee15382a10ba61f3430947f98332068c2db47f78f8e0b1419a47eb84fa0a0416647258f8e02f42c44179835205e22f9c1710e4907ee2ff81fb0be51c963dc87ea8b731c942dc407980f20a6a3fac2b30fe7021403247f18b7605342ef4605826e18123f7c5c7029a17ba3f6c77d080217723f5c01b00851fa602e81c88fcf05342e147e5853e088412647e386ca0eb22d8c3f10efa16c23f0c06f00d2157a3efc5c90fbb05342da47db8b821f660a685e68faf16f40a685e28fab17940a685be80f70fe41fb83f102ce05ac032811700f51f4e0dd82028b6305ac2e18117029216c23e8c2bf075d01ee03d81928f9f0fc40da816b002e0afc13f47cb87e2174c3be81b50f951f3615c81b5075d1f2e0b585bf022e1f260a485ac8f8f03dc07a80f30f2e1ddc2c047c58c2e100430a47c38b061c3c3e0c57b0e8a162a3dfc4010e3d1ef623785cd034218123ddc38f0bf91ee6140827a8f6f016402f81c68f6b015c214848708ba08743d9c24d06ca050a3d8c4e10b3d11be0cf846e8f5f1de416747ad871e17ba3d5c1dd0012032a3d4c70f0c291e9e079858088bf117c30882a70c2d1e9621280568f471e440cc85cc8f4317b41b785e28f3f1e7c0d281a70b751e7e2e381a30c091d1e3a386148f3b10042e645a78b961e0c2d3479b822607740b681608f33118c16544e387e207e4271479780c2017c1d7479586ca0ec23c9c5dd0f0616ca3c8c19f032a177a1bac37507611c7e1c7861488df069c2ee42b185621c7a21ec46f08791cce1f885a50e6617223c7c78f0b3d1e0e08b87828f1f07742ee478d81e602e20bcc3f102f2059a3c5c1af075d1e263ab80568f0f00bc0be811702611e162e481dd0bbd1e0e1f8817702d11e060ee81608eb3085c3ac477f87f20fdc1f88193032206a40b5477d87e21dea210c43d08de10823acc1ab0391060603c81810eb1115624684548ef704740d8816a8ef30cdc19547778b1210042c54775835604f23b9c3df0ee30fcc245849d0935123e01381108177023405d448d891e1232215c42b00ad1c8e2ca80f90b01101e194840681f303e4391472180ee1c823b7c1bb0beb0ae41d744e18b220e3c2cc425b84161cfc09b87250b7205340a785450bea0f0c1dd825b09c1082e1f881bb04151db615c80648ec70ab415487628ed7054c2d0476983760eba2d1c29d075d15662d185590ab913861bc84e08ecf051c0a6853c8b4705d40b885a28ecb1534387854a8ec716fc38785bc8ec301cc02b455982de15623afc5bf06d6182a20ec49708391d7603987030b811be61d983f30df212123adc60d03fa1862395c3b30e5611ca3acc02f00991d5e212849508351d56012804c8ea70fe4012802701d10a3e159828e88bf0aac157860a882b117c02b841508591d4602b824d0852121c22e474f86d609323a6c01302d51d2e0d9816a8e93179438785e289c30e9c27047478e1e183a0e0c073054a0702209c413054a153a21fc2b300c9104e0cd87430383015c21581c1082610fa3a2c38f0b091d0e039806f0a9d1c8607287208e831204219473f836e0fc4105c0f5040507ee1f8820b03f51cf60d982028e7706dc101472f81c21cba39cc1ff0e6f0fe41fb83f1031e064c0d987328e6b064c399c11702d51cc615e8334841f109c02b41ff81ea0fc40d6820f03fd1cbe1f880d280eb01d401d472d81f61c72395c4a709090a3e147827a8e53009401d447d8952127423e472387e21c8a393c7030c4104de39285f6826704cc00781368e4b0fc410681fa8e47025406b4721805a013238fc2ad05521296308870f0c2d106600880170261101620284a50832126624c83f28e3b0fc406b41fd85820cd20fdc1fd00be07ea38dc3d5047a0bc2383c3d1062e0e141f44045808a0a6a226c71b089911462458443893a110a207c40f08c60b32225c707003107560ea8451088b129c2254417888a081c20b84548e1307441f9870908891c6e25384888e33119c236c4a708d91c5e18582fe87730f0c1dc86fa8e2b0f4c17847138232045c385471183c61c2c08b816583660592387c2bb045209fa386c0ad002604d20f2c3f103d20792385c3f103c91c26247849e8e0f046408d83ce8e0b0fa41eb824e865b03dc196411180fa00ea086c11100b204321f7c3d107dd0cf6040821703910cbe19e83fe84f3089c13c432b865e0184195470381ee1c0619c86ff856e0cc213cc28d056609e237ec1f107fd1bee0f783fe8df3129c24c4475893a11d216bc2d305ae019237bc4a709491bd618683e08137026c06846f3837204f2378c309060a147a0efc1f503bd051608e81b10289) (ReplayFast.packedGroup 6 0x109c24b8461087210c41938031000a06ac2e581dd0f6a032c06484010c120024003808b0c3a09e40b087c507360e441b382768b9710043c941a7857e0ae430985ff0baa08840cf81dd00ae109c1c58391092e10c423080cb034e03222d5c33506d1169e3be87c70b030cd4275c60f0bb21884387871e81bb1f1c19a8724806300c400281ab0f8e0a0a018c00503561f1c1f88203006102be1f8832909d500c6057803101d60da416085fa806302bc002877d01ba00c422dc5cd0bf6181438787ba806300143be80dd0f7a015c05783f10062100422d856383ba13ba22dc5d905821742057c0050f8e02bc075845a815f00143be80dd0f7a015c0578427092e11842b186010c0a0af42fe82210c29158e002877d01ba1ef402b8429090e11742138497086202bc0d5855b03ba032c00487b28ab71df42ec8425092a118c3ec40af81ba00143e380af08b7116c2c040af80ae109c24b84310592092c19382c7000a06ac2ad81dd0f6a032406584010c1203640438089044e15d413e8035047a02ba2adc7ed0009116e40e877481bb00143be82c5057e0b0c1b480dd0bf6174430581dd033e015c1c58391084e125c21884610192032c3d581a7834e09da1b4c0eb01da180206ec0dd00ae0da422d819f0be1116e002877d06d2172a06ec2bf01b90da602e87590009037600281ab018f1f8c01ec429090e1174213849708621f9412687cb0bf900160ff8005007a17fc04287c701ba1e2c30280c70bf61c3c2fe806503521d7a1b3c3250df1031e30285bb07860eec12580c681bb001401e85ff0b760f0c1dd82b5057217ec1bc83670c0900f63e3803d053a0cd406e419d853a1f1c198845f0c1a0b5413d40dd81ba0ac431082af05561ea430340dd853a1e2a01ec03d000a1ffc1e183bb056e0b04162877910261704063c37906cd00f6063878b0c3e03ac00280c70f161e7c02b80dd04961c3c01e87bf0f8e014e20086190bb202140ce403d81d6015c213849708c210e4218861d0f26129404281dd02261eac13b80c902c20a0401e80d902da014c2b540dd8f3e0f0c1dd83790c0e03741b3c36b0a5103762138497087210c407583f10f26077408980c9019605842768089011605b41cd83690df215d406e87210ad5031e00280c70f3e0d9c30382b50c32100430e436787860eec12583790c3e0fc41b3836b03f213b21b3c0eb00ae109c24b8461086218743c982b30f8a0b2e0ee87ab0192032c13b838b0722069e192808b0df1031e00287c7057202f42c34005800a031c14e87fe818f031c2dd80050f8e0cd416082c5057a17ec30285fd06d608843f2861508b6125c23040c7818e0a7415082a5053e1e2c25240c7800a1f1c0638334833b06a403240c781d6001416282bd0f3e015c212849508c6031c2df85c70ab60b2a063c0eb00ae109c24b8461087210c41dd82c507860b041bc82bd018e182c2d5836704ed031e0758057084e125c21887c707e2031c0ee80cb09da021c1b587fc818f03ac02b8429090e11743c981a706d61e0c3f287c8800b06740028569018e18042dd85fb01da1c3c2fe878b0f3e181402b8427092e11842b186148ad30a8c14f8746818f00140ce878b0f3e181c063861e8507020403240c781d6015c3878427092e10c407580c70ad2077406480d90f7e1f1c14185f68ad31c3c213849708c21e4c2008568818f109c24b843101d61f1c00480cb018e05240ee80d90b4e0a0e0408616800b0674031829d050618042fd80ed0e1e0b0c2fe879f0c0a015c2128427092a125c20d84610c2a0014311875f871e1732142c2850df1188e1f8817902ce15840b68287008518561c782770b9a0a1c0bc85608ac71c3c2fe821f0bf20544129860285070a740ce80eb0ac61e7c02b86070506187a2b4c6150bb209dc0bc82870ad100c62138497086203ac3c987ab0061187e2e185b18802171a141c70f0c3e00c420080630b6100c6213849708c210c4075829d00ba12943c9827703ba0a041418287019218242b580d90062013a2d8c5b10c2a0e3c2ec461f884e125c21880eb00ba1f1c00480cb018e05240ee80d90b4e185e10b81088c0f183c20086108ac703ac14e806307e20afc161860b0b7a068c02b8425084e125424b841b086210e423085ab04ee00143d585d102f2059c2b1816d008516ae0d1805d05020a0c14386070ac605e401885d10f3601421b3c0eb0f5617440a487830b550676150819d0f161e7c1b3860101da208a1b3c19d0f161e7c15087c701d6015c1b3827f002a02e43bb43678852121c22e8427092e118412582a1103609341b3875f06d609dc2adc38f050e16d40bc855a86cf10a4243845d0542206c1268427092e118431086170b8e0bec13b83670c3e0a0c31182610c11206e11087c4833b0a8440d86010b7603b40ce879f1047015c212849508c60ca4167419d80c60a8415f85fd044206743f187e4833b116c22e8497090e1184214827700ae0a1c0ce88218ac205e42e6481b8f8e206c40fc0bd0eed206e075806305421f1c1f8881b00ae067c0d185b502d615e440ec0130171206e15f80630542109c2148497090e10c422e87cb0fc609323e5c0eb0012088406581dd0f9520663b48604902f1c0c2ff41fb8e0607ea40ac14d0b791ebe0a685c08e03109424a84630f5d13de1f884f6834b1c040cdc19b034a)) (q (ReplayFast.packedGroup 6 0x1bc0388009007a179c0d981bb0ed900f60ff800980a61f1c002806f00d201c4004803d00f21584302828f0f7501e61988053800a01bc03880090186001403480710012202c407882100a61df420085d880a700140348071101e002440587c700a61f1c002806f00d201c4004803d07860eec15a8222807b0f0c1dd83f10bce17fc30e880d03ba100430c838f074e184c276870f057a01e41bc400980120ae43c5800500de1f1c038807b0662177a004c00500e201a403785e70bfe0cc44064005807a0014158808b07521c9a002c03d000a06e42d1400580121c0c0ce87e70009067601e8005029a1d8a063c1710989002601e80090f8e031c306870f0c260aa43ad40c7807a0a744018009054e0ab430988090c31001601e829d1006001401e87c7018e178c3a482a9034d03760fb84e2818f00f40048005054e0ab42f288090bd5022e01e82b10012187430c82af05560674387861280f7179c2e481b500f500f601e80c70e7e022a064c0630405031e06e80c90012066c01e8005018e1df43d18057084a125420d81a50bfe18141c785fd051e0acc2f98560834b0cc406ec0c70efa00242ea85cd01921f1c381881e819300240cd803d000a031c3be87a300ae109c24b8439086206e406e80c90bfe0ae41d8837102b2180a064c1b90012077406580c9000e022406c816102da05c40b785f50ae6159c2d788030066017402640dd83721df42ea82b907620dc40ac85da818f00f406381a501ba07cc2e3876b04ed069606e83bb0786092c1bc81a5000a1fba0f9c14d0079037600480dd033703ac40b836881bb037401e819b0f9a1f720cdc03d00121eba01ec009000a179c01e819b03671cfc2db81b30bc6054412a85ec83671cfc2db85ef07f20f0c1dd83f707e2092c1b5837909da05240d9815d071e057c2f284d7051e063a0d9c5c903661cca0cdc03d03e6002400285e7074a0ae440c403d800a00f400480c38bce07ec15b87fe807b00142ef80eb0012179c3e6803d0b91002600482a1054a0a7c2b487f709490026061873f0012022e0a685b880130024002808b01861cfc09b819b0fad069e0fe85ea83371f1c1f8819b0e7a17220cdc70f071e1792061c08b00121f1c12681a70efa116c06184010b01030e04581a70efa002422d80c30335069e0d380c7034e00241428401029a1dac2e142858116156c0d3424d81160024126877d08b61df4045800901860a1416084eb0802066a142c3f10ac61742126c1a7018e0024045824d0582053430f42778802170a0cdc78f033509361e183bb044618420d3c005011600242ef85e30bde09343ff81a6849b001416081a681171f1c1f887d30012001412683670efa200c3d182c5057e0b0c1b4860b0bf6174402b81dd084e125c1c58391086211843d580cb04ee022c1424367801209341b3800506ea00c42dd4375866200241268367075e06d43ee436785862052126c0050bc60b0c1ba85b700631e841d5400987860eec125803100121cfc09b822386f20692004c0090f8e16ac01882230efa1ef40048057084a1254231824d0c0a17341c782cd0f7217f2126c03104461df43de8057084a125423180090f8e0934198c1dd033509362ee82cf08020cdc19885d8844700c412583bb07860de40d287c7017a162a0fdc5df0bde069e20085ea806300243b4800910061f1c2d5803101bb00f40cd81dd018f05342dd403d800a1e4402b8427092e10c40ae87c70f0a032c04381a680630014018803d0ff2065c2dd403d8062002402b87dd0f9e06d43ca803c806300142ef85c90f9e06d4063400981ba1df4004873f006203ac1b486050b9a0af43dd403181ba1df4004873f0f7a015c2128429092a121c231845d0062066c0ee8605059e0b341c68389074e0c7412682230df1066e1f884ee806317342ee8401074e17643f282bd0ba5002603187c707e20b140fd80630f8e0fc410182bf00c6001401882bf01ba1df403180050b9a17240cc800881bb092c1e183bb01ba0de40cd80eb0c0a06961d385288337018c3e383f10406001406e819b034a057402b83670b4e053438085c28b4f092c1dd83c306f20fc42db87850bde0dac2764367800a0d9c0a685b10b750d9e2ef84010bdd066e3cf819b026d0696002806307e20b2406e87df02d6005c1258057084a125423183670fd60b1c0d2855b829a171a1b3c5b702921cca06ec0630f8e0fc416280dd03f7080c1b440dd80c61f1c1f8820301b9069e05c857c81bb0afc03180050fe2031e00287f9001100c63c88009818e015a002c7c7000a1df40d58009053a00c406e83af05621f1c27581fd03390376018829d0356092c15380790fea1e2c22f407980f2184a018c29d05420a9414f84a506ea01e430540098062002407581ff03f60da2004c00503561f1c1f88203001200c400281ab0efa1f1c06e83af06ce069c2d343678fe617fa13cc79d0bb9037640980dd04f20d9c20084ea86cf17fc15a85fa84f3037430e82b50c21037615c82c30c19002600281ab0f8e0fc41018031000a06ac3be87c700120ebc13c80dd000a06ac0188009075e1f1c0d3c40100ca021430e4009806200143be8009034e1ef402b8031000a156c39282b7057a1de41c78612834f0b1415c8618801300c400281ab0efa1f1c0d387bd001209e62e685ff0c0a1fd43dd400980ae) (q (ReplayFast.packedGroup 6 0x174c2f283f907ee0fc40c780c70ac9002e010803d0186014403f80090e0600843fc80eb000a14fc00f855102260aa40058497084e015c0ee80eb016e021c0658433090210ec0df816080ff077401083f907ee0fc40c780c9018e01fa064c00507e2031c29a405183ba020c00283f907ee0fc41e2854300ce062c2d284c502e6157c01280510e42097c133871b0ade17842f482e709d1030e00285410e06176404180c302160cec2eb82fb04ae1742061c753022100f6010808b007902e614f876081170024045408981120312045c3f907ee0fc40c782970116077403f80b9018e179a03fc3f907ee063c1f8855f00fe131205cc3f1050e1392045c3f907ee063c2e4855d0baa0a1c265807f8ab2019e0148110807b1fe407580050a7e153c2a0854300e60a7c0ee811300ae109c24b8431087205840b6817102de14d429e802f0e4201dc29b804d01120364062402180421e9c01e80f30041014e13c85d880430084002807f0a750086010800500fe151a010c05307e2019c0d4816702da05e43c180eb011602e403f80050042153205cc085056a019203fc06707e206a403f816a804300142aa82ab0041022e1f88067035205ac3c1817902ce05b402980eb00fe117c002854d0042022c04282b700c901fe03f807a811700142aa84010aa1014e033808b058601741f881a902d60014029807b0a8d022e0d483ae80a7014c03c806703520fc40b3816d02f21e0c0ae87fb01161e2c02e83f1035201ec0b5408b800a00842a6407b801e00ea010c0050a7e153c29e853503460084143806d00e31e24021405380e21654400805280e320041b4401d803a0422033c07100ce01ec2fe838f0c0901ee05e803c80e302f42bd4067817a06bc01e833d0be100f606e82170afd007e0028538803b1d4c01d400b88c210c400282cb0a8d00260128074800b0fc43e380050e7600143e383f10016002406b8015019209fa004c00900e1002e00287c707e2002c06b80130e960fc400587c701ae00340098009000a0074018872f0e6e096c0988558803b082c002400b800a1f1c1f8873d000a1f1c1f887d300cd00260ff8005800a1c8c00f80050f8e0024005877d00d201bc01e87c707e201ec04580d7003a005413f827d053a0acc1408057084a125423182cd0b0d022e002857680f71f1c07c807b04fe005405c407b800a06942cf406f857e200a01ec73100a5002e00f80090e1e09d400588150e91002e00f800900161f1c1f8807101f2035c00a827f034e0acc2c3400b800a1f1c15f827f002a1c7401e40098012002c3be806f00cd00c62f287ad0b91002e00f807101f215e400f807101f205342be40098012200c00f8009001600c43e383f101ae005403d85b70b7a093c1b781590b8901ee00f8009001600c43e383f101ae00540a6801f0bc61e841274031800a00c42c7400b8012200c004807b0116007c00e83af036a002c3ea408b800a1f1c19a8052803b1f1c39787e08017088415387f901f2015c213849708221f7c2bc83f10f8e035c04780870226002c00e814d0add01ee0048803003e01c6002803d8b2600140a6858e8013007c3e383f100c60b0c03880d7002600242f1814d027a16f2004c01f07e2018c3e3807101ae004c0b5806901f200141628053057200f409f836506e20022034c7910f461722004c0090c3605642f3403d803e0ae43ed87d5053a007c3fc8005058a014c15c806900c600f2038c005058a014c15c806905860a7403185930b32166c2cb81990079007e002801f0e4501be07c80c2803f007c3e3833500f6007c00287c700de09fc00a871d00e101be03d801f0f8e01bc04540c38af61d1407c858a81170014038c19f0b3d01be07c828303521f02033c0050f61007e00f806700c601ec3be81b3000a1f1c2cd859f0fea1382033c01f00c600143e380670fea01ba033c07b00c61f1c1f8806701f2035c009816b0f81019e002859f0b1e030c270401f80f600143e383f1033a019c02980710efa11bc045801e80e300140ce806700a601ec3cf807080cf018c3e3880703fa0af4033838f0c1501c603187c707e2007c07c80d7002605ac3e1401f80e20a74031800507e2165c2cf870f09c216643c1817902ce16342ab816d00ae007c14387570085067603d81a7033906ce1f887c70115069e1f880630f8e035c009816b01f2069c15e87c0801301c414e80090b09069e12583f100c61f1c06b801302d611bc00a807105920a740028053058e09f41408057081e10920cec0050b3e06743be81a6833b00142cf858f033a069e27081a5857a067e200859c833b0014061c7830292163203dc0c3035e0ebc03c8005033a01ec037419d800a0b0c2cb80f90b0501ee00282bf00f606743be8005058a014c14e807900d206bc3e383f1034a03e406b8013027e0d94004819f0af506960ce877d000a0b14029829d00f201a40d78591033e00f20cec005057e01ec00282c500a60a740d787c707e2067406b801302d606940cf81a30b69069603c8069035e00f20cec005058a014c14e807900d206bc2c781a30079030e002872280d300143e3806900e2159c397859a8117035c009877480f7166407c858480f30ae43c5406f8b3603e42c34067800a1f1c1f885970ba21d3406b405381de162407c859c807b1f8c004c4150fc900163e3800500ce) (ReplayFast.packedGroup 6 0x34c030827f01f6002a1f6c313067d0ba605282e8835706ac0a1415b82b60b1c23a843687d7004c006813481cf01dc07343e9822a05021f1c399072e1452191c323064212ca1d6c127025212c21d5c3ab00c60eb2179c13102b905860b0843d05e50ee61e480dc87670ecc1ef43b786660d421d9c1c709150d3e1a18397069d0ec61a3819c859b0b3432843af8746012c14d43a987420ffa1c8c1470292194a1c6c14d017e1a021c5c3d707130e140bc4171863605c2166c1470cad071e22181d082f71a3c31481510d0d05c616e81710e321c5a0b8c0a50589031607c80b2800f018402e810e800705ec0e3400183ba05c400180c50002001c1664003886a1d0421e841f0f02000c01f437583d60ffa166c19505990dbe106821301910da614383e286cf028405284b8831b09bc0c6827286c30d1c1b0436583e20e8c025818e86c707dc10342ff88ce11b417f4361870605ba1afc3450df10c260d4848b06120f821aec1d103c6124c1f0435b862603e2199c1c1088d0cc62458443039d0c161a1834e85d30b7418382e881470c8c18380a305fe1c6417442f9863a069217bc1d103c611aa17ac39b074e1012179c19508550166199805905b10bc604282d885cf03d403242cd82e20b32167c03301650b3601f842102c10b2e01b8357026901560ae839f07420152163c341069d0b1616e830305d102d620583fe816302d400680b0858708f409f42b9879205ba15ac179077a0672158c241027d0aae206833e8553090c0ae42a784821c52152c34b00310a7e05580dc85130d2c1a48018850f11541034285860a09e2141c77107b909e63b883e084ef0034098426784f609fc113829a84bf00cc09a40ed81da1a4c07580ef0d2903b607680eb0d65025604a878c84b70e8c14c404380da008c1458042842b086410a83fe84b3004c05641878582093a0c2c187030a0ffa12bc71302610896112824e849b00a401d418d856a093a0c4c18d07fa0622073c0e70099088611f839f077205ba105c445088108161e88704840700cc38641fd87e21c420fdc033026106a624e81a883e712543d241e388ae11220f0c47108d10766241847e8393120c23d41c1890611da0d1c4a7034506fe22784588367128c1f941a989360fca0d3c4a107e5069624f83f2834712141d9419f87ae1c1a0cec3d306b9062e1f881e282f30f441f4417387aa0bca0b7c3d306b505a61e9836282cf0f4c1af415d87a60d8209fc3d505f104261ea82f481f30f5417840dd87aa0bda06dc3d107d5032e1e883ec81930fc40f040c7800a1d92061c0050aa902e60028550816f00142a7408b800a1532044c0050a95021e0028548810300142a1407f800a150203dc0050a7d01d6002853c80e7001429b4057800a14d2029c0050a7501460028546806300142a9402581e602f2010c3a30315002e00583f101e2035c006811101f2007a00ec0050a89002e00580050a7601f401d800d0f1a15da005c021001600742ef80050a8e01f43be85cd0bfa0fe41fb8067007616a40c58027004a1d4c015816f0ae2158401885f8803b00142a3807d0efa0fe41fb801c80430374028807d001600841fc83f5043600ec0078053076e0f0c1dd83f503b205041c283e904b20dda029c051001601f401d800f0de5014602881dd0042002c3be805700a6002a02bc0050a9a02dc2aa40538efa00142a183f907ee0fc437981150a7a062c03f405180161df401080050a8201f42e985c907f20fdc033803b0316009c0128753005615b42ae85590b9e00c614c80db051212aa010c00b0efa0fe41fb808100420076033801d010206ac0e34021810206ac0e48005042e151200ec7290321002e00580210b1e164c002853b00ce051c2c6400b8042002c2dd85df000a151c03381470b51002e010800b0b7e1794002808b0a99002e010800b00a203dc381803100e601d402982ab0ff203ac002801d0a7e1d742e0807d021e0cdc1678465089e10b405c401d81d600843fc800b00a21c0c01880f700e601d4029801d05561c0c3a180570852121c22e8005055603dc0fe854b04421d3a03ac02100160144018870301ee01cc05b801d80fa0072039c7f901d617bc2e3861d053e01cc02b8427092e10c421c8075000a021c2aa4075800a155403e80eb0bba1e3c089816102da05c42b587550e420364044857480631c0c075820500ea00c4029807b000a0fc429f841302da05a408b876680631fe41fc807507ee0fc401880b700ce062c06185b50b42077403f40c38e0602dc033820501d600242ac81c1028e16ba05bc005071e150203ac0050aaa01d42f7408780fa0fc4033808700750146010800500a215342df85e50117019c0a385ac80a300840028051011614fc03dc00900f5022e029807b00121e1c3b3407b87f20fdc1f8803d00b6017c0458067032601ec0b4408b817a007a03ac06700e9014e00283f10a8601f40338053010f003c012877f02d1014e002803b0a850146010800b00a2021c005838f00a5021e00283f907ee0fc42aa85dd0f1e019c0c585b300ff05bc2624051800a150c2e48051011501d62e381470b6500f61fc83f707e21cd40b3400b87ee0fe4010800b036a0fc40b3816b022e064c007803d00ea0fc40da816b022e00143b3853e807b001403a854280171e5c0108005001615342e981dd0012)))) (q (q (ReplayFast.packedGroup 6 0x3221b4c2fb0d5d0d8e02583a303650b8617080ac86c309a414d435f87060ec21aec3990a1109de18e8325098101c60358070800303ac00041eb88120da2016c0e50059033e0f580ce84e707b413b40338066112a0dbc1b70285089602483a306e90266139822504e10236046809902e508ce1e983a883730c3435641b1874e14ca020c023046606c4020417b814a13420b4c3710371028611f816880ef02840bd402d80ee00b402741a9814203040d481d0869b0c3c141434b814a028425b433186521492181c6630cca100432d42e787420572148c1c709161bd20e6c3a3039903be15180ef03e506ee0dd82e6845b0a4411641af810a06bc3b6402b805604420f4c2bd060503ee0f480fa8493028405284ac83cb00dc12440fb83ca03ec064417b814a12ea0a8c17b02a218b40a6868882a305440a7862684bf097c1a683310696097c1a683310c850d3612f815502ae052c325434b829e19020efc3e1089a077a1a3c313056105460a881590d0d0cce1d186fc866305440ac81570d710a961cf82a486230e7c0b7429984860ee414c41d5872e0752166c37f05990c26094812709b50c16395834c860708ac13f42cd82520b7a12fc25f059a191a12fc25f029a0524361425f8d7a054c36941bf822a097a0dac129098d00d601a80f882d30e7c0b4416b836a05aa069c409062a05e2029c0d300a506c60df8422823b04740d8813c85ff0aec114824e837306e40a141c7814a071a17ec09f02e50bde0fc84f085eb00dc12540f181e2020c21f42f3849e005c0a04209842208241ff42ed814e0742084c40502110b8e1d083b902b90ae6025825a85530e8c1af4299873e0aa2135c3a104d503ce1f880f2851b05241c641c5838a070c032428581420d7213bc1930322070c0b5400180d600020ffc1ff001509ae1a5812d03390486090816a839703c406b40cf8032033c0e54257802609da125c227003103ce00b801301ae1cb403080cd84fe002a04ec0cd01e60272122c2450da205643274245829e054432a4207865214620e6c04b052d02ce01a80b28123024404983ce832b0b041384165876e073a0b0c27104d600ea095c3d708120c641c44095832a0582024c52503d6012409583290656025426a8133024e1a72095c049065604ac19481eb048a025604a878d002607340b241fd87360e5c26f41d5825207520f0c31b0a3907560e78333060906a6221842e834f04ec1b641a583aa081a095c12b09b105c60f0835081c30b7417f408f81321e32024c1a7011e0384024840b034a05c4292839909321bdc236851d06060b74194840305fa10841d2824b07ea14a20d3c0e10092102c0d2850e826310ac26c4049811e01240d3817101ba06a422983630a010126292804901ba023c0b88256809307f41cf8049047e04c40b74257835212a412b8407062213fa12bc4cf0a3613ec0fb82f483fb0e1c07041d9814a107a070c52b01c2023c0b8830903b207f41878278848f0fec0b441fd811e14720ecc08f050a14620b8c2f70a320c74283413186960d240ec4049873e004402482470365038611f80e081c70ca40b8404581060112070c39f011e07ac0d38257036607f402483d901c604c40ae83cb01c205920fec1eb07920f34171815d019e07f212bc01700220d2417941e381f20fec15c41cb8396062a0ecc1eb0396006406781648397072c0e680188367104414c40e387a60fc40e5834b079d03761cc839b0999023e120808f07361362047c28d0a4a023c287852b063a06cc24c81e30dee0ca42108529068e0e041988166811f023c1cf8299009206941cf81eb0a5603740ec82a901c6095a146c08f05da0a34184c3990a1d0a361ca828c85db1494176850f063a0c22176c08f073e0a3614c804901ba109a13dc3bf05da05e206ec3c906960d2420980dc83b304fc06e83e70571069e1cf8360834b0f4c1cf8374811f1364292870f04ea0e6c0d2808f04f60afc1fa828d063a069c0ec83930a510a36212850c811f07ac1e983f1073e090c04783ff02de0f9c14680f9027e0a6c0718428834b14941cd81eb04ea10c40d381b3034a07640f1848d072614ac294842d07be0d1c0e7827d06f604941138166886307ac18e852b0a1e10b6213808f8792023a215c127039d10a61e483cd045607f413e839f02b90916099869c845b089c13e408f848603741cf83cb069608b40b2827f011e0184159824501a1109e121839f055205bc092837b05bd101e0fb840687fb02841fe442586521092122c2450032089c14d80e301b905963858165031510961c9847d08410dd61f8837488430e9c20142f786420c6c28542a582d2067412382a4858b0bdc162441f85ee0ba21c9c345074e0e4a017c02f009d105e19981d287fb07dc1fe441588a20f72198c125039d09ae135802b04e10b7e19883de851b0a3415980f905be09fa209c0a90031104613f82b305350a7e00a827e848b091414f440f83da02d2143c1f7050d1036009801502d6018c13f4405813e07420f0c1e108f10486090811703390d8611f836087fb105c0e843f587020d1c1eb837687e7004409a43b5876a0ffa05ac3d101690da616a8319067d0a1e14383e086bf091c097815c86230b741af40018332000215bc31106d1016615b805881470b74051411f823e0502162c31b0589034e1f880d5002a) (q (ReplayFast.packedGroup 6 0x1dec006812d02ee0d5c0be874b02d6096c14d879f04ea0b2413480c7010e014c040805701860abc011819b00e100361e383c307760f1411f815c800b0f0c15483f9000e0e84002819100aa008411681fe800b0fe41e183bb000e0e841ab8005001a063c12d829b00f21c3c159808504d2030c04480650702014c03f81ad00f60de4028836b03ba13da006c00d051e09a4005807f01161dbc1c78136801b011c003818107420d5c1e182a902da0a4c0068015007609d4029807f010202dc063874300f6030c1508113057e06ec02881dd01d60252006c35707420a4c13a80070302005c39f8067010e014c03f808100a2031c3a180eb0019005e1ab83a105261c3c1d283bb0786088a00ac06f00ce030a006c3a7034100160308005002a03d4066400587860aa4003821d001a0604002828101ea03dc005806904520a3c00b810d066e00240408051017202dc13c874301de1e6200bc0f701ea0404088805300fe014405c81dd015d003602f835707f20e840c7829b04d20cf400e4007809607c41d083d3000e003400b8015002208ec12582b9065e0cec11583f1018a072a006c007009607c41d083d3001a0b4419787390199003602583a1052e001c018806301fe003411e8201037100c61d08266800f0034003812104fe003409083a1002a0044188823b0456011408781d100be0314078400d809607c40068031025e0d5c15c83af0566040c07e81c500ca0d940b180d701d202cc00a822b007902ce018800d06ae0d8a01ec1d1018900c6025819302be07c41d083d3042a0f141dd83c3078e1dfc079815d002602cc074400d809607c41d0826b0622078c018800d04e603ec10880ce80630f4c1d080fd00ce00f41b281c3042a086410b81c5035e0eec1e18031018607fc06d82bb06ee06c201ec04b062204bc13583a102ee00f4031827f024308fc15c403d87a600f40908209019d05761e9815d07ee0f3a120c2410d610a1618c81eb05aa065212cc00f04b106c60a581b082eb1b1c36f81750ce10a0e09d820b08550876097812d003106860d0821c84cb049c26842618dce1aac17d86a6829305241ba8153029a1a5a12ec0bf051a19d2121c6cb0dce051c36d41498d32052431b424186d21aca11ec0630fd105463588679017e18e20a7c151047a090405f8637029e18ca120c1df0c9a053c329423d8d6a02fc31e41e9823a06ac0c441e7853201220f1c26b003204bc152415f8486057a0e6c71b05c20b0a06bc29f01ad06be3cb81af0fa207320e8c26104ca0eba0e7c3bb0769072600b83f2834f0b5411e83ed06b60dc40f487210529067611882ea81e307c407840918122078a084c00f028103ee1e9819d07860ffa06ec25d04c20cfa024c14b00920374180837f0561037608480fb0092052c06e824102bf0b9c14482e281bb0f74246828501ba137417c84cc809307440d380fb0092052c082815f061e14920d3c1cf0742052c1ee84910392069c1af8528839f052c08481cf0de20a120e7c10901ba052c269831309b9042607d8105009103ee07d8323029604240afc35d0ee504260a5810907be122c22182ed0651042607d8323072503ee12080fb0602052c1ef848b088604241ef848b088610ac06e81cf0ee5042617383c9021103ee0af814b01f6079c1414285882a10aa0afc14b04820d6c1b683c905ce057a07dc399050a12d2068c0fb01a10ab628b839d0a610a9e23381d7888a075a0cac19501310a8e297839d0a2507860f0852485230d4416382310a2d0a1e16c826c84f30ab4151865e844f102c17741f583ea0e44322814d0d8107d636782a70d75077e351814d0d51042e02d805f0215076e37786dd071e1bb20e8c38d0a39073e2658325095d06e60c98365075e073408b8037044e0bd4067840c834f0d141d381a682bf03743b9409d86860c12024c30d0296012408683db03b60f74245844303720d2c0e84049850e07d402482910635012613c831b02960f742458443039e0744092809f05320c74024815f013a077a18ec24105c509e618d82790523052c1ee848b0886074404f834684f30c6c0a583dd0916110c21584c904f20a440e881cf0486027c09282e284f3140c18d814b07ba122c221827903a2073c18e809f024a0a6427c431b850e0b342824289815602a4144424b875e092c0e642b782520d3a148c39909f107d614884fc813b07d415b40978f1a02f404b809c854b0a94188c34906210c4e18d834c83730c4c04681b882970c341f0848b0912110c22281cf0296075a046c08d0f190e4e186827886db12fc192850e83bf0374273831d04f1057e024850309ba13cc0af81de862308ec188432386460db21c6c3210a1d0b6602d806305b1020e04182d8806b00d40b940a7814e0eca1c4c3d50df506a618581a88397072c074404d809a0a52078c04b075e0ae407880e887070e8c2074381810a20421bfc09f07650dd631981470c610c5605f86768293052434f40d381a60c541df8172832707c402583a303250bbe1eb80ca854f054c3264247847e0c420f1c38704820c5c0f1817882cf0e1c123838702f20ef40b34091877e0c5c153403387aa024417780328417082c0eb436d86da12f21b8c313027d087610e82af0ea10db619183250a110ca61cc84b4863f03dc19f4277865214ba0f3c277096a0c7c28940c983ce) (ReplayFast.packedGroup 6 0x46006800b08160efc1e2817906aa0e22006c00b08160f4409981c9001a03e409f83c5037e0e240c2818300ce0004205827d01f20efc0bc816d000a0e2c008808504aa093c14e8331001604fc009804705ca006c00e80150cc21b640a686e4802b03640368043041a037c00a841b01da087c0f986e3032e1b5a00ec66d0c4a0534337401b8cba1b540a686e0802305b4002800104da002c09f8013008e036410680df0e06020c12080ed053a0cc4334826100d60664107841d007e008c00d865c801b004c0e4813307d6002c0f7804708160f4401b8135022e046408d800d07ca098c00f8033030a0dbc0e5400d881607240008037071604d408a8117001604cc0f7800502f2073c0c18067001a01640ca400d875609f4006833103b5003619882448017102c006800b00520244101801d02e6098c13d400b801a004c00580050816004401b802506ae080c1f58133026a1e340f68117022a0e2c00f80b5030600ac06a820d02a20eac03484f30616077c181402b8232045c0688712804b0034008840b02f209ec1dd802502e5009e0098217029d009612c820303f60d642074011801a0244101813e801b004409f8011001a004c12c80bb000a085c085813d029100460098217002100861c581aa8023102c008838b000a01e2004c00907ae0dcc0bc4011811a00ac0a4400d804e0072005c32b000b04ac009840b042e084c002838702f20eec119801100160034004841904bd002e2058013000a00440828213070e05e40e78091020e085c10680250256058419c824100ca09bc11c800a802300ac033816680170eac1c3818d06b21004010400580160012006c12b08160032005c1050026085c012812b091e0964101814102910016205802502560014004800b001b021412782d30555002e00980110392044402240098286018c1794005820e04140098217004a04ac0008005001200bc0278109029100160058013042608340808105042e00940958057001a05cc09f80d3000a0b6c1e6809b045e00ac1bd82cb0316054408b806900a613d2006c12b0026002c02b8105042e00940068013041a040410b8025025600040e4806703ca007c136840f05ae05fc1d581bc801b015c000814907c600e4006812906ce19dc0a38674801b19cc03b8367027601ba005c101020a00940958133000a002c3398249050601da005c08900c219f417d867a800b102c0098025025604fc069802b01ba0cd4022806302850006000800507060b54009840b05560c7c19a820d057a002a002c40b00020094002800d00be04ac0f582d5064e041c0d3806100960bfc0c38011046a0132025c0b102c219cc1bd804a80cb02c403a406182520eb4051826480bf0414000400d80be0002002c05f026500062058005000201840994001881600140068001010e019404587b7017a01cc34d4065800a0034032800100e60202043c39f070e0ad2040c087024e092434681550d220e1c040408b875a06a4184408786961a1203ac34b0cfd01ce183830b0a3d012e0ea8366800b0e8c0f6800d00ca00042058383039e00140bc804b010e01cc03a812906cd021e1d1800904c60d82025c1c907d61e3400f800904c606ca006c0650026102c1e881ef044a0034043804b042e072c1f58192810f00040068065008e021c0448133014a147c185869a8113049c094817a810f04cc0408672810b0b040c38385040901960008013016200341e8840b00ca021404f81fd03c21c22042c21703250206093812906120b14268406581620b3c12b83eb000a0cca000c40b0122067c161871b013e0b6c1df83c502f20e0c1bd813300ca123c040800103a6111c22081c103460d141a7830b0a590206093812909bd000600980d9041a085c07280df0d9207d4360866b0d6e047400086be80cb024438d83c5070604cc16180bb0816067c03282590282004c03fc217029101ee0f081a903b2147a03cc10b028501c6205838a80df0df40ad4061870e01840bc40658162009c0e64045842e011202dc145023e06dc064404580ca07d201ec5310a460ab409480a5082e0a42018c1290a1204ec1ce82c703ae11ca00bc1c903ca0632009c01300f201bc20580cb077e089c00b810501f202c401e814107d2050c0d5800f00b600ec01840178276005c03880450285004e03c806f0816089c1f782630276005c038814107d206ac0f7800f002602b4018407988160fbc1c38079025201bc0e984470382102c1f7837b056d01e6113853080ab08c40b8805480df01bc03c8227014a148a03cc40b01960efc04f8173014a102c06583c107de089c01e8169028a06dc1f48141035601c4064800f03da039c1d386eb02ea07e42614071836e06ac10d406f8816032c1df82fc80d301a40378071029a02fc33a40718c6a0774317406f8d4a077c0ee863e80d318dc18a81de80cb09741ba825d0c6d007600e813e80bf0e1c050806700bd01861de824680bf04ac142405787d207a202ac3210339014e1cb809c80a3049404f81e6808f02ec0478096808b07bc085404181c20ba201ec13b002d00c6341868b02a618aa010c0210062199c0a986cc806305640aa864880431ba432c81570d89007605880ad012603e200bc0250d4100561458040801b102c1c38220800b0f0c1d08005047e05ba002c3f1000e0a041d0816d000a))) (q (ReplayFast.packedGroup 4 0x14000800300e6002401d800f028209341988242801301f4000c009070e001400181e1001a002c1a0800105ba0ba40d184668003000c000800906f60034018800b800614840008005000600241bd80e300150036000800300120dec01e400b8a3e0a8c16e800b0a5a144409480a500a9002e0f082e902760a9a004c40b0026000400280030016002400b821704bd002e20580050002002c004c00902860b64138400b80020014008800d0016097a006c80500190046205817907760e84207400d85e20262005c00307d2095c3c682cf004d000e205800b000604fc05580130222085c006804700020014038814900120a1c0a140038016011c205800304c600441a9801f07110046001801108160084131837b045e00340058047000a0e2c129805b028606dc00f806307120cb41ca8241002a04a413b826102a618ea00ac16504ee0bdc18586ca8023004c0018263001a002c023807e8007102c13d8173091e0004002800b001a102c0bc83d7012209ec0b980a9013e00d4023823700060944008825f0272047402d81b701fa00b40c486ff0482005410581d2802b049c0fc81b48023085c00940038016102c0f78179039e0f5c1de83c1001a0264138806300ba006400481230006097a006c00b03de102c006801101f20d641ab81cf02f1) (q (ReplayFast.packedGroup 2 0x1e071851c800b14040fb81a4800714ac166852b02960f7c24584430a4e04c4001852b000e0124092814b05bd000e25f800307fa1402001c003000a14ac1668526800b000c29584bf02960014053851c8007000418b83190005001616f80510765000e0f081d900f612da000c40b0716004c10b80050656) (ReplayFast.packedGroup 1 0x38003063200040024007800600140008317000600041808007040e02940e3842f0181001e0f0800300020c0400380410a3d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13631 : (runProg 6 (evenMask 217) (s13631,get4 s13631 0) p13631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h45 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4637 u45 45) u56 56) u109 109) u120 120)
  have u67 := (R (R (R (R Z4638 u45 45) u56 56) u109 109) u120 120)
  have u5 := (R (R (R (R Z4639 u45 45) u56 56) u109 109) u120 120)
  have u69 := (R (R (R (R Z4640 u45 45) u56 56) u109 109) u120 120)
  have u12 := (R (R (R (R (R Z4880 u45 45) u56 56) u76 76) u109 109) u120 120)
  have u26 := (R (R (R (R (R Z5394 u45 45) u56 56) u90 90) u109 109) u120 120)
  have u27 := (R (R (R (R (R Z5485 u45 45) u56 56) u91 91) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5832 u45 45) u56 56) u109 109) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5836 u45 45) u56 56) u109 109) u120 120) u127 127)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s13631 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1604 u91 91) u127 127),(R u63 Z3231 63),Z6592⟩,⟨(R u80 (R u71 Z368 71) 80),Z1924,Z3823,Z7084⟩,⟨(R u80 Z794 80),Z2242,(R (R (R (R Z5629 u45 45) u56 56) u109 109) u120 120),(R u80 Z794 80)⟩,⟨Z1114,Z2694,(R Z6200 u11 11),Z1114⟩⟩,⟨⟨(R u1 Z41 1),(R u1 Z1672 1),Z3378,Z6708⟩,⟨(R u26 (R u12 Z452 12) 26),(R u7 Z1984 7),Z3877,(R (R Z7217 u11 11) u28 28)⟩,⟨(R u65 Z856 65),(R u62 Z2365 62),(R (R Z5776 u56 56) u120 120),(R u65 Z856 65)⟩,⟨(R u7 Z1145 7),(R u126 Z2816 126),Z6352,(R u7 Z1145 7)⟩⟩,⟨⟨(R Z269 u5 5),(R u100 Z1752 100),Z3563,Z6793⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28),(R u71 Z2021 71),(R (R Z5039 u56 56) u120 120),Z7518⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u57 Z2509 57),Z5984,(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1206 u56 56),(R u121 Z2957 121),Z6432,(R Z1206 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R u100 Z1858 100),Z3663,Z6875⟩,⟨(R u80 Z680 80),(R u121 Z2119 121),(R (R Z5304 u56 56) u120 120),Z7709⟩,⟨(R Z1044 u5 5),Z2611,Z6068,(R Z1044 u5 5)⟩,⟨Z1495,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6504,Z1495⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u80 Z1635 80),(R u126 Z3302 126),Z6628⟩,⟨(R u1 Z392 1),Z1931,Z3858,Z7105⟩,⟨(R u80 (R Z805 u76 76) 80),(R u43 Z2248 43),(R (R Z5714 u56 56) u120 120),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1123,(R u53 Z2723 53),(R Z6224 u11 11),Z1123⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1698 65),Z3385,Z6737⟩,⟨Z473,(R u7 Z1992 7),Z3882,(R Z7244 u11 11)⟩,⟨(R u26 (R u20 Z879 20) 26),(R u63 (R u43 Z2407 43) 63),(R (R (R (R Z5829 u45 45) u56 56) u109 109) u120 120),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u71 Z1158 71),(R u63 (R u53 Z2839 53) 63),Z6368,(R u71 Z1158 71)⟩⟩,⟨⟨Z291,Z1763,Z3570,Z6805⟩,⟨(R (R Z623 u5 5) u45 45),Z2030,(R (R Z5244 u56 56) u120 120),Z7535⟩,⟨(R u20 Z973 20),(R u121 Z2541 121),Z6000,(R u20 Z973 20)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u121 Z2961 121),Z6452,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R u100 Z1863 100),Z3713,(R Z6914 u11 11)⟩,⟨(R Z703 u110 110),(R Z2159 u58 58),(R (R Z5543 u45 45) u109 109),Z7732⟩,⟨(R (R Z1074 u69 69) u117 117),Z2629,Z6092,(R (R Z1074 u69 69) u117 117)⟩,⟨(R u126 Z1535 126),Z3118,Z6520,(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u80 Z1642 80),Z3319,Z6652⟩,⟨(R u65 Z421 65),Z1957,Z3862,Z7168⟩,⟨(R u80 (R Z810 u76 76) 80),(R u12 Z2261 12),Z5733,(R u80 (R Z810 u76 76) 80)⟩,⟨Z1127,(R u53 Z2738 53),Z6248,Z1127⟩⟩,⟨⟨(R u65 Z68 65),Z1729,Z3443,(R Z6750 u11 11)⟩,⟨(R (R Z489 u76 76) u90 90),(R u7 Z1997 7),Z4931,(R Z7261 u11 11)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2451 u109 109) u127 127),(R (R Z5854 u56 56) u120 120),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z1167 71),(R (R Z2877 u117 117) u127 127),Z6392,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1845 100),Z3614,Z6816⟩,⟨(R (R Z647 u69 69) u109 109),Z2058,Z5271,Z7585⟩,⟨(R u20 Z980 20),(R Z2586 u58 58),Z6020,(R u20 Z980 20)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u126 (R u121 Z2992 121) 126),Z6468,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z1869 100),Z3763,(R Z7000 u28 28)⟩,⟨(R u80 (R u71 Z733 71) 80),(R Z2183 u110 110),Z5566,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1079,Z2646,Z6136,Z1079⟩,⟨(R u126 Z1546 126),(R u126 (R u121 Z3157 121) 126),(R Z6536 u28 28),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u80 Z1652 80),Z3341,Z6680⟩,⟨(R u65 Z428 65),(R Z1975 u110 110),Z3873,(R Z7204 u11 11)⟩,⟨(R u65 Z845 65),(R u100 Z2285 100),(R (R Z5761 u45 45) u109 109),(R u65 Z845 65)⟩,⟨(R u7 Z1137 7),(R u62 (R u53 Z2780 53) 62),Z6272,(R u7 Z1137 7)⟩⟩,⟨⟨Z141,(R u100 Z1741 100),Z3519,(R Z6755 u11 11)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u71 Z2013 71),Z5015,Z7490⟩,⟨Z917,(R u80 Z2489 80),(R Z5964 u11 11),Z917⟩,⟨(R u71 Z1174 71),(R u121 Z2951 121),(R Z6412 u28 28),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1853 100),Z3641,Z6838⟩,⟨Z652,(R Z2080 u120 120),(R (R (R (R Z5289 u45 45) u56 56) u109 109) u120 120),Z7624⟩,⟨(R u20 Z989 20),Z2605,Z6048,(R u20 Z989 20)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z3069 u91 91) u107 107) u127 127),Z6484,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1919 u69 69) u109 109),Z3782,(R Z7044 u11 11)⟩,⟨(R u71 Z742 71),(R Z2188 u110 110),(R (R Z5605 u56 56) u120 120),(R u71 Z742 71)⟩,⟨Z1105,Z2665,(R Z6184 u11 11),Z1105⟩,⟨(R u63 (R u27 Z1566 27) 63),(R u126 Z3199 126),Z6572,(R u63 (R u27 Z1566 27) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1605 u91 91) u127 127),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6596⟩,⟨(R u80 (R u71 Z369 71) 80),Z1925,Z3830,(R Z7085 u28 28)⟩,⟨(R u80 Z798 80),(R u43 Z2243 43),(R (R Z5635 u56 56) u120 120),(R u80 Z798 80)⟩,⟨Z1115,(R u100 Z2695 100),(R Z6208 u11 11),Z1115⟩⟩,⟨⟨(R u1 Z42 1),(R u1 Z1674 1),Z3380,Z6712⟩,⟨(R u12 Z453 12),(R u7 Z1986 7),Z3879,(R Z7223 u11 11)⟩,⟨Z859,(R u62 Z2367 62),(R (R Z5780 u56 56) u120 120),Z859⟩,⟨(R u7 Z1146 7),(R u126 Z2818 126),Z6356,(R u7 Z1146 7)⟩⟩,⟨⟨(R Z270 u5 5),Z1755,Z3564,Z6795⟩,⟨Z599,(R u71 Z2022 71),Z5225,Z7520⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u57 (R u53 Z2512 53) 57),Z5988,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1210,(R u121 Z2958 121),Z6440,Z1210⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1860 100),Z3689,Z6878⟩,⟨Z683,(R (R Z2131 u107 107) u109 109),(R (R Z5513 u45 45) u109 109),Z7720⟩,⟨Z1051,Z2612,Z6076,Z1051⟩,⟨Z1496,(R (R (R Z3097 u28 28) u58 58) u64 64),Z6508,Z1496⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1637,(R u126 Z3303 126),Z6632⟩,⟨(R u1 Z405 1),Z1937,Z3859,(R Z7118 u28 28)⟩,⟨(R u80 (R Z806 u76 76) 80),(R u43 (R u12 Z2249 12) 43),(R (R Z5725 u45 45) u109 109),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1124,(R u53 Z2729 53),(R Z6232 u11 11),Z1124⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1703 65),Z3388,(R Z6738 u28 28)⟩,⟨Z484,(R u7 Z1993 7),Z4926,(R Z7245 u11 11)⟩,⟨(R u26 Z882 26),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R (R Z5835 u45 45) u56 56) u109 109) u120 120),(R u26 Z882 26)⟩,⟨(R u71 Z1161 71),(R (R (R Z2872 u117 117) u120 120) u127 127),Z6376,(R u71 Z1161 71)⟩⟩,⟨⟨Z293,Z1765,Z3572,Z6807⟩,⟨(R (R Z625 u5 5) u45 45),(R Z2052 u36 36),(R (R Z5260 u45 45) u109 109),Z7561⟩,⟨(R u20 Z974 20),(R u121 Z2542 121),Z6004,(R u20 Z974 20)⟩,⟨(R u121 Z1279 121),(R u121 Z2962 121),(R Z6456 u28 28),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z337 7),(R u100 Z1865 100),Z3715,Z6955⟩,⟨(R u7 Z719 7),(R Z2161 u58 58),(R (R Z5559 u45 45) u109 109),(R Z7740 u28 28)⟩,⟨(R (R Z1075 u69 69) u117 117),Z2632,Z6100,(R (R Z1075 u69 69) u117 117)⟩,⟨(R u126 Z1536 126),Z3119,Z6524,(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u80 Z1644 80),Z3326,Z6656⟩,⟨(R u65 Z422 65),(R Z1971 u110 110),Z3864,(R Z7179 u11 11)⟩,⟨(R u1 Z823 1),(R u100 Z2279 100),(R (R Z5735 u56 56) u120 120),(R u1 Z823 1)⟩,⟨Z1128,(R (R u53 Z2740 53) u61 61),Z6252,Z1128⟩⟩,⟨⟨(R u65 Z69 65),(R Z1734 u36 36),Z3446,(R Z6751 u11 11)⟩,⟨(R (R Z490 u76 76) u90 90),(R u71 Z2007 71),(R (R Z5004 u45 45) u109 109),(R Z7262 u11 11)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2452 u107 107) u127 127),(R (R Z5866 u56 56) u120 120),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z1169 71),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z6400,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z297 u69 69),(R u100 Z1847 100),Z3615,Z6835⟩,⟨(R (R Z649 u69 69) u109 109),(R u100 Z2061 100),(R (R Z5274 u56 56) u120 120),Z7586⟩,⟨(R u20 Z982 20),Z2598,Z6024,(R u20 Z982 20)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u126 (R u121 Z2996 121) 126),Z6472,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R u100 Z1870 100),Z3775,(R Z7039 u11 11)⟩,⟨(R u80 (R u71 Z736 71) 80),(R Z2185 u110 110),(R (R Z5569 u56 56) u120 120),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1082,Z2649,Z6152,Z1082⟩,⟨Z1553,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6552 u28 28),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1654,Z3372,Z6684⟩,⟨(R u65 Z431 65),(R Z1976 u110 110),Z3874,(R Z7211 u11 11)⟩,⟨(R u65 Z847 65),(R u62 Z2360 62),(R (R Z5763 u45 45) u109 109),(R u65 Z847 65)⟩,⟨(R u7 Z1139 7),(R u62 (R u53 Z2781 53) 62),Z6276,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1744,Z3522,(R Z6761 u11 11)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u71 Z2016 71),Z5016,Z7497⟩,⟨(R u27 (R u20 Z926 20) 27),(R u80 Z2498 80),Z5968,(R u27 (R u20 Z926 20) 27)⟩,⟨(R u71 Z1175 71),(R u121 Z2954 121),Z6416,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1854 100),Z3644,Z6852⟩,⟨Z657,Z2083,Z5292,Z7627⟩,⟨(R (R u20 Z994 20) u28 28),Z2607,Z6052,(R (R u20 Z994 20) u28 28)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z3071,Z6488,(R (R (R Z1445 u76 76) u84 84) u91 91)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3789,(R Z7046 u11 11)⟩,⟨(R u71 Z745 71),(R u43 Z2194 43),(R (R Z5609 u45 45) u109 109),(R u71 Z745 71)⟩,⟨Z1106,Z2666,(R Z6188 u11 11),Z1106⟩,⟨(R (R Z1601 u91 91) u127 127),(R u126 Z3201 126),Z6576,(R (R Z1601 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1606,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6600⟩,⟨(R u71 Z370 71),Z1926,Z3833,Z7091⟩,⟨(R u80 Z800 80),(R u43 Z2245 43),(R (R Z5640 u56 56) u120 120),(R u80 Z800 80)⟩,⟨Z1119,(R u100 Z2700 100),(R Z6212 u11 11),Z1119⟩⟩,⟨⟨(R u65 Z62 65),(R u65 Z1689 65),Z3382,Z6728⟩,⟨(R u26 (R u12 Z456 12) 26),(R u7 Z1987 7),Z3880,(R Z7234 u11 11)⟩,⟨Z864,(R u62 Z2368 62),(R (R (R (R Z5820 u45 45) u56 56) u109 109) u120 120),Z864⟩,⟨(R u7 Z1148 7),Z2825,Z6360,(R u7 Z1148 7)⟩⟩,⟨⟨Z288,Z1756,Z3566,Z6802⟩,⟨(R Z620 u5 5),(R u71 Z2023 71),(R (R Z5227 u45 45) u109 109),Z7521⟩,⟨(R (R Z969 u67 67) u91 91),(R u57 (R u53 Z2518 53) 57),(R Z5992 u28 28),(R (R Z969 u67 67) u91 91)⟩,⟨Z1222,(R u121 Z2959 121),Z6444,Z1222⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u100 Z1861 100),Z3696,Z6880⟩,⟨(R u80 Z689 80),Z2136,(R (R Z5534 u45 45) u109 109),Z7724⟩,⟨(R (R Z1072 u69 69) u117 117),Z2613,Z6080,(R (R Z1072 u69 69) u117 117)⟩,⟨Z1498,Z3106,Z6512,Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u80 Z1638 80),(R u126 Z3306 126),Z6636⟩,⟨(R u65 Z415 65),Z1951,Z3860,Z7124⟩,⟨(R u80 (R Z807 u76 76) 80),(R u43 (R u12 Z2252 12) 43),(R (R Z5727 u45 45) u109 109),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1125,(R u53 Z2732 53),Z6240,Z1125⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1704 65),Z3390,Z6746⟩,⟨(R (R Z487 u76 76) u90 90),(R u7 Z1995 7),Z4927,(R (R Z7253 u11 11) u28 28)⟩,⟨Z897,(R (R Z2449 u107 107) u109 109),Z5838,Z897⟩,⟨(R u71 Z1163 71),(R (R (R Z2873 u117 117) u120 120) u127 127),Z6380,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1788 u3 3) u36 36),Z3589,Z6814⟩,⟨Z626,(R (R Z2053 u36 36) u56 56),(R (R Z5265 u56 56) u120 120),Z7566⟩,⟨(R u20 Z976 20),(R Z2581 u58 58),Z6008,(R u20 Z976 20)⟩,⟨(R u121 Z1280 121),(R u121 Z2963 121),Z6460,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z338 7),(R u100 Z1866 100),Z3716,Z6968⟩,⟨(R u7 Z720 7),Z2164,(R (R Z5561 u45 45) u109 109),Z7840⟩,⟨Z1076,(R Z2635 u59 59),Z6124,Z1076⟩,⟨(R u126 Z1541 126),Z3120,Z6528,(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u80 Z1646 80),Z3328,Z6664⟩,⟨(R u65 Z424 65),(R Z1972 u110 110),Z3866,(R Z7185 u11 11)⟩,⟨(R u65 Z840 65),Z2280,(R (R Z5740 u56 56) u120 120),(R u65 Z840 65)⟩,⟨(R u7 Z1132 7),Z2772,Z6260,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1739 100),Z3447,(R Z6752 u11 11)⟩,⟨(R (R Z492 u76 76) u90 90),(R u71 Z2010 71),(R (R Z5009 u56 56) u120 120),(R Z7288 u11 11)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2453 u107 107) u109 109) u127 127),Z5956,(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z1171 71),(R u121 Z2949 121),Z6404,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1850 100),Z3616,Z6836⟩,⟨(R (R Z650 u69 69) u109 109),(R u100 Z2067 100),(R (R Z5286 u45 45) u109 109),Z7609⟩,⟨(R u20 Z983 20),Z2599,Z6028,(R u20 Z983 20)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R u126 (R u121 Z2997 121) 126),Z6476,(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z361 71),Z1871,Z3776,(R Z7040 u11 11)⟩,⟨(R u80 (R u71 Z739 71) 80),Z2186,(R (R Z5574 u56 56) u120 120),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1088,Z2658,Z6168,Z1088⟩,⟨(R u27 Z1554 27),(R u126 Z3195 126),(R Z6564 u28 28),(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u1 Z1663 1),Z3373,Z6688⟩,⟨Z436,Z1977,Z3875,(R Z7212 u11 11)⟩,⟨(R u65 Z849 65),(R u62 Z2362 62),(R (R (R (R Z5765 u45 45) u56 56) u109 109) u120 120),(R u65 Z849 65)⟩,⟨(R u7 Z1141 7),(R u62 Z2789 62),Z6284,(R u7 Z1141 7)⟩⟩,⟨⟨Z267,(R u100 Z1749 100),Z3524,(R Z6762 u11 11)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u71 Z2018 71),(R (R Z5018 u56 56) u120 120),Z7499⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u80 Z2500 80),Z5976,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1177,(R u121 Z2955 121),Z6424,Z1177⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z1856 100),Z3645,Z6860⟩,⟨Z661,(R u57 (R u43 Z2086 43) 57),(R (R Z5295 u56 56) u120 120),Z7685⟩,⟨Z1023,Z2608,Z6056,Z1023⟩,⟨Z1461,(R (R (R Z3092 u58 58) u59 59) u64 64),Z6492,Z1461⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z1922 u69 69) u109 109) u117 117),Z3803,(R Z7049 u11 11)⟩,⟨(R u80 Z787 80),(R (R u43 Z2210 43) u59 59),(R (R Z5614 u56 56) u120 120),(R u80 Z787 80)⟩,⟨Z1108,(R u20 Z2670 20),(R Z6192 u11 11),Z1108⟩,⟨(R (R Z1602 u91 91) u127 127),(R u126 Z3208 126),Z6580,(R (R Z1602 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6604⟩,⟨Z387,Z1928,Z3854,Z7096⟩,⟨(R u80 Z804 80),(R u43 (R u12 Z2246 12) 43),(R (R Z5709 u45 45) u109 109),(R u80 Z804 80)⟩,⟨Z1121,(R u100 Z2706 100),(R Z6216 u11 11),Z1121⟩⟩,⟨⟨(R u65 Z63 65),(R u65 Z1692 65),Z3384,Z6735⟩,⟨(R u26 Z459 26),(R u7 Z1990 7),Z3881,(R Z7241 u11 11)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2401,(R (R (R (R Z5825 u45 45) u56 56) u109 109) u120 120),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1149 7),(R u63 (R u53 Z2836 53) 63),(R Z6364 u28 28),(R u7 Z1149 7)⟩⟩,⟨⟨Z289,Z1757,Z3568,Z6804⟩,⟨(R (R Z621 u5 5) u45 45),Z2024,Z5229,(R Z7530 u28 28)⟩,⟨(R u20 Z971 20),(R u121 Z2535 121),Z5996,(R u20 Z971 20)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u121 Z2960 121),Z6448,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z334,(R u100 Z1862 100),Z3707,Z6883⟩,⟨(R u80 Z692 80),Z2151,(R (R Z5539 u56 56) u120 120),Z7727⟩,⟨(R (R Z1073 u69 69) u117 117),Z2623,Z6084,(R (R Z1073 u69 69) u117 117)⟩,⟨(R u126 Z1530 126),Z3114,Z6516,(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u80 Z1640 80),Z3318,Z6644⟩,⟨(R u65 Z418 65),Z1954,Z3861,Z7126⟩,⟨(R u80 (R Z809 u76 76) 80),Z2254,(R (R (R (R Z5729 u45 45) u56 56) u109 109) u120 120),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1126,(R u53 Z2735 53),Z6244,Z1126⟩⟩,⟨⟨(R u65 Z67 65),Z1712,Z3433,(R Z6748 u11 11)⟩,⟨(R Z488 u76 76),(R u7 Z1996 7),(R (R Z4929 u45 45) u109 109),(R Z7258 u11 11)⟩,⟨Z909,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5840 u56 56) u120 120),Z909⟩,⟨(R u71 Z1165 71),(R (R (R Z2875 u117 117) u120 120) u127 127),Z6384,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1817 u67 67) u107 107),Z3613,Z6815⟩,⟨Z631,(R (R Z2055 u36 36) u56 56),(R (R Z5269 u45 45) u109 109),Z7584⟩,⟨(R u20 Z977 20),(R Z2582 u58 58),Z6012,(R u20 Z977 20)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2964 121),Z6464,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R u100 Z1868 100),Z3756,Z6989⟩,⟨(R u7 Z725 7),Z2171,(R (R (R (R Z5563 u45 45) u56 56) u109 109) u120 120),Z7852⟩,⟨Z1077,Z2645,Z6128,Z1077⟩,⟨(R u126 Z1542 126),Z3123,Z6532,(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u80 Z1649 80),Z3333,Z6672⟩,⟨(R u65 Z427 65),(R Z1974 u110 110),Z3868,(R Z7202 u11 11)⟩,⟨(R u65 Z843 65),(R u100 Z2282 100),(R (R Z5744 u56 56) u120 120),(R u65 Z843 65)⟩,⟨(R u7 Z1135 7),(R u62 (R u53 Z2777 53) 62),Z6268,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z71 65),(R u100 Z1740 100),Z3509,(R Z6753 u11 11)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u71 Z2012 71),(R (R Z5013 u45 45) u109 109),Z7316⟩,⟨(R (R Z916 u84 84) u90 90),Z2454,Z5960,(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z1172 71),(R u121 Z2950 121),Z6408,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u100 Z1851 100),Z3620,Z6837⟩,⟨(R (R Z651 u69 69) u109 109),(R u100 Z2074 100),(R (R Z5287 u45 45) u109 109),Z7620⟩,⟨(R u20 Z986 20),Z2602,Z6040,(R u20 Z986 20)⟩,⟨(R (R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28) u59 59),(R u121 Z3046 121),Z6480,(R (R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z1893 u5 5) u45 45),Z3780,(R Z7042 u11 11)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z2187 u110 110),(R (R Z5578 u56 56) u120 120),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1103,Z2660,(R Z6172 u11 11),Z1103⟩,⟨(R u63 (R u27 Z1560 27) 63),(R u126 Z3197 126),(R Z6568 u28 28),(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u1 Z1666 1),Z3376,Z6700⟩,⟨Z440,(R u7 Z1981 7),Z3876,(R Z7216 u11 11)⟩,⟨(R u65 Z851 65),(R u62 Z2364 62),(R (R Z5771 u56 56) u120 120),(R u65 Z851 65)⟩,⟨(R u7 Z1143 7),(R u126 Z2815 126),Z6292,(R u7 Z1143 7)⟩⟩,⟨⟨(R Z268 u5 5),(R u100 Z1750 100),Z3550,Z6775⟩,⟨(R u12 Z561 12),(R u71 Z2019 71),(R (R (R (R Z5033 u45 45) u56 56) u109 109) u120 120),Z7508⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2501 u110 110),Z5980,(R (R Z966 u67 67) u84 84)⟩,⟨(R u20 Z1194 20),(R u121 Z2956 121),Z6428,(R u20 Z1194 20)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1857 100),Z3651,Z6864⟩,⟨(R u80 Z679 80),(R u121 Z2117 121),(R (R Z5300 u56 56) u120 120),(R Z7696 u28 28)⟩,⟨(R u53 Z1032 53),Z2610,Z6060,(R u53 Z1032 53)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6500,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3806,(R Z7050 u11 11)⟩,⟨(R u80 Z788 80),(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R Z5627 u45 45) u109 109),(R u80 Z788 80)⟩,⟨Z1109,(R u20 Z2681 20),(R (R Z6196 u11 11) u28 28),Z1109⟩,⟨(R Z1603 u127 127),(R u126 (R Z3210 u110 110) 126),Z6584,(R Z1603 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13631 ok13631)
