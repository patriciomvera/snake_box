import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7969849206241004863510) (lf 155653)) (node (lf 2751782921) (lf 112160655638556) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160192310947151912) (lf 1130512369530224682) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 352267) (lf 327691) (lf 8781541988576371720240) (lf 352267)) (node (lf 106114751766673) (lf 1008911876090232872) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 1117004865827717196) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 5682263782215928414216) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 109960491647048) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119024) (lf 1116987273641410604) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904298930389) (lf 1080987063388209242) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847))) (node (node (lf 120956816408716) (lf 1106026) (lf 120956816408716) (lf 120956816408716)) (node (lf 7896134315035445444742) (lf 1008918473160097846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942040) (lf 1130485979237498892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 6124994653782087483412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3473789) (lf 101165405175834) (lf 1204359)) (node (lf 26941055131661) (lf 10469720092) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 104465953628222) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 9328607286) (lf 999907981276201030) (lf 95118293082253)) (node (lf 1515669) (lf 112157300195368) (lf 1515669) (lf 1515669)) (node (lf 122610110882003) (lf 13691076684) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 7453160220494521352200) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 13691314252) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 8855355984270085161004) (lf 15235342531) (lf 15235342531)) (node (lf 104576584825608357357961290) (lf 15033253984) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 1008892084880736284) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 125351439925302) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 1130500273425743892) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 828753600833699860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 954848892238331932) (lf 891813892429758502) (lf 4630683653)) (node (lf 3288719403) (lf 136349911810076) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 8265105225299742343240) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 138001863278660) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 442379) (lf 8781541996272953114686) (lf 1302673)) (node (lf 32439015923739) (lf 14362001448) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 7969741112153366380552) (lf 2039929) (lf 2039929))) (node (node (lf 5972877333) (lf 1035945571368353878) (lf 5972877333) (lf 5972877333)) (node (lf 125908377182403) (lf 9150593961442522431532) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305037) (lf 9150666050922397696102) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315))) (node (node (lf 6644129827) (lf 10469425180) (lf 6644129827) (lf 6644129827)) (node (lf 110514207752328) (lf 12885426234) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407143526567) (lf 137998776270870) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539287) (lf 7453367392674450538516) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1237127) (lf 9328574504) (lf 8191327237512327004198) (lf 1237127)) (node (lf 16040452267) (lf 6040240168) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 1117002666804592712) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 136348770959418) (lf 3288473613) (lf 3288473613)) (node (lf 11732412989545260630046) (lf 1080990361923141672) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769429) (lf 14362034262) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 855785093397463048) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957989897410068490) (lf 15033491552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 6040272950) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160269340878) (lf 1130484879457419272) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457325) (lf 7305676342096147333132) (lf 3457325) (lf 3457325))) (node (node (lf 1876101) (lf 7527172387765978988572) (lf 1876101) (lf 1876101)) (node (lf 927853687049044106) (lf 15033172026) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121098343) (lf 1130534358689366042) (lf 8121098343) (lf 8121098343)) (node (lf 3424613) (lf 7453250300183650320406) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 909809593470238742) (lf 286731)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 116561118134336) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076801099) (lf 1130525563669954602) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1400971) (lf 900814488306286603) (lf 882809992917844030) (lf 1400971)) (node (lf 864788446912544912) (lf 12885426216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990909030104334484) (lf 8855446073854818779212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007699) (lf 7010429355525432049672) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 1035937874786959432) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 1008925627905638600) (lf 126450951569498) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3318163) (lf 8191246156226359771144) (lf 3318163) (lf 3318163))) (node (node (lf 253979) (lf 16107233392) (lf 253979) (lf 253979)) (node (lf 8486466157489704943750) (lf 1008922871206674486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 675621313334919188) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 136348770959367) (lf 891797393983979546) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 9150593952646429409308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 7896125307828606435400) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 16845832272) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 116557561364534) (lf 118759604551760) (lf 112711552966797)) (node (lf 65425170161703) (lf 963886874261880872) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653084887) (lf 963886874530332756) (lf 135804653084887) (lf 135804653084887)) (node (lf 958549) (lf 6272586614173472079880) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 1026937272601968724) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 1035953265735155812) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7305577262904345001996) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 1116978477548240924) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 1080990361923141686) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 137998642053140) (lf 15906676933) (lf 15906676933)) (node (lf 3293521) (lf 8191102047635353419796) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 1008892087766876188) (lf 999900283486847014) (lf 13221568645)) (node (lf 3154468903) (lf 900814488306286632) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 13422510152) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 61030076833839) (lf 138001997496390) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433739) (lf 112159514787898) (lf 8191327250706466537534) (lf 1433739)) (node (lf 4362575931) (lf 737320) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 1026937270387376212) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 828755799051681800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 172041) (lf 14362435670) (lf 172041) (lf 172041)) (node (lf 125908377215173) (lf 125355869110316) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 16107044970) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785))) (node (node (lf 1859747) (lf 85767947239452) (lf 1859747) (lf 1859747)) (node (lf 50032947060803) (lf 109958276907066) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143297191) (lf 1130494776270176282) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 972858889278717972) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2751602697) (lf 112159514787880) (lf 972878685991010346) (lf 2751602697)) (node (lf 8781505959783715651750) (lf 7113981992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 136352864600136) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210993) (lf 5682227753418909384712) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957257) (lf 105562445135936) (lf 5435957257) (lf 5435957257)) (node (lf 105565935485086) (lf 136347495776296) (lf 105565935485086) (lf 105565935485086)) (node (lf 8120901717) (lf 123159664394326) (lf 8120901717) (lf 8120901717)) (node (lf 2105565) (lf 972878683709308936) (lf 2105565) (lf 2105565))) (node (node (lf 85772310036618) (lf 125353654567012) (lf 85772310036618) (lf 85772310036618)) (node (lf 98530627489893313900199942) (lf 7114014774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1008928926440472734) (lf 1130496974085505032) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326257) (lf 7305703363693911605260) (lf 3326257) (lf 3326257))) (node (node (lf 56628540153895) (lf 8265042150715703230492) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 15435874362) (lf 1679437) (lf 1679437)) (node (lf 8121016361) (lf 1130507971215212582) (lf 8121016361) (lf 8121016361)) (node (lf 3309929) (lf 7305703369191469744150) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 828753601236353050) (lf 548899)) (node (lf 90068884532267570048622602) (lf 9150539909450900865052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472097464460) (lf 12885639232) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 109412288176133265261609034) (lf 1130511270421233712) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 42333143965709) (lf 1008900883859898412) (lf 972881985465417790) (lf 42333143965709)) (node (lf 1080969475564863632) (lf 1026930672914726952) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 1026932872340865100) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7969660047360073564168) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 13422878792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 8486403088396713525292) (lf 5570617411) (lf 5570617411)) (node (lf 1117015867454554312) (lf 868442) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 972852292208951304) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 16644137080) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 117654858416182) (lf 4899528773) (lf 4899528773)) (node (lf 15504023779) (lf 137998105182220) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 6272586620770541846548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 85771235541020) (lf 8191120071929467584550) (lf 1597603)) (node (lf 15906218155) (lf 1035913683316555804) (lf 15906218155) (lf 15906218155)) (node (lf 16040714443) (lf 112163608428616) (lf 16040714443) (lf 16040714443)) (node (lf 16175177933) (lf 1130512370872401982) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 123154631229494) (lf 1071975470918910040) (lf 7527046286980976582794)) (node (lf 16711688377) (lf 1080980466318344232) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415255) (lf 9150548947436481200212) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 693629114774667272) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1117009264881107028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 9150539918246993887276) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869853) (lf 1080989262411546724) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223))) (node (node (lf 532497) (lf 7379472334386467536924) (lf 532497) (lf 532497)) (node (lf 5436416009) (lf 1117024657037197366) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 1130494776001740822) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 7969786154746709934100) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1220741) (lf 1080949681536499740) (lf 7453340380972290916390) (lf 1220741)) (node (lf 7449468967) (lf 1080958476085461032) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1026930673317609544) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 138002265931850) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 9060433978) (lf 972885277557784644) (lf 1695879)) (node (lf 4362575901) (lf 1080987063388209192) (lf 4362575901) (lf 4362575901)) (node (lf 5973401685) (lf 8855473099850629562452) (lf 5973401685) (lf 5973401685)) (node (lf 136905708208312) (lf 7969759126551875895304) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1261056275651919880) (lf 9329000538) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 117111747289221) (lf 1080958476085968940) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690001951) (lf 137999045009434) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 7969687071156861091852) (lf 3211559) (lf 3211559))) (node (node (lf 12013887651) (lf 7379562406379015110684) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1117009263874179130) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071983720075411622) (lf 138001058578458) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 6272586621870053474326) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 126450682626059) (lf 972878686393663536) (lf 900799099506311300)) (node (lf 62126769446957) (lf 109955995090984) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 8486457149184428113996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107185) (lf 828739306377019400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731940489) (lf 12885426183) (lf 9731940489) (lf 9731940489)) (node (lf 35738356260913) (lf 16643981352) (lf 35738356260913) (lf 35738356260913)) (node (lf 8120901705) (lf 126458199326806) (lf 8120901705) (lf 8120901705)) (node (lf 17249018081) (lf 7305766411889671651336) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946378253) (lf 126453166194790) (lf 1946378253) (lf 1946378253)) (node (lf 98531217821735768159698950) (lf 900825483422728246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690018385) (lf 1130511267736879112) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 882806691430170636) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 9150485866255372320796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7822320312737077985344) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584129065) (lf 137999850012710) (lf 7584129065) (lf 7584129065)) (node (lf 3162479) (lf 882806692101259286) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 8191102050933888303130) (lf 1204357)) (node (lf 94569476931722) (lf 117658213859356) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 125357211287616) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 972874284790382640) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 107764488208452) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 13422362664) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 8855473095452583051340) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 6493929528659879837704) (lf 2056403) (lf 2056403))) (node (node (lf 10537312403) (lf 1026932874555457612) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 52232909905995) (lf 125359358771296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 864776894657396764) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 737334) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 1130488178797658132) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7453178241490100633620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 900805696441352220) (lf 8191147093527231856678) (lf 1409359877)) (node (lf 130304007577741) (lf 1080949679992946716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 8412670170690432434248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906480301) (lf 1130525565012131902) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 131950724382774) (lf 7969876249829001691198) (lf 647199)) (node (lf 33539064422427) (lf 1008923970718318632) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 14227816532) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 7010510420318724866056) (lf 16712130791) (lf 16712130791))) (node (node (lf 117658348609670) (lf 117657073041494) (lf 117658348609670) (lf 117658348609670)) (node (lf 117111478853827) (lf 117659287601196) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241820749) (lf 131956697071716) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 7010438364923710062604) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 864776894657511452) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 105559156588602) (lf 119310502125705) (lf 119310502125705)) (node (lf 65428391780423) (lf 1130507970141470742) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359063) (lf 7305766418486741418004) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 10470088732) (lf 8781505954281794551846) (lf 188423)) (node (lf 12819243183) (lf 105557411676200) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 8855473093253559795784) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317645164718) (lf 138003205521488) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7600842271574581133446) (lf 125353654517818) (lf 1071975465952673872) (lf 7600842271574581133446)) (node (lf 34638576148527) (lf 1080989262411497512) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426882121) (lf 14227947604) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007707) (lf 7010555456314998652936) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 1106010) (lf 50031738740763) (lf 50031738740763)) (node (lf 7822338331541218279556) (lf 131952938975276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12913153249393488019486) (lf 138001460928574) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195179) (lf 7453232280287582666764) (lf 3195179) (lf 3195179))) (node (node (lf 1876131) (lf 864776897476165660) (lf 1876131) (lf 1876131)) (node (lf 99740291233317385788735498) (lf 126450683035706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145509) (lf 1130514567479771162) (lf 7584145509) (lf 7584145509)) (node (lf 3440993) (lf 6494001593950499291158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960827576452) (lf 131948911853579) (lf 8191210149419573297200) (lf 109960827576452)) (node (lf 91882494649641645491191824) (lf 475176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 116561923440716) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990128) (lf 7453115184498247565320) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 918844280247222283) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 1116987273641377836) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509769) (lf 131955757547606) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 8191210127429340741640) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 15435874315) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 109958276907062) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944728738600517712) (lf 1130522262853320712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 8781541968785162420236) (lf 3244351) (lf 3244351))) (node (node (lf 126455515504774) (lf 8412634117704157593628) (lf 126455515504774) (lf 126455515504774)) (node (lf 100344827939109294114947084) (lf 109964048269376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121098313) (lf 1130500274902138922) (lf 8121098313) (lf 8121098313)) (node (lf 3408241) (lf 999900282413105174) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 8191210135125922136086) (lf 286725)) (node (lf 3288670217) (lf 7896161312436369653788) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 7896161332227578953792) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605658472488) (lf 1130514568553513002) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 614411) (lf 1138728) (lf 972874282441506864) (lf 614411)) (node (lf 132504104607917) (lf 1026926274868150312) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573217476) (lf 13690945612) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1008916274136809479) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922744) (lf 11543199788) (lf 140750441922744) (lf 140750441922744)) (node (lf 136903762026697) (lf 15033172058) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 7453376393276635529224) (lf 3227907) (lf 3227907))) (node (node (lf 990878240020267148) (lf 1138794) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 1035940071326974006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140752589668572) (lf 1130488178260787212) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 6493929535256949604372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3506557) (lf 972878684917268506) (lf 1335431)) (node (lf 59926672416811) (lf 8412724189696705167388) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989323) (lf 131954281152576) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 138001461477438) (lf 7584194661) (lf 7584194661))) (node (node (lf 112710479126669) (lf 105557411676171) (lf 1071965575314260038) (lf 112710479126669)) (node (lf 12349489300) (lf 1080976068271767592) (lf 12349489300) (lf 12349489300)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1126035161941164210) (lf 675614716265152520) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14295474325) (lf 963886877550231636) (lf 14295474325) (lf 14295474325)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 104576584825608357357961242) (lf 9150666047623862812768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 828743704692031500) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1035913683047612444) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 1080989262411497526) (lf 5436416069) (lf 5436416069)) (node (lf 13134604257418382426180) (lf 1130507970007253012) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178833) (lf 7010510426915794632724) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 963856091224653852) (lf 909828290939273254) (lf 9463472261)) (node (lf 3288719399) (lf 94561624227880) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487368) (lf 9150548940839411433544) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856929839) (lf 1130525565414785092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433745) (lf 1138742) (lf 972881979022901310) (lf 1433745)) (node (lf 94905178124558541550665770) (lf 7114276904) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 9150593983432754987092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583256) (lf 8191102041038283653128) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 188425) (lf 1080981567642140758) (lf 188425) (lf 188425)) (node (lf 117111747322053) (lf 123156845821996) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 131956831289446) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083))) (node (node (lf 1368227) (lf 864776894657544220) (lf 1368227) (lf 1368227)) (node (lf 118760746303624) (lf 954873077803057210) (lf 118760746303624) (lf 118760746303624)) (node (lf 127008828350631) (lf 1130522263792844822) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 882786896194338836) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 9328607272) (lf 828759099868315690) (lf 1368199)) (node (lf 12819226791) (lf 123151745204264) (lf 12819226791) (lf 12819226791)) (node (lf 963886882651390098) (lf 13422641224) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129856946257) (lf 1130534363252768862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957261) (lf 1105978) (lf 5435957261) (lf 5435957261)) (node (lf 105565935485086) (lf 1117019159478976552) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510288981) (lf 8412724221582542372950) (lf 6510288981) (lf 6510288981)) (node (lf 2056429) (lf 882806691161735176) (lf 2056429) (lf 2056429))) (node (node (lf 87421711769747) (lf 15033171979) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630279) (lf 123151745237046) (lf 1630279) (lf 1630279)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178801) (lf 7453250294686092181516) (lf 3178801) (lf 3178801))) (node (node (lf 125355869618308) (lf 7822320292945868685340) (lf 125355869618308) (lf 125355869618308)) (node (lf 113263389532298) (lf 15301640250) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584145481) (lf 1130496976098770982) (lf 7584145481) (lf 7584145481)) (node (lf 3457381) (lf 8191120063133374562326) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 972859988790345750) (lf 548875)) (node (lf 58827831861283) (lf 8486457122796149047324) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062970472097464516) (lf 8265105220901695832128) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076801067) (lf 1130534359763107882) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1663115) (lf 900814492802809900) (lf 891817192172601406) (lf 1663115)) (node (lf 1080969475564880044) (lf 918844280247222312) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573102740) (lf 9150593979034708475980) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 109960491778120) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 7527172396562072010796) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454570708) (lf 1080990361923141722) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3350935) (lf 8781541966586139164680) (lf 3350935) (lf 3350935))) (node (node (lf 253975) (lf 16107266160) (lf 253975) (lf 253975)) (node (lf 1646665) (lf 1117009263874179126) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 1130507969470382092) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7969669061156398088212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 85771235426332) (lf 828755801064947750) (lf 1597579)) (node (lf 11068532865974057410572) (lf 123155772080156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449862223) (lf 8486421118188385828936) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 138003608961118) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 117656804573238) (lf 122058139484240) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1008922871206674472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881943) (lf 8265105231896812109908) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 7010456377123196321800) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 116557561544788) (lf 3691175955) (lf 3691175955)) (node (lf 46734412161093) (lf 8412670155297269645356) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321755) (lf 8855473108646722584676) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7453151215494289850380) (lf 3244303) (lf 3244303))) (node (node (lf 532509) (lf 10469310492) (lf 532509) (lf 532509)) (node (lf 4899512329) (lf 15435874358) (lf 4899512329) (lf 4899512329)) (node (lf 129757741859012) (lf 1130525562193559572) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 828755799856988180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 1026906486276390940) (lf 1071957877524906022) (lf 10000375941)) (node (lf 4228243499) (lf 954857684640038952) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 9150593976835685220424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503521126143666798638) (lf 1130522267014070342) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695883) (lf 116557292929082) (lf 8781623061066245931070) (lf 1695883)) (node (lf 4094124077) (lf 1026943867054456872) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348821) (lf 8855464092651374805076) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200477912) (lf 7010528434717234380808) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 729109) (lf 123154631229530) (lf 729109) (lf 729109)) (node (lf 117111478853765) (lf 1035922479409578028) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008927826794610844) (lf 16643981418) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244321) (lf 7231817308207136849932) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 85769020981276) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 13422362682) (lf 58829040083011) (lf 58829040083011)) (node (lf 135805189808295) (lf 765696606900404250) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 8191327227616722354196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899282953) (lf 117656804573224) (lf 7453340383171314171946) (lf 4899282953)) (node (lf 1450033) (lf 131948911968296) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 954875277229064268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 6124949611188743929864) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 401425) (lf 1026926277485690944) (lf 401425) (lf 401425)) (node (lf 105565935485086) (lf 868392) (lf 105565935485086) (lf 105565935485086)) (node (lf 66526963769417) (lf 8855464093750886432854) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941725) (lf 999900281473581064) (lf 1941725) (lf 1941725))) (node (node (lf 86871821664394) (lf 1080989263955099748) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217785703672605851654) (lf 131948912001078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122609909481630) (lf 1130500272620437512) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359031) (lf 7453277316283856453644) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 8412616103305648078876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 868410) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912811049) (lf 1130511269750145062) (lf 6912811049) (lf 6912811049)) (node (lf 3359083) (lf 7969786155846221561878) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 7010510430214329516058) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 116558702215196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 8412724209487914467392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609002) (lf 1130512369932877872) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 42334217707533) (lf 1026915282369413164) (lf 999903583229689918) (lf 42334217707533)) (node (lf 1466419) (lf 1035937872303685672) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 8855464088253328293964) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 954875280517398604) (lf 1220629) (lf 1220629)) (node (lf 6644359235) (lf 900814490588217388) (lf 6644359235) (lf 6644359235)) (node (lf 52233044189259) (lf 16107044954) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 999873890375827464) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 774704900767809564) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 14362001462) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 828747003763834900) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 85771235573788) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 8855473069064303984668) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 7896161336625625464904) (lf 14966972615) (lf 14966972615)) (node (lf 16175177901) (lf 1130514569895690302) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 125353654517814) (lf 1071978769453793374) (lf 7527046286980775231620)) (node (lf 16644571321) (lf 1117009263874179112) (lf 16644571321) (lf 16644571321)) (node (lf 122609976631495) (lf 117661971955796) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 8191047997842755108872) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871553228934) (lf 14228185172) (lf 86871553228934) (lf 86871553228934)) (node (lf 97926090784102505085681668) (lf 116559775957036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 1117018059967381604) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 8781316788803793485836) (lf 3227925) (lf 3227925))) (node (node (lf 794689) (lf 774704903854850076) (lf 794689) (lf 794689)) (node (lf 5973286921) (lf 16107044918) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 1130496975025029142) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 855785094202769428) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 1080949681804935196) (lf 855775194034716710) (lf 13221666949)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8855464086054305038408) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 1130522267282505802) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433759) (lf 9328869434) (lf 8781560015069509140550) (lf 1433759)) (node (lf 4094009373) (lf 1117015860944044072) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 126458065109076) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200232120) (lf 8191120055436793167880) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1269787) (lf 131950724382810) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 1116987273641803820) (lf 125907840311429) (lf 125907840311429)) (node (lf 52232909938767) (lf 137999850315814) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 6494001588452941152268) (lf 3227943) (lf 3227943))) (node (node (lf 15235113123) (lf 7896071240443822080028) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 14227767354) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 1130507970409906202) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 828747003898052630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 126453166161960) (lf 999900284157935664) (lf 900799099506311300)) (node (lf 62126769446953) (lf 6040272936) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400518164) (lf 954875278302806092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363505) (lf 7010393326728413020168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (node (lf 4362592317) (lf 900814488306368556) (lf 4362592317) (lf 4362592317)) (node (lf 123709622509781) (lf 1080981565830152278) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249018049) (lf 7453340364479616499720) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 1080990363735162982) (lf 15944730714125) (lf 15944730714125)) (node (lf 118210990497987) (lf 1080969471201902646) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510338137) (lf 1130512367248523272) (lf 6510338137) (lf 6510338137)) (node (lf 3473723) (lf 909828289194442764) (lf 3473723) (lf 3473723))) (node (node (lf 95668720124038) (lf 109961632350236) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 7896107289032050409536) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121000009) (lf 1130522264866586662) (lf 8121000009) (lf 8121000009)) (node (lf 3244399) (lf 891813891356016662) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 828755800259641370) (lf 1335429)) (node (lf 95668988559498) (lf 1008892084881145884) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 7584194667) (lf 1130522265537675312) (lf 7584194667) (lf 7584194667))) (node (node (lf 81000833945388945089052676) (lf 11543830572) (lf 1071964475802632260) (lf 81000833945388945089052676)) (node (lf 1515699) (lf 954875276826345512) (lf 1515699) (lf 1515699)) (node (lf 103367511432038939215151174) (lf 126457528238156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 828744803935240200) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 112159515033676) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 52232909905947) (lf 8855473106447699329120) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 900805692213231644) (lf 6375858207) (lf 6375858207)) (node (lf 5973286983) (lf 1117015860944044086) (lf 5973286983) (lf 5973286983)) (node (lf 1035953273856082082) (lf 1130494775867523092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 693635711844433940) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 900805696709787676) (lf 8781442903887011250214) (lf 4630585349)) (node (lf 15906218125) (lf 10469851164) (lf 15906218125) (lf 15906218125)) (node (lf 53331750395977) (lf 954873079279550536) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994217999302828) (lf 1130534361105285182) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81605370723245044590002182) (lf 136348502523958) (lf 8781532989073698357310) (lf 81605370723245044590002182)) (node (lf 34638576115755) (lf 1026938369496236072) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116066455) (lf 8412724220483030745172) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 7305658325498614562824) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191810515078) (lf 1008923970718318603) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125907571876035) (lf 94565114265644) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241820701) (lf 136354743648356) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 7231799293808627335180) (lf 3490073) (lf 3490073))) (node (node (lf 3422871587) (lf 900805692213346332) (lf 3422871587) (lf 3422871587)) (node (lf 119310502109321) (lf 105560230330426) (lf 119310502109321) (lf 119310502109321)) (node (lf 65428391780391) (lf 1130511268676403222) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408215) (lf 855765298430066708) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 10469212171) (lf 7453376409769309945894) (lf 319495)) (node (lf 16040468655) (lf 112155286749224) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 131957436039342) (lf 138003608223824) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187857) (lf 126452897726522) (lf 8781650096957661364312) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 1117018059967332392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973401673) (lf 9150666041026793046100) (lf 5973401673) (lf 5973401673)) (node (lf 1007675) (lf 792708306576998408) (lf 1007675) (lf 1007675))) (node (node (lf 85231410240267290920763402) (lf 1138778) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412634141899923931268) (lf 136350985551916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12913148743045081579550) (lf 138002266234954) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260715) (lf 8781397853597086302220) (lf 3260715) (lf 3260715))) (node (node (lf 1417349) (lf 8855301932278463594524) (lf 1417349) (lf 1417349)) (node (lf 113813212455107) (lf 7114276922) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121016421) (lf 137999044706330) (lf 8121016421) (lf 8121016421)) (node (lf 3490145) (lf 828753600967917590) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 131950724382760) (lf 8781505959779352690736) (lf 1138699)) (node (lf 91882494649641645491159056) (lf 900825483422728232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510599237829) (lf 8265105227498765598796) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837104) (lf 630578719991365640) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 918844284475113544) (lf 1812111379) (lf 1812111379)) (node (lf 141300197744825) (lf 11543167020) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904298930391) (lf 136353804124246) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162371) (lf 7305793433487435923464) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 15436177510) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 1117002666804314166) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212121) (lf 1130525561388253192) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277119) (lf 1071933684510752780) (lf 3277119) (lf 3277119))) (node (node (lf 1035923583015338118) (lf 918820093004709916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 8265060184905422045248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098281) (lf 138001058709546) (lf 8121098281) (lf 8121098281)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 7453367393773962166294) (lf 548869)) (node (lf 1400875) (lf 954848888949997596) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030211084331) (lf 138000118448170) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1155211) (lf 94567328596012) (lf 8191327243009885143088) (lf 1155211)) (node (lf 132503030833297) (lf 1035933474257109032) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217428) (lf 8412724216084984234060) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974899) (lf 6493920521460625080328) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1008916277022687304) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922736) (lf 7379562415175108132908) (lf 140750441922736) (lf 140750441922736)) (node (lf 136904298930377) (lf 1080989262411497562) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 891787498379329544) (lf 3252619) (lf 3252619))) (node (node (lf 120956816359564) (lf 1117024658043895920) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466154191170060422) (lf 1117004865827602486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140752589668568) (lf 1130494775330652172) (lf 140752589668568) (lf 140752589668568)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3539325) (lf 999900282681540634) (lf 1597575)) (node (lf 59926403964941) (lf 1008892085552283676) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 136352327729216) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 138001998348358) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552868493) (lf 112159514787894) (lf 111063023091786) (lf 112711552868493)) (node (lf 34638307680295) (lf 1117004865827602472) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 131955086458956) (lf 119311441748119) (lf 119311441748119)) (node (lf 991349) (lf 7969669054559328321544) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 116557561413716) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 112161729380396) (lf 15235375299) (lf 15235375299)) (node (lf 104576584825608357357895706) (lf 131956428636256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 7010429357724455305228) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 85769020833820) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 15301640246) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676963) (lf 1130512368053829652) (lf 15906676963) (lf 15906676963)) (node (lf 3211601) (lf 747678907372978196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 85770967400476) (lf 101166210482214) (lf 10000343173)) (node (lf 4228259887) (lf 94561892663336) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 117661166649416) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856897071) (lf 1130534361507938372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695889) (lf 105562444922938) (lf 999903577189777470) (lf 1695889)) (node (lf 94905178124558541550665754) (lf 131948912263208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 123159530176596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956299961) (lf 8781397851398063046664) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 729111) (lf 1117010364392734806) (lf 729111) (lf 729111)) (node (lf 125907840344261) (lf 1026915280154820652) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 136354877866086) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 6493947545257412608012) (lf 3293467) (lf 3293467))) (node (node (lf 1400995) (lf 900805692213379100) (lf 1400995) (lf 1400995)) (node (lf 118760746287240) (lf 109957203165242) (lf 118760746287240) (lf 118760746287240)) (node (lf 135805726941383) (lf 1130525562327777302) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 891794095449096212) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 105562444922920) (lf 909828291207708714) (lf 1630343)) (node (lf 16040452263) (lf 125351036895272) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 9150666034429723279432) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 5460866824533992112136) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 139273) (lf 1138746) (lf 139273) (lf 139273)) (node (lf 12886466734) (lf 15435874344) (lf 12886466734) (lf 12886466734)) (node (lf 66526426865737) (lf 8855446079352376918102) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 891813890416492552) (lf 2056413) (lf 2056413))) (node (node (lf 711654513434574986) (lf 15033524320) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687899719) (lf 125351036928054) (lf 56630687899719) (lf 56630687899719)) (node (lf 123160269340830) (lf 1130488177992351752) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244337) (lf 765688907835981836) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 7896107269240841109532) (lf 1368103) (lf 1368103)) (node (lf 112163810721930) (lf 126450951569466) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584145449) (lf 1130500274633703462) (lf 7584145449) (lf 7584145449)) (node (lf 3506533) (lf 8781415873493153955862) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 8191327228716233981974) (lf 286739)) (node (lf 90067113590792198824411146) (lf 954848890023739420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 117660629778496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076604459) (lf 855780694075883568) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 94564040146951) (lf 909831590682116158) (lf 1155085)) (node (lf 1080961229026328720) (lf 954873077803057192) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 123158993305676) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 7453151213295266594824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1080973870792310856) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 7822320301741961707564) (lf 5033730115) (lf 5033730115)) (node (lf 1117012018962530504) (lf 15435874394) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3514795) (lf 909801896888844296) (lf 3514795) (lf 3514795))) (node (node (lf 516127) (lf 16644104312) (lf 516127) (lf 516127)) (node (lf 44535120453701) (lf 14227767350) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181475939) (lf 1130512367516958732) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 8191029990041315360788) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 774704907143184412) (lf 7010528451209908797478) (lf 1335443)) (node (lf 97318390292621) (lf 8855464061865049227292) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 918844282260521032) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 138004682702958) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 9060433974) (lf 130854232637520) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 1026937269984591912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 8412679184486756958292) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 7305604282303086018568) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 1080980467862077524) (lf 3691241495) (lf 3691241495)) (node (lf 55530505183301) (lf 954857686116761644) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241869909) (lf 9150621013826612281444) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 666609716033650700) (lf 3260687) (lf 3260687))) (node (node (lf 794653) (lf 774704901707366428) (lf 794653) (lf 794653)) (node (lf 5973352521) (lf 131948912394294) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7453250299084138692628) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155205) (lf 85769020735495) (lf 7231979452087373643814) (lf 1155205)) (node (lf 7449468971) (lf 963864884028997672) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461164236816) (lf 123158724870216) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503521126143398363182) (lf 1130525565549002822) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 116557561364538) (lf 891820483728162884) (lf 1302663)) (node (lf 4094124061) (lf 1035951066443415592) (lf 4094124061) (lf 4094124061)) (node (lf 48934106603593) (lf 9150611997831264501844) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477880) (lf 7305676339897124077576) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5972860937) (lf 125353654517850) (lf 5972860937) (lf 5972860937)) (node (lf 125907571875973) (lf 8855473077860397006892) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 136355548954736) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7305604284502109274124) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 1116978477548388380) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 13690830906) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846534) (lf 1130496975293464602) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162463) (lf 8781650059574266019860) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605864921497911300) (lf 9328869416) (lf 855785096081817648) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 136347495350312) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 8265096220299510841420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 6272523563778688778248) (lf 7583965233) (lf 7583965233))) (node (node (lf 663569) (lf 1080969473014235200) (lf 663569) (lf 663569)) (node (lf 12819218590) (lf 1117024657037197352) (lf 12819218590) (lf 12819218590)) (node (lf 6510288969) (lf 125358687682646) (lf 6510288969) (lf 6510288969)) (node (lf 140754267504860) (lf 1071957875511640072) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1286173) (lf 1080989264223535204) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 136347495383094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 8781442889593360089100) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 8486403079600620503068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 16107044922) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121098341) (lf 1130512369261789222) (lf 8121098341) (lf 8121098341)) (node (lf 3441003) (lf 8191147084731138834454) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7305658335394219212826) (lf 1106053)) (node (lf 783720904639398026) (lf 8265105201110486532124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097415308) (lf 8855446067257749012544) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 109412288176133265261412394) (lf 1130514568956166192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42333143932933) (lf 94567328989228) (lf 1071961177267748926) (lf 42333143932933)) (node (lf 3959873587) (lf 1080973869248479272) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 9150611993433217990732) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 6124994647185017716744) (lf 2023603) (lf 2023603))) (node (node (lf 5704491029) (lf 112159514902604) (lf 5704491029) (lf 5704491029)) (node (lf 13356277955) (lf 9150485875051465343020) (lf 13356277955) (lf 13356277955)) (node (lf 52233044189211) (lf 16643981402) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 8191327221019652587528) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 85765531172892) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 126450683035702) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7010456383720266088468) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 864776894657298439) (lf 7010555472807673069606) (lf 1089541)) (node (lf 11879686285) (lf 9150620974244193681436) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 954873078205808712) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 138001460625470) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 126453166161974) (lf 7305793463174249873470) (lf 253969)) (node (lf 34638710399019) (lf 14227767336) (lf 34638710399019) (lf 34638710399019)) (node (lf 118211661586583) (lf 1008922871206723668) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 6272640657369000624136) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191810515078) (lf 14228217940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681079912863791333380) (lf 963864884297777196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 15301689444) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 5682272791614206427148) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207314882576) (lf 9150359765465805717532) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 119310502125765) (lf 16643981366) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808365639) (lf 792716006044074006) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490133) (lf 101165002522644) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1613957) (lf 1116978478555529244) (lf 7969849215037097885734) (lf 1613957)) (node (lf 11879702699) (lf 11543085096) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 9150611991234194735176) (lf 5704933443) (lf 5704933443)) (node (lf 131957436235982) (lf 1130525565817438282) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695903) (lf 123151745236999) (lf 972886377069412422) (lf 1695903)) (node (lf 1564735) (lf 15033172008) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 1080980466318524500) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 8781415865796572561416) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442067) (lf 136348502523994) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377182341) (lf 11543593004) (lf 125908377182341) (lf 125908377182341)) (node (lf 105784551419033653416149022) (lf 138000118751274) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 828753600296828940) (lf 3260711) (lf 3260711))) (node (node (lf 1417379) (lf 864776896402423836) (lf 1417379) (lf 1417379)) (node (lf 99740291179273090748661770) (lf 14362001466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 1130511268944838682) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 7010456384819777716246) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960357789828) (lf 9329000488) (lf 1071957878195994672) (lf 109960357789828)) (node (lf 91880723694654925561987088) (lf 7114014760) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 8855392030659290234956) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663541484) (lf 7231754255613330292744) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11879456905) (lf 12885426187) (lf 11879456905) (lf 11879456905)) (node (lf 4362592305) (lf 1026915279751790636) (lf 4362592305) (lf 4362592305)) (node (lf 119311441764553) (lf 14362165334) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248952545) (lf 855758701360300040) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946329101) (lf 1117019160754192486) (lf 1946329101) (lf 1946329101)) (node (lf 127007083520195) (lf 12885426230) (lf 127007083520195) (lf 127007083520195)) (node (lf 6510338129) (lf 1130514566271811592) (lf 6510338129) (lf 6510338129)) (node (lf 3506491) (lf 101164465651724) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583015338118) (lf 7822338307344378200092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 8412616123096857378880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8120999977) (lf 1130525563401519142) (lf 8120999977) (lf 8120999977)) (node (lf 3285391) (lf 101165136740374) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 855785094605422618) (lf 1597573)) (node (lf 1417261) (lf 85769021243420) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1080969471202246720) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 1130525564072607792) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 11543863340) (lf 108863999836230) (lf 81000834017446539126980612)) (node (lf 12416606357) (lf 1008918473160097832) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038939215151126) (lf 1080976068272013388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 7010438362724686807048) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1080976070084001868) (lf 14295408787) (lf 14295408787)) (node (lf 13624729795) (lf 8412634126500250615852) (lf 13624729795) (lf 13624729795)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 918820090991149084) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 15033172022) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1130496974890811412) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 7969687075554907602964) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 918820095219302428) (lf 855785095410728998) (lf 1409392645)) (node (lf 1062946280693907596) (lf 9150666010240467468316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 9150539933640156676168) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1130512371275055172) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 136348770959414) (lf 7969885257028256448574) (lf 1187979)) (node (lf 34638576115739) (lf 117654858416168) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571270) (lf 8486511196778003169364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 7453232278088559411208) (lf 16577781975) (lf 16577781975))) (node (node (lf 188437) (lf 1008923973604081750) (lf 188437) (lf 188437)) (node (lf 117111747289283) (lf 11543461932) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241755165) (lf 1080990361923174502) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 7453160222693544607756) (lf 3522841) (lf 3522841))) (node (node (lf 6644097059) (lf 918820090991263772) (lf 6644097059) (lf 6644097059)) (node (lf 118760746303684) (lf 1080969471201902650) (lf 118760746303684) (lf 118760746303684)) (node (lf 61029808136231) (lf 1130512368188047382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7969849205141493235732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 10470121500) (lf 8781559997477323096102) (lf 581639)) (node (lf 11745452199) (lf 116553870131240) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 126457259802696) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317645164718) (lf 138004682096720) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 9329000506) (lf 1140957193) (lf 1140957193)) (node (lf 11732417495893935505438) (lf 15301640232) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120901719) (lf 131955623329876) (lf 8120901719) (lf 8120901719)) (node (lf 892989) (lf 7969786148149640167432) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 123154631311456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 109955995090998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162959) (lf 138003608412254) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 828755799320117260) (lf 3309867) (lf 3309867))) (node (node (lf 1876141) (lf 9150449837458353291292) (lf 1876141) (lf 1876141)) (node (lf 113263389532354) (lf 131948912263226) (lf 113263389532354) (lf 113263389532354)) (node (lf 6913040457) (lf 1130522264061280282) (lf 6913040457) (lf 6913040457)) (node (lf 3514795) (lf 7010510428015306260502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 136348770959400) (lf 7969885249331675054128) (lf 106507)) (node (lf 132503030849709) (lf 918839882200645672) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237781) (lf 117661435084876) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541424) (lf 8190984947447971807240) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1812127763) (lf 954873077803057163) (lf 1812127763) (lf 1812127763)) (node (lf 141300197695665) (lf 864785690750566444) (lf 141300197695665) (lf 141300197695665)) (node (lf 136903762043081) (lf 1035951066443415642) (lf 136903762043081) (lf 136903762043081)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 131950724382826) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 13422362678) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564942040) (lf 1130534357481406472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309887) (lf 8191327223218675843084) (lf 3309887) (lf 3309887))) (node (node (lf 26940786663433) (lf 8855355975473992138780) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 8412634137495366893632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7583899689) (lf 1130507971483648042) (lf 7583899689) (lf 7583899689)) (node (lf 3359091) (lf 7305766419586253045782) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 882787995705966614) (lf 155659)) (node (lf 58827831877675) (lf 8265096193911231774748) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 9150539929242110165056) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930564976683) (lf 1130522265135022122) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1269899) (lf 900814492534374444) (lf 8781623053369664536624) (lf 1269899)) (node (lf 132504104607889) (lf 1116998268757737512) (lf 132504104607889) (lf 132504104607889)) (node (lf 972894631594852500) (lf 1008918473831350348) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007715) (lf 828743704423596040) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 1026930672914726923) (lf 10403111059) (lf 10403111059)) (node (lf 140750441873584) (lf 9150449846254446313516) (lf 140750441873584) (lf 140750441873584)) (node (lf 9150593986187843240136) (lf 15301640282) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260675) (lf 7969885227341442498568) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1117024658312331376) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093574) (lf 13690830902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140752589652184) (lf 1130496974353940492) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195205) (lf 7010438369321756573716) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3383707) (lf 8191210137324945391642) (lf 1204363)) (node (lf 11068532865974057410602) (lf 8855446047466539712540) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6375989319) (lf 7822338331533634011208) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 138002266783818) (lf 7584194605) (lf 7584194605))) (node (node (lf 112710479093893) (lf 116557292929078) (lf 972888582535184458) (lf 112710479093893)) (node (lf 34638307581975) (lf 13690830888) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 136353133035596) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 8191029983444245594120) (lf 958565) (lf 958565))) (node (node (lf 954848892909928580) (lf 1008922874092453972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 7896161321232462676012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 104576584816600607743361050) (lf 136354475212896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1080949679992406044) (lf 14966841503) (lf 14966841503)) (node (lf 5973286981) (lf 126450951569462) (lf 5973286981) (lf 5973286981)) (node (lf 15369789637) (lf 1130514567077117972) (lf 15369789637) (lf 15369789637)) (node (lf 3244369) (lf 7969741118750436147220) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122437) (lf 85771235835932) (lf 972878685722574886) (lf 1122437)) (node (lf 7449485359) (lf 864785690750451752) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 1117002666804461640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 61030076833871) (lf 1130514570432561222) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 109960491499578) (lf 1071961172301447230) (lf 1302667)) (node (lf 94905178115550791936065562) (lf 136347495645224) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 8486529211176512684116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 6494019600652427411464) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972877321) (lf 14362402902) (lf 5972877321) (lf 5972877321)) (node (lf 112713432342661) (lf 8855464070661142249516) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832803997) (lf 1117024657037197418) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 918820090991296540) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1035937872303685690) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 1130534358420930582) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 909808493958610964) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 109960491499560) (lf 101166478917674) (lf 1122313)) (node (lf 16040583343) (lf 126450682740776) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 131954818023496) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211025) (lf 5534653800828964536328) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473609) (lf 900825483422728203) (lf 3288473609) (lf 3288473609)) (node (lf 12886466718) (lf 131948912394280) (lf 12886466718) (lf 12886466718)) (node (lf 5973385289) (lf 9150593984532266614870) (lf 5973385289) (lf 5973385289)) (node (lf 2105581) (lf 101164197216264) (lf 2105581) (lf 2105581))) (node (node (lf 86871888846986) (lf 1035953267949748324) (lf 86871888846986) (lf 86871888846986)) (node (lf 56630687883331) (lf 126450682773558) (lf 56630687883331) (lf 56630687883331)) (node (lf 123160269275294) (lf 1130494775062216712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 7231916387398939181068) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 900805693421453340) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263322349706) (lf 1080990361923141690) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121016393) (lf 138001058676774) (lf 8121016393) (lf 8121016393)) (node (lf 3228009) (lf 7010555464011580047382) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 6272640667264605274138) (lf 548883)) (node (lf 90068884478223274941366282) (lf 8855392004271011168284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 1008911876090445888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 58830516477995) (lf 1130507971886301232) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740152582149) (lf 94567328858156) (lf 104465953325118) (lf 24740152582149)) (node (lf 1080969475564880016) (lf 1008916274136809512) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775721031) (lf 8486529206778466173004) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 666607517010395144) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1080973871060746312) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 8412616112101741101100) (lf 5033746499) (lf 5033746499)) (node (lf 1117015867454570696) (lf 131948912394330) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3547567) (lf 8191264170624869285896) (lf 3547567) (lf 3547567))) (node (node (lf 778271) (lf 16643981323) (lf 778271) (lf 778271)) (node (lf 48933166964805) (lf 117653784674358) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 6125012668180596998164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 85770967105564) (lf 7453250308979743342630) (lf 1597587)) (node (lf 11611234445) (lf 125354795368476) (lf 11611234445) (lf 11611234445)) (node (lf 14966972619) (lf 9150503904843137646664) (lf 14966972619) (lf 14966972619)) (node (lf 16175177957) (lf 1130511271360757822) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 9328869430) (lf 999917876880851032) (lf 7527046280383705464964)) (node (lf 11437512780695877238806) (lf 1035944469373550632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 8855401042256591503444) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 7453178234893030866952) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 1080980468130512980) (lf 5838921751) (lf 5838921751)) (node (lf 55531042054213) (lf 8855392013067104190508) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869901) (lf 126459138850916) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455))) (node (node (lf 6510092317) (lf 7084324429206577840156) (lf 6510092317) (lf 6510092317)) (node (lf 48933703852041) (lf 868406) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 1130488178931875862) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 7010555462912068419604) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 85771235967004) (lf 7305766428382346068006) (lf 13221601413)) (node (lf 4228243495) (lf 1008900880973791272) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 1130534361642156102) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 117657073008698) (lf 7969885260326791331908) (lf 1433735)) (node (lf 4362575917) (lf 123152416636968) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882133) (lf 125358553464916) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 7453250292487068925960) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 729097) (lf 126450683035659) (lf 729097) (lf 729097)) (node (lf 125908377247941) (lf 126455380754476) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690034775) (lf 137998776573974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7453178237092054122508) (lf 3162407) (lf 3162407))) (node (node (lf 15235080355) (lf 10469457948) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1008922871206674490) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846502) (lf 1130500273828397082) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244383) (lf 6125012669280108625942) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79174032212100) (lf 125353654517800) (lf 101166881570864) (lf 79174032212100)) (node (lf 62125695672361) (lf 442408) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 8412670172889455689804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510795824) (lf 6493884492663606050824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 1116998270033264704) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 16107044904) (lf 1581121) (lf 1581121)) (node (lf 8120967257) (lf 8855473100950141190230) (lf 8120967257) (lf 8120967257)) (node (lf 17249018097) (lf 7231979435594699227144) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378261) (lf 1117018061242564708) (lf 1946378261) (lf 1946378261)) (node (lf 98531217821735768226848774) (lf 475190) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690051153) (lf 1130507969201946632) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522871) (lf 855785093665898508) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952419553286) (lf 8855337961075482624028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 16643981370) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584129097) (lf 1130514568285077542) (lf 7584129097) (lf 7584129097)) (node (lf 3457387) (lf 855785094336987158) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7453232287984164061210) (lf 1138821)) (node (lf 95669055742090) (lf 9150548916650155622428) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 138000521101360) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 42334217805837) (lf 1080958477897957420) (lf 909834889216999492) (lf 42334217805837)) (node (lf 1466531) (lf 1117002666804314152) (lf 1466531) (lf 1466531)) (node (lf 65427317907527) (lf 125358016593996) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056419) (lf 6272568599774962565128) (lf 2056419) (lf 2056419))) (node (node (lf 10182981046450943836164) (lf 1008918476045942860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 109962706092076) (lf 13624713411) (lf 13624713411)) (node (lf 51133398212635) (lf 8855464099248444571744) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 8781650052977196253192) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 85765799608348) (lf 4228112407) (lf 4228112407)) (node (lf 5436416071) (lf 7114276918) (lf 5436416071) (lf 5436416071)) (node (lf 15504007363) (lf 1130485979774369812) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7305604288900155785236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 864776899690758172) (lf 7969786164642314584102) (lf 872488965)) (node (lf 15906250925) (lf 126454307012636) (lf 15906250925) (lf 15906250925)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 1130522266477199422) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 9329000502) (lf 882809985938522174) (lf 385055)) (node (lf 34638710399003) (lf 117653784674344) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068487) (lf 1117009263874228308) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 828753600028393480) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657878806662) (lf 117656804606038) (lf 117657878806662) (lf 117657878806662)) (node (lf 112713432342723) (lf 8265105209906579554348) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321693) (lf 9150666049822886068324) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 828744804203675660) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 900825483422728250) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808365607) (lf 1130500273559961622) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 7231979442191768993812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 8191210143922015158310) (lf 73735)) (node (lf 11879702695) (lf 3892756520) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 125357748158536) (lf 6107619411) (lf 6107619411)) (node (lf 131957436235950) (lf 1130534361910591562) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695919) (lf 123154631229498) (lf 1071965570347958342) (lf 1695919)) (node (lf 35738356244535) (lf 1035953265466703912) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288983) (lf 1117009263874359380) (lf 6510288983) (lf 6510288983)) (node (lf 1007723) (lf 828759097586614280) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 136348770959450) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172896167502018) (lf 9150666019036560490540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12913153249393756454942) (lf 138000521404464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 7010510422517748121612) (lf 3309863) (lf 3309863))) (node (node (lf 15369347235) (lf 8412580074508629049372) (lf 15369347235) (lf 15369347235)) (node (lf 99740291233317385855918090) (lf 123151745499194) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 1130512368456482842) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 8191048005539336503318) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576454) (lf 131948911853575) (lf 855780691592855600) (lf 109960827576454)) (node (lf 91882494582086001678942224) (lf 136347495383080) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 9150539935839179931724) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837104) (lf 7305541231908302716936) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96766755176584) (lf 12886040640) (lf 96766755176584) (lf 96766755176584)) (node (lf 1441187619047702576) (lf 1080958476085542956) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762043093) (lf 9150666042126304673878) (lf 136903762043093) (lf 136903762043093)) (node (lf 17248952513) (lf 7969849198544423469064) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663780156267462668) (lf 15436144742) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 918844280247222326) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510288977) (lf 137997836746760) (lf 6510288977) (lf 6510288977)) (node (lf 3522875) (lf 972878683977744396) (lf 3522875) (lf 3522875))) (node (node (lf 126455045701766) (lf 8265060165114212745244) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344237589254090412032012) (lf 8855337980866691924032) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6778593321) (lf 1130534359494672422) (lf 6778593321) (lf 6778593321)) (node (lf 3309935) (lf 972878684648833046) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 909828290133966874) (lf 1138823)) (node (lf 33538393350187) (lf 1116978477548650524) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 12885770304) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 1130534360165761072) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017453136398098442) (lf 3892756487) (lf 972886383511928902) (lf 81000834017453136398098442)) (node (lf 1466517) (lf 1026932871938015272) (lf 1466517) (lf 1466517)) (node (lf 103367511405016791359471638) (lf 1117004865827848268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 14161600707) (lf 918828889097732140) (lf 14161600707) (lf 14161600707)) (node (lf 50033349713947) (lf 126458870415456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 954848888546983964) (lf 12819095707) (lf 12819095707)) (node (lf 4899528713) (lf 1035953265466703926) (lf 4899528713) (lf 4899528713)) (node (lf 6778806341) (lf 792714906532446228) (lf 6778806341) (lf 6778806341)) (node (lf 3440973) (lf 6494001592850987663380) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 954848891969896476) (lf 882806693175001126) (lf 4630618117)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 116561655005256) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 1130514570298343492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 1105974) (lf 8191246185913173721150) (lf 1187975)) (node (lf 34638576050203) (lf 1080981565829988392) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 1008922871877861460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136356019618006) (lf 747672310303211528) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1543675913) (lf 1035945571099918422) (lf 1543675913) (lf 1543675913)) (node (lf 125907840311491) (lf 1008900881645305900) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305045) (lf 15435907174) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 675616915288408076) (lf 3195163) (lf 3195163))) (node (node (lf 3422904355) (lf 1116978477548355612) (lf 3422904355) (lf 3422904355)) (node (lf 972888033719779464) (lf 1116998268757737530) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143526599) (lf 1130514567211335702) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 8191210134026410508308) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 94567328481320) (lf 1071947978161913894) (lf 1122439)) (node (lf 12819226795) (lf 117653515976744) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1080973869248757832) (lf 14430134467) (lf 14430134467)) (node (lf 131407076245678) (lf 1130525566756962392) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139277) (lf 131950724382778) (lf 139277) (lf 139277)) (node (lf 11732417495893667069982) (lf 126450951569448) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287332425) (lf 136353669906516) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020074998952721350716) (lf 8191147077034557440008) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85232590957989897477251082) (lf 1080987065200279648) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670172895966150788) (lf 112155286782006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025162911) (lf 1130480481410842632) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391789) (lf 7231889365801174908940) (lf 3391789) (lf 3391789))) (node (node (lf 15369347205) (lf 105563585773596) (lf 15369347205) (lf 15369347205)) (node (lf 927853687049044106) (lf 737338) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 6913040425) (lf 1130525562596212762) (lf 6913040425) (lf 6913040425)) (node (lf 3375461) (lf 7969741119849947774998) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 1105960) (lf 8191246178216592326704) (lf 221195)) (node (lf 132504104607919) (lf 963875879145439272) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 1008918473160212556) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753663525040) (lf 5534689829625983565832) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10134659219) (lf 963880277192015879) (lf 10134659219) (lf 10134659219)) (node (lf 106115624272048) (lf 94564040261676) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622493385) (lf 123152416637018) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 882780299124572168) (lf 3195139) (lf 3195139))) (node (node (lf 120956816408724) (lf 136348770959466) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023109831) (lf 954875276826345526) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958095064) (lf 1130484879725854732) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935))) (node (node (lf 3288670247) (lf 9150503880653881835548) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849541) (lf 8486421113790339317824) (lf 121509793849541) (lf 121509793849541)) (node (lf 8120770601) (lf 1130511270018580522) (lf 8120770601) (lf 8120770601)) (node (lf 3391859) (lf 855766397941694486) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p38578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c72914cb3b04ed489e6e48dd90b7a45046eb50fb81de37c23fec68d0dbe43ec3fe52259c92486472d52239b1a48646c952218c7e344290fc04d0155487640b8758a3a7474c3a9521b80b647d290cc43323c9485e0c481710176026c90ac727102a1c6a909c04f015d484604280430155483e0308071241b1b9402180450305482e21284291c8d48263ca870b81761c2c39847098e9e1d5c37e87090e261e4c8e652078e0a481639580ba97cf471c12391c91b9a38047028d69085219ac6858be702b2480e05d87270e561bf438287130f1e47368e6806ca40302ec1b5872b23ff201c3c751fd845e085a8fdc05b00ba37b28fcc081048e47e420f866b1a7a342c5f3820704ee1d8c37e87270e9e02ec8fa81591b9147e66f88e4923ea10a43ab87090f260dac1b7830f091a3944217856aa3ef06dc10d51f5837207b28f9ce1323e316f41878370a3df1b8418382e4a3db0c3c24c8370a3d70b9c12f91e9805a086a8f3c25f0435479625c856aa3c7109421491e19c2a450470951dfa28239328eecdd7228237628e7d1cf017547468e891db883e35da8ecc04500dd475e0319182a3ab1cd48e9c8070e55474612391c71aee02ec33591cf8e5e09e43b3c7090ecd4736002836aa39718346df51c980fe02046e651c781de039c6bb47438fea1d0a8e2c20714f146b617c82e4a33b12f409a4b358486016c8e24701a35a461c380821d045e08d40268e0b1c3e02041208b35019a061c0d381a31cc6371c8c8805901d646146fb919d238b465c17782e4a33b07f40378d7c966b46740678b35238a35f259ad19d019e2cd28e2d1ad009a470e8c3806ea33b46b40269187233a44746be51ad8e0246fc8d681a31b8e050c09e91c2a35b1c048df82592359470e6d68d7d00a2450a8d6d1ad05d1470640b873ea37f1b8c11e91bd8112097c8ddc1c5043546e640a878aa36f106c02e819501761c9c39586fd0e0a1e8c3c784450a9e0da28dac0bb23671cfc716c8170e511c063808e2c95ff02ec57f8748a363021c0b35195a32a05c40428d94a35f1b8417282ed04b20c1a8d5c0c10511467617681a30286371a8c5c19f05cd2cd60a481431b5a371c446c0ff02651d5639b87f50ea91c0638091491c160b948c3918d05f2387c1108d95054201346d6806f029235f2380c701231a0bb452a80c311191c068d58700911b098c12c8df72316387a380c88f111a46748a48e0b0d321a3c06081a70346067c7318dc71bc203f43808e572282393c2638499166946ae34c868f034e068c0cf8e631b8e378428e8e57228246ac72751ad85f238b28d5c4c709322ce2896c08b225946a63848756a34f010c03751a58eae02ec384872ea347021c0b591a1803200b40f1519f877646028cec1870312062c6f08dc72333021c8cc519b837207aa8ccc10702d5465e13a8b3b81761d8c57fc8150e4d1c066f09195232201fc28e8b3b15fe08240ae873f0e021ca405d80ed1cb946560b6816f02e236b46ca9193809602aa8c8c4270846463e72791411cad463606680cf05d9462e0fe8d7d2313011c03751878182030c176518580c6098c8c1c1c303e5460602f8074a2ff018c131917d838607d28bdc6e50d320d2424142e7810e05aa172c2e701a60b928bcc2670cbe45de06a82e8a2eb0d0c3b7c54509051c3e387876e839f13dc36741cd839a073c35151738a061b2a361c46d0f6a1b0c386c70d102145c60518414a2bf457c3b846b38d660d9424d516f8dde1b2a3c0c1c700651c463888780a2db11642a3916b824612128b4c7810ed7209c3b551678d4a1b0a8b2c12f05592006400868c8f63203c3d85163821a1a8a39dc70d0e751f2e03584db1d491dd63e587dd0ee945863d687c3904e1f0a8afc827101145762a181808f73209c3dc515b850e09fc06c51598d6e135c8abc12f0939455634b9100a2a7097410a51518a8a18d41a7840aa29f140437886ca8fb315e4406880f0fb145362d586eb0905452e00c802f06b1452604481c5228f097c10a5145897212cc088514380be03d403743df863a0f7a8a0c08b085a0c741f34c6f953631dc2fa8c6ea27b44f478883971e0d44fe37886d2a27b0eb41cd8f04a27709dc89cc74f102a1d8a89bc0c1018a159a89ac06507061af41c051338f221fd439b51318196034401947e18dbe1f84407881e838f071c0e486a2a25f01942168380a25b10bc1f3512b80ca1b2c35c86bb071144a633a867f04b6449e21b80d8a24b150420851238d221a7426051218de61b4a88fc4190891447602f806ea2370eec03847cd902a1f3288cc0ff024d445e2a08414a22b1414369511380be03d40395111888a443e3c5910d902a1e8a262c25b0cb90f7e045842d07bd12fe2628693097d442e37086e50b0d15966ba851d1af515862b280d50ac1442622f8461220d1e0e36f82f7103620743c1510783c2076401951058d6213bc36151038d3244062a486eca1ff148487ec6df0f8643ee4138818a1f31b6430f83cd0c2943de36c852f0c5a43d611390f38dbe1d843fd8820a1e318e4877c5410dd943b636c852f079a149a875c6a50d5e137436150e98d3a1a4c2e985cd04ca07ca873c6a50d621b0a872c45b08ba00ca321c62115cd190632086430175438e36d829505ae0b2416150e1839609740fd50df8a561b642a784570a41437621e84411915) (ReplayFast.packedGroup 6 0x96492752a38ee22eea716c013017638b437f475d8fa61d72950cdf9253f02248dd529d84b6197a94bd2971bc14a6e0e29288a53301840d284ab02694a5e15f8e0a8f13201c3c452958efe1e52116c085045a085a90ad21501754a4e39480baa3670afc05d91b302b5443605d844b221a1c9a948c25b0ce94a3e6fc82bf1c1d4a36044884ca51703cc1445289811249ea943c2bf04194a1603191c2a50702041065281a4ea02ea93fc65124fb1b84371867482cf021c372825705120304079816705ce04040c24c1d84da09bc60e527b84aa086a93cc2e7020246640a192778292365a937c7ab0efe1c9290fc75d0fa61c8a6ccc0f3046a0a224c0c98124de36626e1c08501e608d490f4981822605246b2805f1302011c91d923714751c2e38587aa9303017c3728183241a48ea426c1cb04ba086a2a9c6e50dc2213416a877124c626042a983051b8636640bf8a3b246e03cc0a491891ac9370e4268553175e46646e192790182365c04386e10ee2498c16a83050dca49ec0b48185233201344c09276a4f703048cc8d97010e00640b18a3b02ea360411a80aaa4f346646e18d97010e1b843b8926305aa0c144c086e502ce0b9c0c2801901e649de0379276a4e3095c0f952558dbe202c40e881a9b870a9c92a86e10ee2498c16a83051302470a57fc019008606140b44553909a2fac4c08aeb24de021c8cc9257020205a4173816d030e0684934855302861b843b8926305aa0c145d782a72386359a2a9d2711b8636046e28d6300fa037c02b806b0aa633d463184f91a4215d46e045538ee22ebc16c8d110a9e154c57f81b4a4eb1fd43965271828a053c6b14dc39b86050c6bc526f85423742934c0c1019a4762933c6e50dc2160a361c6a508a613a429686c28e1b1c343da51c384ae460a426c84d175d1bf637e8de48f8b20743e2484da4e2307c4c0898324ce49d48e1884d24de49aa426d19905f2067c8c5918705da0064133806f24d204b40a1884d1ad549a693492778292358a8e1cdd31b3205246b28047238549d608992751ba6461c934814323b2359293ac101247e05a4173926b023e030403781431add499e34d92671c4549c65d782ef05ca388c93581291ba61a3c34c82b324e215340978cf5098213ec939c1b31a4149c60438e39034205ac080926f827a368a406c80f101949b639780baa4d7374c8cc8db8a4d349a40d19199026603fc6cc52699b5e48fc6cb47af903a1eba933c2a3247e3742932c21b1bf91dc6177877117d5498e5dd8771975e0b5c60f471185ee1c443b852618dc21b8c33d525f9c66109471d525b810e496a92ec1c50431496e10c8217005a034c1735199833a466292bc087020205e40b452519b9a18346ec45658aca35928f7c6e10dc610dc91a4b35966a09ac8f74b35966a1bf492882a124ad496621384232471495e13392530dca05fc92b8063230e0bb40f980c7003602ac91b89b6a4af36c492ac13d1b35494e0d182eca4a31bf4133924f833e0bb2925c0f1242148fe080918aa46f48dc6bf816f1b0548de0ba81711b312cd659a923704ce09ac023805f0dc21b8c03780c5246b19fc32d4b35a4962cd48e3c061034604ca59ad1492496462c8e49237238e48fc91a8b3503fa49366b1813d054235828e7c6570cbe198420b91cea46b48d46b44b3584ce090c02d8b35082e197c32d85ad0cc244ec8fa524b8d361a6492581a3033e0a84088524ba46e492613382eca47f48dc133818705d948de8ed9237247e061c17381010032021c0b3805f0dca48ec0c25245831636fa91fc05f030e470c00c8133248948de5aa91db030e1c048a49243247e49140439237248f035c1765245831606246d7523fa3b6061c8cc8189247e3592921c1870312062c6e691991b6548de3069237247f07f452a5237830e358c6ba819107ce359401782e6a3b709ac426c84d008e21348e1c05f2385213638086fd109a48dc8ed87010dfa213491b80eb247e35a404081ff238948fe044825f042e08bc8df523781d607f491b808904be086c0168031231648fc8f5807f028636ba91fc417083e10941f38e50a46f48fc91b841f084a10a491781431b7d490670191411c0148fe0409234a46f07f407591c5246b050c6d951c5966a471457551eb8112097c10b821d166943ee403875294eb36cc6ce813f1ad121360d1918705da032406b825f00c22134099801901fe01bc6ce81491ad126964038716909b21348cc80610266006407f806f1b3205246b2484da332018437281330272006401780ff00de0f9c0bf884d1ac2369c0fe860d14ea2b0c0ab89a4909b05bc0a4814b1aea35e430684ab0aca2872382cd75228235ca37ec701048e461487d91eb0e0a01840d182e505da0bbc06480d704be378c09991991b92062491b86e5005e03fc1f38d9b02fe37bc0b7860d109a287405d851d0e4e37d437e85670e9215b40da4705a30a47ac87d8db103161c128f5c07b00fe02046e48de3033e47aa382d1851b6201643809237048e02ec39587050f1e016491b8143027a05146b38d9b1be6017c022807507720eec88e8ded1bd60304062830b246a16bc1b8523d8c1a37ba91dc0f100dd48e66f791411bd948de20f8df0a3ab016405d91d5026148d624684990ad637d2919c8270ee148c606a82eca45f4504724522d9bde16f4723522b902e)) (q (ReplayFast.packedGroup 6 0x38e46ef92c51c120afc95684250852477e8ef8e54a55b4b1470481b903f6377c03f818701aa031c02b80bb0e521cac40b88070eb21e3c109860d1caa45041f38e4d06120c5c2de92ad1c85499607287230346061c02b86e108564aec18292cd25be01fc05d872b100e1e3c96a92651bd237bc9708de4a59f0bd4608526581a6499496781fd2541499637081a3060a034c06381b724ca086c9508e0325c30bd428e8c10a59f10ac0c3805700fe02ec39687f50fa21b840d18305234a16f496785ad0856061c06a80d3019a031c7198e311bfa147410d8031071212342ad52cfa59e0bd497092c6a59f01fc2158c11259e4b8628e8e14a5bf1b8439181a3060a10ac0fd818701a6031c6e48dd31b9e37340fe82f5043623d40db92cea59b1b8439181a325760c1421581fb030e02049668dc91ba6373c0dc81fd05ea4b3a95dc42b01ca07ec0c380d5018e015c95d8553253647246e69251017618348a083e70e56489c6eb8309062e201c6ea878f25594aee21580e5030e015c03f80bb0e56201c3c792cd25aa1cb43fa87d10e4e205438d80d3018e4b7c28e8e03042e08b410e92bb1b1d4b7e0c385570aea4b7694d8e04a5b7380c28e8d0ca5ab035406980c700ae0f1c1f3803106120c5c10d8dff1bc64b6492052cd885603940c3805700fe02ec39687f50ef61c8c0d186970d1e4b348a085d725a94b662de92aca5ab190439186e10dca160c06380d5034610ac0c3805700fe02ec39687f50ef64b341f183e922821c9c40a87a325aa0afc5f48be10aea48bc96bc5bd1be14b5671a8e310aea0e6422252cd830e0bcc96a8e3285e71b5415f82dd17be0b845f582f30a3a146c28a860b0c0a37bc6ad92ab85520a943fe51f78c1a2f6a391c14301a6031c39191bb1b6546968d281ec8e47050c3208dc5255636c439181fb1b5e01fc0c380d501a6015c12492cd1b8e197c2d6820103da1d5c3e9872f23ed4b360a18db1049219046e292ab03f636bc9668dbf25ab1474969c60d1a214b360fd8daf00fe061c06a80c700ae45041f38dbd06120c5c2de8dbb07260dac953c78f100e1cac8fbc0e5017519060a181a51b62080432046479b8e1a5c347821317ca1d642eb881722821ca46df8425017519060a181a51b621c8c0fd8daf00fe069c6dc824f01ca1a3c0c380d501a6015c34b86410ee24b1c3238dc70cbe16b40f685d31b821d5c8a087d31b7e1cbc20c80ba8c8f1c8c0fd8daf00fe093c072818700ae191c3ab87d30e5e02ec1e7841f085248bc6df4647849e07ac16b8a788c83050c0d28db10e4607ec6d7807f034e36e412780e5030e035406980570c8207b42d686470cbe36dc6e385bd1b7a45046df842501761c9c3948815102e1c6c3ac92d31b660afc30682128c8f1c8c0fd8daf00fe03946dc818700ae1b84135830524c64b346e38647259d1c8e06980c7036e06e410d8db28c83015c0a181a5034e36e40fd8daf1b6203948fb807f049e061c06a80d30dc21d5c3a787d3102a1cbc3b18723254e0c1413d92630cc2190432d8dc68e4706940a181fb1b5e36c40d38db9049e061c3ab87d30ea6201c3bc872325a636cc15f82dca5a707ec0d28daf00fe039406980c7042e08b410e92bb1b0147de03f824f030e035406980c723ee1d5c3a987d3100e1cbc3bc80bb05b60afc6d9821b00620f9c6df84191b810b7e3a988070ef20b7a968c2bf16dd4b3e128805701ce02ec393872b102a201c3b1875304f607b431f8c1ea59b090c06a80d30cbe196c2d6866103da44e413d52cb824612223ffc81d0ffe1a32964c1b9057e087410652c797320b5c5ef52c581a6031c8dd52c3857e0b6a932c0d3018e06dc0dc9264a583123495fc56d0ac14aee01b92baa57b16b432f52bb82e2026295cd29b1c1536666cc8dce92771b9434786e10d3202040418e032482450424c84c70b0638142ba893a83f7050c0fd52b78496090470752b185420c0a957c5c90cbd495e01b80391b0a495c6cd51cd8cbe1724724518384a6382a451c2f504f50f2e06980cd230507ee1e581530aa606840cf9199030e015c6d88db91b8a4a3407292ab1b66020412580bb0e4e1cac40a88070e261e3c0fd8dbf0c1a371c8e688a3040636da0fdc0d501a60334063805722820f9c6de803106120c5c0fd8dbb0b5a4ab61c9836aa4ef16b40fa51cd81aa034c02b865f0b9216b46de839f2399470e2ba844a914746641e58db1019a470a1e5c1530aa606840cf9199030e034c0638057255e050c6dc8dc501ca093c95588a3255a49dc05d8d810e4e1ca401b8815102e1c6c37f929b1b6606e41e5816902da02641038b6ea3ef034c063919b03d647dc6d948a3a332067c0a18db9049e039495781530aa6015c37083051b6e07f417a88a325614ad68fb8e08a56710ac8c851d3a3a607ba957c14302a6154c0cf919900ae1b846dc80e5049e4abc18292a703fa0bd447a92b1a332067c6dc82f5034237149558187232e087492d8db3040e2f02957d19903423714955819f1b72093c072818701aa034c0638057255a02ec39388150e3649dc6c080370292365c080816902da026c1f483e31b7e0fbc6e043cba3320354063802f01f204041f380131b2e36fc1e58175013549de8cc925724ed4ab6040807d1b6608b46c052ab8846109c6df91411b794aa621180baa54f383c1538db6a54b) (q (ReplayFast.packedGroup 6 0x4d02979d25304ca096c11f80d70192145428d851d032a46dc03f805725e64bfc8a083e307ce0fa41848317269e16b432a866126b237c470b8e491c8207f4073842700760e4c99cd33901754d660ca807f00ae03a420e9341017638f439383a5102a4d5e3d18446a69f065403f934f1be2385c7248e4103fa039c21393558726480a9a7c19500fe015c074841d268237b470981b9263307f48d252ff80ae1b546ad8e511c2a37bc074841d037207f405d91a50e4e1ca439585ad102a205c40386550ec61d643a9866104ee084c0f58621043e163c95552f3a4a60984067851d25e5494e0fd86e50dc21b8c97f865b24a6022c1f1931907cd4cfe1c98e40a4a74bfc32d91b724a614740fd86e50dc238cc72882e924b24cfc2c193498aea235a99fd18d22b54bfe8db92530a3a10d42188e4726924bfa929c1fb0dca1b843719253011610c41f183e70cb64c66012831726aa0362929d25304964d3c28e8195236e01fc02b93211ca203f4074841d01761c9c394872b102a205c40387a30e7e1d643c7875302b64c6432d865f0cc216b49a88e47255e37bc15381b903e14c66728841d0196034406284351c8e0e6493b933f0419494e28e92532632022c218802507cd1c8e1108722a69f01848db81fb0dca1b84371931904964d3c045843107c60f9c06c865b062e4d569a58414a69f14740ca807f00ae3944074841d01761c9c3958815100e1e8c3c78753269e196c32f86610b5a4d4472392af1bde4d4e10091f4a6a3107407480570732112c2a7836ea69f01fc28e8e5101d2065402b841d01761cac403878f0e52205c3ac873f00c207ec06580c5086a391c1cc9277041a4cfc0ad80f9001e4d361b49345891a04d293bc057036e00440dc836b24ee37ba99fc16d0dca1b8c10e933f015602c4027840aa67f1b9437184111b1e025c5e6519382da0314065816f02e2369c8c98d8ea6331474929934725e74cfc9205253a53e380a8dbd253236e4c6290ad215013146de979807f268a022c21883e307ce0fa4184934d047e099c71a91b7262d4d363719345011610c41f186e507ce0c5c20a802526994d16929814326414bce28e82bf268a008c00f8025019e034410d92f2a4a74d3c9a892531c714d4615f933b1c114d3e0309345269e494c98b534f8a3a01849a29349011610c41f183e707d20c249a7823f04ce4d0471a534f8dc614749a4808b08620f8c37283e7062e1054030934d83f61b8432d80d9269703cc33f53499c66494e1339252a68b0afc9a2933b26294d1e0448261043600c421883e6a68b0afc99f534384c2381299fc51d03f61b94371933d011610c41f183e707d200c41848317082a4cfc9a08e0504c2086a9a0c07f236f03a41cc91b6a67f08fc12280d9043603cc6fc533d9c064cee044826123754ce639589a500d94cde9468e04a66b398c24c8dc6a6231a643478363098e4c42999d2d31c654cc615f8160a65f107c917532da35a37ea995c72d0fea1f4470485570aea3812994c2bf17bd4c9e71d9195057e08740b0800d04194c9639880baa6470afc97653219b8a14746df531f9cc614748c7531da63a092c1268e31255e38ea98ed28d1bfa38049579182a637106472e5313a3064c4a98cc1431b894c5e7188e39228214747195315a482147470453139bfa093471d53119b663824670c49919c14c3e5ef82bf1b66382424c855aa61b0fa41f1530b82de3672984c3e908894c1e2ba8be0a60b125c3fe53038b5a07e2980c01b03e94bfe34c854d0d1e0d8c2638bdf17aa147424c8dbea5fb154c9288de0a5f718341ec52f98a3a288297bc51d0ab5460e1259182a5eb10a420d8e5ca5e70f9c70152f1a39237346ed824b25df15d488652ed8c1a2faa975c2d30ff94ba612582bf001e00440b083d104254b9e101839f2407015c90152e5857e2f02971c49923a94b861378271151107ee1e581faa417482c72784211cad4ad60b882f513bd496637086e30cfd464639380ba8e470bd415f8afc8c834adc1228dfc83f74ad407281fb1b9201fc391818700ae19046fa925901761c9c40a87a301aa034c8c8865b0cc237c42ba92d58762112a95ac72301aa034c8c8865f0b5a19040fd805725aa377c03f80e504024ad406a80d30cbe1a5c34785d31cb6450420c8e54a56b061c05d872b100e1d4c06980c7234a47d495a52d58e46035406991910cbe16b40fd8187018e015c10092d501ca477496f821b006206dc1f391a50106376296fd1c91b9a06e48d251dd8846109c8ee52d580fe080439180d501a6464432f85ad030e031c02b86970d1e03942e9836322824b540db800d0372086c92084230a3a02ec394872d102e1fd439f87d102ba06b42ab52d5a34a10742118e50a59b0e6422552c5857e2f5a95dc20123491c8e0698723034619040a181fb0dca1b84962824f048609249358e391bfa383c11681811b16160c71a820125754b1639181a31bd2092c1228de32536379295dc1710aea26828c8c72303464644932d26504a2094c6f452659bee093c71d519181ca1c8c0d1864101a6031c9328df71c76398c8c892ada376382a8c8c1fb1bc201fc0c38057232202ec39488170eb21cfc06a80c1018e0afc0dc820d043a46540ad815f001e147472b914107c60f9c72783e9062e39141c991b71cb949960728723034619040fd92651bea) (ReplayFast.packedGroup 6 0x1cb440a88070fea1e8c3c7877b250a484c16e92e70dc21b8c33d91c51c2d4b9e5f5914101164acc02b86e10dc619ec5f6863f0cd6384c1cc92d9a6ba0dbc184854f26120f92909d2b30496015c05d872d0fea1dec37086e31c3e19ec16e91c597da09cc53c4e1180ae02ec39588070f1e1c9c40a87a301164d749a883090cc20f9c327c0c5051d0c4e95682f304460c4c3278e1101ce03a471a82591c2d384611182f3255a0c4c3278e3b0116035c1f38317061208fc8a092b3032a01fc02b80bb0e56201c3c7921304b2471470885bd0df9484e1118e3b00ae4c5c6f492d91c5d193e04580d707ce0c5c18483e307d208fc34791410d2e175c959819500fe015c15f864f017603a49178e5d1aaf4b5c5f4464f847e1a3c34b85d7032a1cb43fa877b0c9e0b845f48beb0c7e4d6453c81e91be1193e39687f50ef61a3c34b85d726aa37da189c0e5255a088c973868f05e6450434b85d72566065403f9213238a4d8c959807f032a38ec126805701761cbc3e987f70e56201c3a9878f0e4e20543d185150a361b549b485bd23ea4d445f4864f03fa186c16082b91aae0c4a9b4c6fd1bd147167188ded238a384a909c22325664ab49738e3b05e6450437286e126c6484c03f8195049a015c05d85150a36055c16082b926d24d3a712ce3105d20be471253698e4e20543a481fb26d24bfe2ba92fea69f07ec6f4934f05d14da639787d30fee1cac403878f049a07ec36a85bd26d20bb46ac536383f60bb471a52ff9c620ba417781b4a5cf088c34782f322821a5c2eb92ad032a01fc15f824b26c62fa497380e925fd4b9e959805701761c9c39688150fea1e8c3bd92e705c14dd618b80f308294b9e34791410d2e175c5f492b325ce16f49ba8df0a5cf4b9c6f6537597d618fc1cc91c2a6c74d8c9b9c0e91cb94d8e6fb824b0d1e450434b85d72566015c05d872d0fea1dec9aacbe905c24b9e0f48a78a55b07ec95692e7251a37f49a0c26305d94b9e11192ad1c760bcc04592b3032a01fc973934101ae08fc12f825507ce4c5c6f48e0f062e16f407381fd26aa38ba9a0d2e726820bca9a7c2f91bcd4d0604591baa5ff37c42de8e489c771c0471d52e7a55a37f49a782231c16378c128931505e6022c06b83e307ce0fa418492e6a55b0bcc04592ad01ae08fc1f183e707d20c249a0928d25fd4d06179808b255a035c1f38031047e4d0412a821926c64dc607380e91c2d4d8e111868f05e6450434b85d701160f9c18b83e32566065403f805701761c9c40a871326de1b9437086e3082a19ec054936302ae2fac5f4863f17d94dbe02b8df71c9e387c72281fd00760e4c036534185e6022c95680d707ce0c241f183e9047e4bfe98a92e7a6823812956c2f304464c14956928d262a4a348c1808b0a2a146c7028d55018a4bfa6aad28d1c0a4acc03f819500ae460c05d872d0fea1dec70586e10dc635549b6867b25ce37e29b6d28d23060b7417786e10dc619d41474d55a51a3814959807f032a015c8c180bb0e5e1f4c3fb872b100e1e3c7058d550daa0af415b93690b5a4dae03181f8a6d3193c326861b06254c1607380dd01d2381470b822d1b214ab611182f301164ab48dd9304a6cf00dc04e5363947e28ec31f8a36a60b088c959807f032a0b54932805701761cbc3e987f70e56201c3c7868f05e6450434b85d70a2a146c36a93151aaa378c2de8d3f17d2193415e82b70c363814189c05707324d741b7831326094ab604592aca6c3123409c41bd81761cbc3e987f70e56201c3a991a503de19340de82a90cca1ff2983ce570d2e1a3c9b342f38446147428a851b2566065403f80571ca203a49b0823f01761cb43fa877b26c6380c1798e3304c609646f78e15238b07f48e242f38a3a394472b86e10dc60afc1798257260d0bce28e82f31cad4d9e2eb9365a45a2fa29b1d2b300fe065472880e900ae08fc05d872f0fa61fdc0648e571ab61b5437086e304be213412a8e331bde19ec70a866b03fa192c5f6864d24520af415b85bb0b6e18843fe53618a3a07ec94f8e031c864ce615f92aaa60f19ec70a92e78cd62fb2955ce5124a71b9437092138b064c1a721c2ed1c650bce0ca824d05e5088e92982230116450421883e307ce39341f48309062e390c01d83931cb601fc02b80e90836484c11f825b04ca099c70e8df51c7207f40c99338a427106c074865b0cbe19842d68447221e4d728dbc0e708424b9a111d2531caa145c28f8d5d236e01fc02b86d51cb603a420c921301ae08fc12d826504ce098470e8df51c7238240fe81b90326469405d85ad0e521cac32a8817100e19843ac87532452084c8cd8223043e183c9555213a4a6396c909929f1c1206249298e5503f64d7c1768e38a6b7106402b830f26b54d7e32f85ad083203a403f8057049602ec394872b102e201c39f87590f1e1d4c974935d1c9a4abc9a98df4a6bb015c9adc39906d5484e9298e551cb6484c71c934f83f60bb2979c2f91c55484e92984351c9a0e6418780c50196106407491b700fe015c0c991bb1c12092c05d87270e521cac40a8817100e1e8c3ac878f06d616b432b8661088e0fa41e683eb07de08447218d93240f08749094e1180ae109c90380570f1e1d4c1b583931bd638440dc81fd03d9494e9298267047e035c064851d25e64c5c7198e3525ff0f8c1f383e90612)))) (q (q (ReplayFast.packedGroup 6 0xbc41b485ad07d20f341f7848d26022374108856b043a031421b80af1b29484e1b181550d2e1a3c9098e57086e4c2612d92f58ba6197a909c1bb049601fc0c9805701761cac403878f0e52205c3ac873f0e4e20543d182bf02aa4ba46f98deb04b639726f9c1fb00ae0e641788369079a1234109856b037210dc6fb4deb83f6015c6a7856b091a0dc42d6865f1cb9353e21b8e5c85e3015c1cc8369258211120ddc19302aa01fc0dd83c705e21dc49a392f511b74cbc8c74771878e490420d8e0485e307ec217856b091a022c1f3831706120094018914105aa015c178884d268e086c932825501761c9c3958815100e1c4c3c7936f0ee24c646f6477180ae0da41b883930b7a37aa178c1fb085e159c2b6808b07ce0c5c18483e307d20f1c9208dff05e20e4c3c588150f46111470241bb91b606ec20f84251ca106ee46d82530326055403f81fb00ae02ec393872b102a201c3d1878f03764a3470182751c0248642198db30ad6129c0a38e0684eb4a3402b830f04ea38146fc866b0732112c960836885e307ec02b856b091a0da41cc8e0484eb095c94680631c0a4c0c9ad41bb91b6094c03f819302aa07ec956929b261206f40dd8e47243210cc9098dbe837705540c9807f037a147c28b81ba837b07ec6f69219086636c42b584a7028e37ca0ddc08904a6015c05d872b100e1d4c39388150ec607ec36a929f019e035c2b593192432129c70d81fd038a086410e827504ee0bc43b8863f234a07bc0dd82a71a9e06f270dce1b028e36da98cc0890e56201c3a98727102a1d8c12981fb00ae384c0fe9319043a086401681b703d60a9c0998dbca633094c13b866b1c914c26044825300fe064c02b80bb0e56201c3a9878f03f60d8c9828def245a38540fe81ed03de06dc00882a704360dc46df80cf26c14c1603f805701761cac403878f03f60c3c982929f01ae15ac2468369073237c2982c30f0112015c05d872b100e1e3c0fd85bd26b60dc4246856b01ae086c70b81b726314bce37286e108664b662b582bd0acd4ab6129807f0326015c05d872b100e1e3c0fd8e031bc6497470092190866484c6d9525d8b7a4d6c70248db82aa0f2472b931b1c1602244268df705aa49940c9807f03f6015c05d87270e56205440387130f1e4ae470f81fd11b6393c90c84331b8e484e2b580fd054e12348ea48db861e236c8fec3991cb9236e04481fb00ae0da4036848d006e15ac6ca851581ae47f21e4c1fb086e159c2b683c9251a0994957865b1c02484c33085150f160e7c40a87a3089638121e4c1fb086e15ac1e48d5d11b6484c90c84a70cca494e70381471b65484e8de8e47238b106472451bd8842106c7284d5d848a093c6f248db83f60f2421b819300fe015c05d872b100e1e3c3a9851511b638042dd82612579236e21b856b091a064c03f92190cca378c1548db28ccb1b843718261246916ee02b8ded1c02384c0448261043607f40db81ec8a2b07ec21b856b091a015c99e830f06e20da42d683992686197a1e4c43705e715ac2b386e50d2e1a3c370825b0cbe174c15ec4a70b0d0aa607e8223854e47520aac22305e605548a08e4d079203941898e390312398c15e824d085201fc02b81b9055216f428a91a48627039403f8193057e398c1898e1d1cb616de37086e30cd619ec5f64313a2820c4c7318e4d0852093402b80bb0e56201c3c787530b6e018c39687f50ef6095c72d85bb0c134c0c9ae45bb84ae022c18483e7018a4db22dbce63049a393421481fb00ae1a5c3478df50bae06e42de81f111b60dbc153848d027237121e4c22305e6398c0aa91411c9a10a4045807f1c1221346fa82510b7a16dc8de8e3903260f222dbc2f31c12039c98282551c390f26045884d1bea0c4c8a08e4d0792480c28ac1fd1c390c4e8a083131c990f26045825523750c4e1cc8e5a82ab03940aa42dd8bae0ade2de8be4845b0954116415584460bcc7318e5502aa38e48de8e090c1a0adc15ed1851be90ade17982a91c3a07f457542a983f6096497982e882ab088c1798e6302aa4a349918e0882ab088c1798e63084a01fc0c9805704a602ec39488170eb237d40aa8e090c1a0afc0dc821282ab0bcc6fa82231cc6109403f819300ae094c05d872d0fea1dec28b851f1aba1b540aa8e1d03fa0c4c33282b705c20b745f582a9054a0bc430487fc856f199403f819304a60af415b81bd0b7616dc3fe43138112094c914821d24b905560448729102e1bfc39388150e360bcc03f805704aa08b410b821b1b2608740db803726ce02641e4815500250bce07292ad04460bcc18991c51c760934959819500fe015c05d87270e561cbc40a88070fa61e8c3c787f70a2a461470793171c6a192e3358e110c95145611192b3255a0bcc18991c51c76145492992fe9c23022c02b83990a3618fc909451b8732022c02b92d88a2b01fc0ca824d0a2a146c0ab82c10572384497fce3525cf46b47144e1184ae015c05d8727102a1d248a081fb25fe015c05d8727102a1e8c39588070f1e095c04583991c2216e42da86632427112c223854f07d20da418483e48cc71a3c36a86e10c7e198c63187fd0d4a1aa46ac8d4b19b246b428186ce9c230e6402b80bb0e4e20543a4872b100e1e3c708836f05de153c0da51c5832a01fc15f91c500d229e28e2c24b2566015c05d87270e56) (q (ReplayFast.packedGroup 6 0x38ec214815503f6159c2b6856b091a01fc02b83990cc60f742da874f049a38960c480ba8b6b015c28b815503f615ac24685670ada06ec1b182dd1c760e6433183dd08521a3c34b85d700fe16d45f4474f86c648b42de808b07ce378c018927a8e3b0dbc887844a87bb10a41b187270e56205440387a30f1e11141b4836f07d20c241ee922c8cc70e640dd83630a2e0b7471d842902aa07ec2b3856d0ad6123403f8057061e0da43c5878f102a201c3d1872b088a0f345f585b582b202ec11f8251269d145e0dd81550dc21b8c21984371c76145c718874f0b6a384c33d91850cd637b40fe8aee8b6b07ec06b81bb02aa10cc71285178376055421b8e3b08661a5c34785171c6a16d470b91851be2175c2de85b983fa2b922dac1fb01ae06ec28b8e3505d20be471445178376055421b8e3b085e1b84371871d0a2e19ec2da91851c66383c306866b1a9116d60aa84370dc21b8c28b867b037638ec38e824d073210bc219841700fe054c02b86970d1e175c28f860d038202ec0ac8bea8a3f07ec02b8e151bde48b40fe91f883831cac403878f0e4e20543d1839900ae0c3c9ad83690b7a12346f285610cd6070228bc1bb02aa10bc28b8e33235a389a28bc5170376055421b8e3b25da1c7228bc155085e035c0dd81fb1c86105c03f81bb02aa10dc71d871d049a015c0ac80bb0e56201c3c78727102a1e8c15c82c10732147c28b830f26b60da42da85b9091a15842b6866308951c760dd871d251a46146fe471d82aa10dc37086e30e3a19ec1cc81bb1c7610bc219841701ae032c0a986970d1e175c5f38217043a49dc0ac92af97d216f42db8de4a4ef497403f8057260a38546f781fd0cd648a292ec24704a237925f3c05700ce37e46f181fd0b7a2f9a38ec1bb0e3a4a349968dfc8e3b06ec0aa84371c7610bc219841700fe015c34b868f0bae1c749b29277255e08b46f1825124ba490c90452778dca1b8c04683ef08222f3238ec1bb02aa105c06b807f03f6055c93b871d255e08b46fe82e905f237ea957d29b1b0d49de0aa842f1cb34a6c701471d806e0c3c1f7809b0e3e1c7440388170f1e1e941784d91854e236e3068b688e9f10cc72441bb81ca06ea38ac06304ae03620dece511cba18340de46fb9b2208b470242dd8d2e1a3c98441bd86c61a5c34782dd1be106ee0aa81fb0376092c0de83c7085e159c72c86fb0e2a46f491787178dc21b8c20f91fd231d1c560458155085e0f9c18b91411c7a07ec2b3856d06120f8c1f48ded11b60bcc709922f03fa06e401d8057074a01b438987150e2e205440b88070e9e1e1c3d381ed066a176422648db878e236a37dce5902aa07ec0de842f0ace06ec37086e30852106c72e86fb04ca46f491a46fb811610bc1f38317061200bc01281fb05e601fc0fd80571be2385c72081b903fa00ec1c9806d0e26205437d801301fa04cc6e04e5982aa07ec0de842f0ace15b42b5848d01160f9c18b830907c60fa48a081bb0496064c03f805701761c9c3958815100e1e8c3c78e591c7a48bc1d28444a37b022c1f38317004a0f8c371825701b203cc88b4e5980ae0bc499f8368837b06ec15f815503f606f420b91bd1cb2391c90c911f244a395c20f8e50a44b0994957511f9b7e37bc1538b6e9cb305540de91bd083207ec20b856b0a9a07ec72484a72426051c72c41bf85ea2eea0dec1bb02aa07ec0df81bd2646391c90c84331b7e15ac25381471ca506f60df81bb049601fc0c9805701761c9c40a87a302aa07ec6a9856b091a464c8f781bd223e0aa472392191b7d47be0fd85670ada099491291eea32707ec6a9856b1c9e464c25381471cc1489612b91cd0cb6198496a511f82aa07ec6a985670ada15ac24681bb049601fc0c9805701761ca440b87590e4e20543d182bf0a9a06f40dc8213079a0aa48c98deb0caa198488f9213a44a37026f5c0571bd5464e72792191b8d0aa60c9807f055137ce15388a09bd716b495d4d53886610dc72741bf8376092c03f819300ae02ec39588070f1e1ca440b82bf02aa15340fd86d51bd64c8c6ad81bf0ad61234188821106d10c461cc8e5084231d6439f807f001e0044188815b0426083429882d30c0a43fa0dfc1bb049601fc0c9805701761ca440b87591bd64c8c0df80630e56201c3c782bf01ae39441cc9277041a087406b806300fe064c02b80bb0e56201c3c78729102e1cfc304807f001e464c0ad41c18ada112a0dfcdeb0c7a0d8c0dd824b00fe064c02b80bb0e52205c3cb87590e7e0afc983863d0d1e0d8c34b85d7057e092c0c9807f0daa147c28b92e90c1a0f541098be5042218b400681b9038206fc2dc815b1aa64baa6f5c1550dc21b8c9098deb1be6395c21b91fd84ca48d26f9c1bb049601fc0c9805701761cac403878f0e52205c3ac873f02aa07ec974930101ae09942b5848d23fa0da26f5d21303760afc6f58def1c2a07f453c4deb8376092c03f819300ae02ec39588070f1e1ca440b87590e7e1c9c40a87a30ec60afc10282d502aa07ec9748df31a9e37ac2b58269091a0dc42d686550cc237c470b81fd1145484e0dd824b00fe064c02b80bb0e4e20543d1815503f6484c12b93011cae10dc32d85670cc239442b692cca603018c0dd824b00fe064c02b80bb0e56201c3c78729102e1d6439f8727102a1e8c15f815503f64ba46f5839926b6) (ReplayFast.packedGroup 6 0x1fc96a8557189215c494d92411c0e0f4c1da83eb1bfd4cbe34b868f1c9e175c6868bdf1a22256431f82bf1a26380412a9304a65b05540fd82dd04b6196c32f80650b5a4c1499693291bc54cb60c9807f049e4c661d8930aa61f03cc06c530b84024c2602b80bb0e4e2054389806d00064692982c089042e4b5e14280d8a5a71e8c8e1451786ce055403f80570196035c20b85171c7238c40ca9141086a38cc9328e3b01761c9c3948815102e1c6c3cb92c5000a4b5c9698dfca5af08b410b8d8b043a0fbc04e52c5a5f60f4c6fe83ef045a362a721c057000a08040364517882e0d9c0aa807f00ae064c962926501761ca439688170fea1e5c3e8851722824b5c721932926031b9437192d50aae10ec1e98c83248208b420852d59caa38241e9822d07de364a721c36700ae0554962841700fe064c93280bb25aa145c0fd8729102e1cfc39687f50fa24c0496b83af07161cbc3e987f701a21b943708309001e058415f8e43091a0e142d6864d0882397e2c18d029c87064c20b80d701a2032c154855b1b8a382472f821b095e390a96ac729102e1d6439f819300fe463c95c92e925a94c060c9841725ff37d4975c5750aad4b5e0aa86e10dc64b3496a8d1118920de4686863f0cea344a96ac729102e1e5c39f8193082e0314065815500fe463c95c83d3057e0fa41f583ef02be39146ca816d009e02b2966c729102e1cfc0c9815500fe003c0ae86e50dc2160c964c1ad1a05145e0aa8bdf057e145a962c193082e035c065807f086210d47238ded049e02ec3938729102a205c38d873f0eb21e5c71e83d3000a4ba495dce01045a085c6c6821d013938f612780c5019601fc1f483eb07de38f46c6822d009e380496480aea55f064c03f92e90a2f4a6c700436782aa1a5c34783630a2e0b742eb83671bd247f471d436786c6145c16e9265083601fc02b819306ce02ea910d2fb07de33f66f1822d1b090d9e02b841b07320d8c16e872b100e1e3c8fc8729102e1e5c39f8727102a1e8c0c9868f0d2e175c0aa8cfd06ce022c1f183e707d20c24223922126b90d9e37086e50b060e6420d836302aa01fc1b3935d245a16f41ec8df50c7e470a67ec6e10dca160c0aa8e63257215d4962436782aa01fc007836702ba06b467e51f986c60da41b78309061e389c9168e568a2f0d8c0aa86970d1e145c71c8de9032a47e471d92778bae47f62de8d0ca3f3106c0aa807f00ae10c4719830f0f2a16cc9ad47958f1a1e3c40b88070f2e1cac1e980bb07de09246c5822d1bf9145e20d836300fe015c0c9879524ca10e405d8729102e1cfc8fc848d23fa03440aa81fb0a2d47f603f819300ae02ec39687f50fa2035c065815523764c3a8fcc72b100e1e3c39488170e7e1c9c40a87a30326032c1cc841b02aa01fc02b83690612003c1f2815d07d206b42224e43805a04d2720c0570e521cac40b88070e7e1e3c0dd83688f2b10c40c9841b02aa01fc02b86e50dc21b8c2c187950176092c127933d1bea378c1168575082236146abc3ef18fd1e5621880d10732106c0aa81fb00ae1ca43958817100e1cfc3c781bb06d24d7424685170e3b16cc6fa84991b6116d60688517826a07060c980d7019601fc01680f901fe086c0b0815d057e4c2a0ddc19302aa01fc007830f02c20afc99e415581ca06ec0e0815503f6145c2b3856b0dca1b8415e8e48837706ec8c285b4837707040aa81fb0a2e159c2b581bb0dca1b8438e8e3b0b6a1cc415e87698dc21b8c33d8ded1c2607f43358aee8e630964176471d82aa145c12685b50cc71b8437185b784ce48d22dac1c102aa07ec28b856b03760db67189219094e36e40a38e36849b07ec17941c18376070412691851c690c4637086e323f909360e085b50a2e06ec0aa807f00ae093471d84290cc649743c788070e5602ec0ac868f06c61a5c2eb8d56849b07042da85170ed21cc4210824d07260c4404583e7062e3902126c5170b6a07040aa81fb0ad612340dd824d0ed207ec02b865b0cbe19842d68e351be2385c2db82e903fa0db4177871c8ed337c41218e168e6307042da815503f6145c2b5848d0376015c71a826705d2196c32f82ef0cc216b42db8df11c2e0dc40fe871d8f2a09ec3bf87688b6f0c241878e271ca109361338e34838316d40aa81fb0a2e159c2b6856b091a06ec03f805708360e640e0928d07ba38ec8c28dfd1c1e0934335844b0f561dfc39880bb02b216da1eec2650e3907061cc841b0b6a05540fd85170ace15b42b5848d037601fc02b8e251c7649747218159017607041ee4e438d1e0d8c34b85d7255d38961cc841b00ae1c7411f826704c237f46f48e0f037207f45e4836906120c3c7138e3297931e2c3c988150fa61e8c3ab844b03da19842d686548b6b06ec97f85b504ae07ec0aa85170ace46f40dd8e430376015c28b815503f615ac24685670ada16d412b83990e3a38ec20d807f0dca1b8418783690f161e3c40a88070f461cac22283ef079a389405d8159179238a627c85869c4b4a341268d8713061d3e07987148e3b106c32d865f0cc216b438e45b586c6145c0dd815500fe015c16e8e3b085216d43a786630f1e201c3958e248cc710a41b181fb0ad6123402b866306120c3c713922d06220dba713c08b07cd1d3e1288df08cc710a40fd856b091a015c96b83708b6b06ec1b1851705ba))) (q (ReplayFast.packedGroup 6 0x175c5f38193032a38ec689866b1bca38748de85bd085e3424306851e97cf035c0fd82ed049a2f9c1cc8205027647dc0aa920724a64ca46f4525380fe015c05d8729102e1cfc39388150e2605540a981fd261201b42de80011c764a5c0b05207a652383a8fbd26524ba1c025f3c13b01ae032c0a98399049a46ec1b1868f0d2e175c37086e30cf62f9c705424d81ae07ec21b824d239f0bb496e424d81ae07ec176824ca39b473c1038bdea37b035c950424d886e035c065813b02aa09346fa8e1d1c7207f48dd8e0906270afc539424d81ae032c1cc8313237609328c9c13b00fe015c37086e31aba390605d81bb0b5a19fc32b43138862031406b80cb073204ec03f8057256e02ec39381bb102a16b43d186570cc2111c95d83e91bd238cc70783ef07d607f49148d8b240e38ba126c4310276055403f81fb00ae37e46fe824501761ca47208817091a126439f85b51b6504ee0fd824d251a095c09d8417062646f48e692b323ee38ec2129192a3ef4acc0aa81fb23de4bcc72451bd8626105c21084272327396c72891bd0acd0c4e20b841b083e106496a918f0ace48948de8e46827704ec97383128f3310dc72d4313827638d40aa932902764cdc12642759c6a4ca4702413b831204ec12681fb04ae0bb209dc13b049a095c03f81fb00ae09d498e80bb0e4e20543d183130f32464c71c92f31c61464e946815503f647bc2b58567232646f48fb82bf17b618349798e46a3ef380425c84a724a547be7268e091cc6450415f91f71ca91e6691291ef1c990c4e03f80570276093412b8275263a4b1213ac13b049a4a340aa807f03f6015c1cc92af0f324c4c05d8729102e1e5c13a8dfd1c7638e43048567237a38ca13ac72b100e1e3c39488170f2e1cfc126928d02aa01fc0fd8057062615ac2b3848d237a0da413a800f26610c4e0aa807f1cc6382418986091ca91e661cc8363049a095c94683dd0f3238e21eec39903f6015c2b58567091a15b41ee479982aa019c704935f057e1e6472a52c581761cb43fa87d102aa4baa957c155178935561f78914978b1534966479991a62f141f183e7066e0f0209dc24d04ae07ec176813a8c130c3c97d413b827618240c992dd086638c2304c13b049a4a3495781550c1237f47188e3b22824cca304c24d251a4abc989807f00ae02ec39687f50fa204ec0aa92eb265207e670484331c0104ee957824d02aa01fc0fd8057073207e40c9819125ba38ec6dc842f1c660c3c9628799100e1e3c09d41f9849a4a34957931302aa01fc02b80bb03f21ca440b87970c1238e471d842f1c660c3c9624609849a4a34957931300fe015c05d872b100e1e3c39488170e7e07e412b806302aa355415f8161001e18226aad28d1c1210bc13ac72b100e1e3c39388150f464a3495c82751c0507e61cc92af049a055403f81fb00ae02ec39588070f1e07e409d854d06c61a3c34c84c719c236e20fcc07f00ae02ec062815526521cb43fa87d1049a095c0aa855b0aae12542b78d548277095c031927103f200b42d6813b091a0dba957c24d251a055421b843525ba4abc97cce312652380296ec193032a38e2966c6e50dc2397e2ba8e5ea577055499452af886210dc126928d02aa01fc02b86e50dc2160c95780bb1a0615d471c824b1c114abe126825700c64c0c0ddc72b100e1e3c39488170e7e4d6c9ae81bb1c6509360fd873104994ab63068dfaa4ef1b9437085831bea48862ba8d02a3a7474c05d42f18492466a126c24d05e238d28fcce3b244237a21b6c17125f10d9e03286970d1e0c242e7838885e309340aa8bdf057e4b72126c36705e2105c20d841f083209348c742f185e237a41b3815503f647e42b5824d1c760db4910c6970d1e0d8c93b51f982aa01fc2198437085e38c471d8e330b7a0c3c9ad92c51c971e34703c8170f2d0bc61b381fb05e2105c20d841f08320bcc8c742f186ce07ec37286e105e215ac2b382f324ca0af47034e438112095406c4e0783f615ac24682f300fe064c02b80bb0e56201c3c785170e52205c3cb87590e7e1c9c40a87a30ace15b46f68e4f055236f42558e4b075e11141f48e071c8e38f604583e29c0f055403f92af07de4bec6c6822d1c01145e02b839923f10bc60c9836702aa01fc02b8433086e10bc93280bb0e4e1ca43958815102e201c3d187970f1e145c6f68def1bee0c3c91082f08a2f01fc0c9805701761ca440b87970eb21c9c40a871b085e10cc06b80cb02aa145c1cc8d531c8e38f41eb83d30c1a001495d451780fe064c02b80bb0e52205c3cb87590e7e1a3c21b86970866175c21780d102aa145c7238e3d255e0f4a28bc07f0326015c05d872b100e1e3c39488170e7e05540fd8517057e05845ec80f9001e03f42de8369268a371a28bd2b925364ab21b3c15500fe015c1b3851725aa381c71c8de91c62065403291411c664bfc9328e3b01761c9c3948815102e1c4c3cb92c506120044721838b25994bfe0fd825b0cb6197c98285ad1bfa0ec4124930aa5ab107420c91de9c0f064c28b836702aa01fc0fd8057265a499405d872d0fea1f4499792ff228201fc0c980570176055470392d526521cb43fa87d10e52205c3cb819302aa01fc98052d58716019403f819300ae0c2400892cd870616b403591a49c0f0554966932922821cb43fa87d10e52205c3cb819302aa) (q (ReplayFast.packedGroup 6 0xe6402b8155017616b43938657102a19849ab415580ae020c904935a827737a471d86970d1e175c71885bd1a1101a60aa813b00d22b221b3c2f5177109369638c108377478c70f413b8276055412681bb0a3e46141b38ac88a3f06ec1e4c1fb249106ee0dd8e35257606ec99b83c887af48f46fb43c9837637c4126815503fa2b22189c219043a48a2126c1bb0276385a0ddc13b02aa07ec0dd84170836107c20c92d5231e1c5c33191e10626450490c8e331bde09341e44313883e106c20c918f02aa37b47188e4703fa4d1c1898770849b36fc102c2bf054e2d820ddc13b02aa1b84371824d0cf608148c28701037619ac562836783fa1bf20ddc1bb0276093410291850e021da46f283671bf2097c9504367a28238540aa860d04022b0a102c13b0dc21b8c126867b02aa0814720824d06ce4a34989807f00ae05540dd813b0dc21b8c33d820511a2064c05d8729102e1e5c3ac873f0e4e2054389815307ad0d9e304820502761b84371824d0cf606ec0aa81fb06ce147c0c981910b6e4b7228fc24d040a04ec37086e30cf6055492e824d040a04ec37086e30cf60554720851f01120934932807f00ae02ec39388150e2605540dd813b0dc21b8c33d820506ce0194304918f1bee07f42dd806d07160ebc1d28e611c8a0c541c0848d095e0aa46e345bb80fe015c05d8729102e1e5c39f8155006a0014000803707a605742dd8d9507d205b410e80b28a3f0934932851f04091826102813b0dc21b8c126867b03760554304928d262623440c9884c91a338ec7188dfd0cd64504957484d80fe015c05d872d0fea1f44946813b0dc21b8c126867b03760554426843325d647ba426ce4f1c0219ac15f8bdc8c13081409d86e10dc6093433d81bb02aa0d9c21992dd02aa06ec126813b0dc21b8c33d820506ce450493280d7019601fc02b86091c7637a4719866b03fa343c914860d043a085c6fe460982aa093409d86e10dc619ec06b80cb0a3e085c10e85bb1c8237da2ddc07f00ae05540fe92c7232d147e03f805701761ca440b87970eb21cfc39388150e2604ec37086e3049a19ec0dd815502a639041ebd18f1c164a5c97488d117ba10f41e943679c82393a102c13b0dc21b8c126867b037605547078e131c3e481c8a08089109a3854102851f1c3a0f5c1b3451f83f615ac25c84a71c350d9e0c9807f00ae094c05d872f0fa61fdc39687f50fa21ca440b8797049a05542ad848d0aae193421f836707a5081609d820523790f5e688863f1a2509360fd9249037604ec0aa824d251a0c4421a92f8849b06ec12681fb0a3e0f5c0c9819125ba38c42dbd1e51b710f5e0dd824d0a3e04ec0aa807f00ae16dc7188de9228219940fe82431c6637f405d81b90e5237ac40b865f0caa1cfc3cb80c901861984914821d0442362c02680af01560fa40b683d7040e057a2dbc13b0dc21b8c33f807f00ae06ec126824501761ca440b87970eb21cfc39388150e26147c0aa86550b6e0afc929816117ba003c006843d1bd60f4c91c45b78376093428f865b04c20ec48c9451f8276055403f805701ae10dc21a92dd1bda38c412781fd01761c9c3958815100e1d8c3a9851f0b5a195c33092c704f5147e6f6805723ea16ea126c13b02aa384c21a8665240d06ee09d81550d2e1a3c37086e306c606ec33d824d230a1c042eb8e4123fa3792126c13b0dc21b8c0dd867b02aa147c9469207049a064c92e424d8376147c946931302aa04ec37086e30cf6481c126839900fe015c05d87270e52205440b87a30f2e16dc71d8dfd0cd618244a98447261a38ca2dbc1bb0a3e4a34989807f00ae02ec39488170eb21cfc39388150e26055409d86e10dc619ec9038399239e0afc929451f82761b8437181bb0cf609340aa807f00ae499428f80bb032638ec7208e0e8a3f1b84371867b03f61cac403878f0a2e12342b5851f1c824cd4030848d03f604e499a451f86c61a3c34b85d71bca47f470f41bb849a04ec37086e30b6e04ec126831103f606ec0c992dd0ad6159c246856d1c4906ee1268399027601fc0fd805703764adc05d87270e521cac40a8817100e1c4c39f87590f1e1d4c28f88d1057e37a40fe9309233601b42d680050cbe0da4067848d025e04e46dc48d182761b84371867f24a5147e03f805702764adc05d872b100e1e3c39488170e7e08140aa81fb251e23440b080f9001e03f41b493451b6d06ee09d851f037635741218de88377147c126839900fe015c05d9193268e098495e81baa32701fc02b80bb0e56201c3a98729102e1cfc39388150ec61c4c0aa8de31bfa07f4984806d0b5a0004001865502c207ac33082d704f5147e09d8e0f1bf24d1c1309192849b04ec0aa86e10dc60934946851f230a19ec90391f703264b7471d8dfd085e19ac957ce330c1a343a8fbc15502760934946851f230a1b84371867b240e4c4c1cc807f00ae02ec3938729102a205c389873f0eb247dc92982bf24bb390471d525382aa01fc02b816117ba0004006806d04de0832903d28f17bd47de37086e30cf637e48e7ce0b1c8319ac689451f81ae07ec21b91cf01ae07ec176851e97cf387424c8db68a3f10c406b813b00fe015c37086e30a3e4adc720451f8862093494680d7027601fc02b86e10dc637f46fc82451c8109361cc8363027605540a986970d1e1b84371824d0cf6) (ReplayFast.packedGroup 6 0x182c302808703f605ac080919900d2154c30687168c17021c0fd816b0202466428f45178c7e2bba15dc16724ca094c03481fb00ae0aec2b5848d0a2e0f1c04583e7006200bc18482e71bc23724913842906e21e4c3e9875724f601a402b93531b99145e0fd816724f20bce94d86fc85771a3c0b3869706c6175c932825300d207ec02b85b705760f1c04583e7005e0c2418b82e71baa3784913839308520dac4bc92a685771a3c0b3869706c6175c932825300d2154c0fd869924160bcc5ee91990b76131c12a82bb0102145c306922d1caa182c6df4517810e07ec0b580f9233201a42db8dc7266a37dc153937323a90bce0b38363241601a42db926504a6154c0fd805701d2360c043919902d616ec080825505760bcc04080bb0e56201c3c785170a3e12648e54d8381d20d8c90580691bc237246ec85bd02a916ee37285ba8dfb01a497e425384a61bf40688bdd019607ec0b5802d24e1353e04091d497bb01a46ed46fd80d2094c67080d70196059c0fd8bdd1bb646640b5802d0202086c91786fc99c3035c06580690aa607ec6a7842f1bb639440b5860d005a086c7024bdd8d1e059c34b83630bae094c03486991cba376c6f88e5b0b7a46646e084c70c17126467842bb8d1e1a5c1b185d7092e0aea129c25302ce035c06581fb0c1646640b5802d0202086c37e914111a336746de46fd80d2154c38b851f0c1a1812305c0690aa6375c6f0914125364942304c0e9082e0554302cbdd1b7d094e0b382530adf07ec93c43d79b8a04fc6d5422381ae032c0fd816b005a086c080919900d2154c111842f07ae065c6e38dbf087318346d943d7a30601a42a98439092e0f5c2de851f9b8e146e09f8dac88730d8c34786970bae03a420b81551bde0ad615a8dbe844746641b180d7019607ec0b5802d0436460c07c802f073203a420b806900ae16dc21c83e507d20bcc1119311010202ec39388150f4615d422242f386c61a3c34b85d71cc637d46e285bd0569088e8c1839901d201a42a9805705e6125c04080bb0e4e1cac40a88070f461e3c2228e110a9e371c1118df6892f382c2de8de285e70d8c34786970bae460c07480570576020417942bb9bc636cc15ac2a71755094e0748417018a035c034855300ae1b546a88de104a6146c94691c91b9a49443058605085e16dc6ef80bb0e4e1cac3968815100e1fd43d1878f0ef61f44708936d0aae156c15a82bb0ade125624b84950ff9146e0348de106c6154c34b868f0bae37242de929b24a210bc68683dd80d237846e485bd06c61a3c34b85d704a603a420b80570b6e10e46ef897905e702ec393872b102a201c3d1878f0a35059e6d1825b00d207ec372851f0c12147c17980690e3a0f7437e825b0cb601a40fd8063244a1c548ad8dd7050a059a37ec25b0a3e196c17981fb05ba01948ad824c87bb096c32d80e506c6106c1cc82dd07ba1bf238ec6e50dc6021c042808b1b0610446aa8dd88dfb01a42db928d00c6198407281fb00ae1c548ad828502ce4bc46ef451f85e601a43478699086e10d438e851f1bb61e648cc86fd1b811c7603484350196369a28fc069086e10d421882f30d1e1a6428f8dd91caa46646df86fd898e338228fc6fd251a01a421b85b7082e034406580e504b607ec28f919902d600b408081f50b5a055412587178e2e36ca28fc6fd251a01a421b85b7082e031406580e504b609ac6e6824b0a3e05541f483eb07de16b46ea8d830cae013c05782831b311bf603484370b6e10c420b80cb01ca096c0fd871d1bde1bf46ec8e55049e0204468471d80d210dc2db84170196096c0fd8ded233205ac016821b0e3a092c709c24f1bc51c7618780830732039402b815501761cac403878f0e3a0da26f6c069086e16dc20b80e51b92093c2d9815485e70bcc6d1c0691a1f49ac6e9808703f621360b58101027e368a179c0e504b601a40fd86e51a1e0bcc304cddb0b77021c8d8816b0042040442680d885e70394687806903f61b942dd82f3244a375c04391b102d61c54080884c85e7039468782dd228216ec12d865b0cbe16b4304824b010201a40fd805705e616dc96a80bb0e4e20543d18ded263237ba6f6c66101ca01a42a983cd0762111a2ddc25b01ca343c32d86610cbe16b4304824b010201a402b836308360e6416e83dd0b6e02ec2dd87270e56205440387a30f1e4d442238ddf1caa0fa404383e29a1f01a421b85b7086a10c420b80cb0c12092c12d81fb1bda343c6ed919902d637040808da9827e36a26f6c0691b4f07ec6d2cdd7233205ac6de81011b3b04fc6d24d0f80d207ec2dd8dd9233205ac6df810117bb04fc6d3495380d210dc2db8431082e032c0fd85bb1bb239546f788d1a33205ac6df80f90ee30a9c97146098c124a343b8484d81e606123b8c0691b9a1da68cc8db3010e07ec0b581010e2f04fc6ce46fba3721c4a304c6fb04b601a40fd860905ba197c32d806506c616b498292411c0a378c0418419049e0ec497985b72615182637d825b00d2032c2188437086a1c5c30486fd0b6e093c3b446fb81ba03a437d47698106105c12d806900ae02ec39588070f1e16ec6ed87990b6646648f68dc08c1301a40fd8dd70c12380238bc06903f637243048de28dfb01a40fd8dd91c0618268f4816a8b7701a42a983cd0a3d16de0cb819b1b8a46646ef451f8106))))) (q (q (q (ReplayFast.packedGroup 6 0x88c043816b005a479c111919900720f74380809d00d2154c921860d24890f7601c821f07ae10dc33143d7a33202740a1818f1b89088e01c81fb04460c4e12f82ec844700e40fd822284a710dc16e409d83f600e407293410ade094c10f9141007201a402b86970d1e37246eb8dcf03fa090c04e87010bae10a42de92df10e247aa129c03904a60bce0fd934084a703942b7821f00d2373c6ec8dc904a610646ed425383fa01a46ec8083007207ec8f58223a4921bf210fc03903f61cc201cc0690072343a0f5c4370621059e20b8421244a38c201cc167007207ac031928d0b76087c0c6914101160f1c03481fb00ae1a3c37086e30d32088c8c791e11bae4904073919902d6020401783e707ca105c21783e90176392433d91df098e1c9c3358e41102a33e43d1854f0891088e04581fb00ae094c111816b26e200bc08083e707ca105c21783e907ae147c17980bb010236cc49d8e0885e71c9c40a87a305e60e643358446844701a40fd80571b9e36bc8e48de101ce10a405d87270e561cbc40a88070fa61e8c3c787f70446389c18483171baa0e4c1b4848d093215ac6ef425380d207ec02b91991b9e47246f080e7085202ec393872b0e5e205440387d30f461e3c3fb82231c4e00bc18483171baa0e4c9a6422380d237842148dcf01ce1b84371842f1bb619ec6ef864b1c81087e218831083d7063401c9141011601a40fd8da502ce00e46ae809d2282022c0fd868f0d3207ac8cc816b005e0f9c111842f1b8237c472d84c7054e07be24c8b9283d7357404e83c700d2015c6f08dcf1b92489c21480e703fa4b7c0f58e27062e37541c993090e1200240f641eb80d2378421483c7244e37248a0868f0d2e175c217821f1bb60f744a7409da28201a40fd805708624d1c713802f062e0b9c6ea8dcf1bae37248e4803b0726039c0fe806d0e26205439380bb0836376a01cc039013a4a3437e808703f605ac08091990c0a00e404e928d0dfa021c0fd816b020246640348553251a0aec033851b0c1a29d204ec18d02ce00e4129926503d6021c0fd816b02024664302803924ca059c12981eb07c60274212931a813b496c10e8083010e07ec0b58101236205b49b8919900ae02ec39388150e36147c1eb809d24ae02641178d84813b020c02b80bb0e56201c3a98727102a1d8c38d821d00d2154c0fe8277232e18fc96391a503de0f3400182a7013a08bc6c041eb80d207ec6f086fd1b9e37646eb8dc9010610940f581970b6e48646d741eb83fa039c04480690aa6015c05d87270e56205440387630ea610e46d782a723a607ac31f81b7062510e60fe80e7011201a421c802d0432087413b866b1bb510e60fd80650265094e01c8253251a182c37e43e380d2154c8cc8143057710e46e342a59c2a37e43068e1e84a7059c01c856f06c61a3c34b85d700d237846e485bd00d216e46e7421f811201a402b80d7043606dc8d281ed0b6e1c241cc8ce08073059c1298311031a059c1298039043e021c8cc81fb02d60404304825302ce1b8437182a50cfe1952152c25303f60aec2b5848d02ce00e410f808723324dc40b58101054a098407c8d5d00ae16b41f181fd0e2e47d404081b90eae37ac3e987390a2636fc15381308a27106417943e382ce0f5e6db813f1b410aee0b382530072087c043919903f605ac080860902ce094c01c821f010e46640fd937102d6040415282611aba1c5c1eb82bb0c090f5e92c8654857706e40408deb08460f5a152c6e10dc648d210fcd5d00d207ec6ec8dd71b92087c2b584b9094e36bc0a38ddc843f01a43328dcd0372154c303860f0106373c0fe80e71aa2015c36a85b71bbe47748d280bb1bd61cac32a88070cc21d4c914919b043e081c35a82a517be146428987fc8073094c0b3831104a60f8c8cc818d02ce4dc404381fb02d6040415d82610c0a0c3c21080831aba021c0fd816b0202466402b80bb0e521cac40b88070dfe1d4c3b480390c1336c409f8d9a8073021c0fd816b020203e48cc80570372004c01c8da11b2e07f4153919a87c7094c0b380691bb20c44187842102ce01a46e7824501ce07ec3708dc903fa0aec1308dcd03720f8c2b585670c12377425584f91b5e376c18282a707320bd45b8460983f6159c2b6856b091a01a402b839d06d22f246ed43e380d237240fe82bb04c237340dc842101060914073855300ae16dc05d91a50e4e16b440a86550ec61e8c33082771bb6081c1cc8447079a2f7a15dc3630d2e1a3c97a425382ce07ec065843504a646640b5810111a2059c06b80cb03f6094c0b5802d043616ec080919900d210dc2db80d1057607d42d683e28b774adc3208df887c718247028e511c2e02048db42bb819607ec0b3825302d604048cc82f305761812179cda91b810aee187841702ce357403484370b6e039402b80d7019607ec129816b005a086c8cc81010e2e020405d872b100e1e3c2a983990c12254c1b485ad258e47345f3425380d210dc2db80e5086a105c06b80571b9e37646ed8ddf1bae09140418155073202ec2d687270cae205433092d282cf01a40fd81671ba649ac043884c82cf059c0fd86e50dc6094c15d928d04ae16ec37e808b07c60f9c9ba87148577094c03481fb05760bcc045914107ce375c017816a85e7059c12981fb05e616ec12a860b810e07ec0b581012332) (ReplayFast.packedGroup 6 0x84403480b91c1101a6034821a83df1b8c3728411054e37046c08dbd07de16f464d408f811e2e520acc5bd1c9236341f78b86811f2e9c1e68b8280d303d403440778d1e1a5c2eb80391ace35f46b9856523f900d694d803480d3008c00d806e806b1a5c347803500d24bf40c9819125ba38cc6f48dfd1c7636e490c860d0bae38c409d85bd02b22f92034c0771ba6065c2db80691b5d01de0c9819125ba36e4034d21904a500d68e486e50dc201a403b92fd03de0c4c01a8e331c76183404792d904e90af615e856a84eb0d8c98b83c8811f10cc13a4035857e447c05b8363057e088c07a803507c60a9c9918dc6806b0afc44f88a116c22da41e7851d057618341e880fd1bee398c6a981b90ad6123415481310e6e1cd43fa88070e0e1d6c3a08013041a056c01a808f043a05b40558d94862707bc03b92fd0d1e00e434b85d707ae35bc7198de91c6238ec02f80f50b7a1834189813a87af1a3c03b86970bae07bc97e8069057e0f5c6f78dbf1cae48b41538b6687af07bc03b92fd00d202dc8e483d6856f0a9c6de8dc705760ada1ebc2bf07ae0f741f1d3231bed0f768fd81b9054e36f46e08dc7057616f4076864687af1a3c34b85d716d22d9c3068df70b66393a111c0391ace358c6c88d7c83df01dc97e80691bfa378c6d982a7013a0d8c97981ee840b102c1db807283df4c545cc409d8d2e1a3c70085d7092e2eaa03bc06900721b94371825b00ee26046e98dd91aca37246d78ddb00be03d415381ef086a0364042809d0e3907be6e48daf054e1a3c34c82531bae131c0f78dde80ef01a403b822300ca0d8c21a92f304090bce15f88e4840b096c37286e3040a03d406c808508220bcc71993171c6a35546c542f3857e228446988dd11924c841e682a71bdd088e34780b723921a648fd82dd04a6105c26382231c6637a47188e391b7238d418784990a3a2e3c55b81e906e207ec3ca422384a60b7415f841723f61b94370858317be4c8411180fd1bde391c72a821f0ee1088e20b851d264237d43cc80fd054e03b45b180bb0e52205c39f81ad02b5081601c8d671ac635bc2b2820480ef096c01c86e50dc635a46fe8e031bc636cc02f80f5054e01dc21a80d9010a22dc457809d88220f3445240779b661a3c34c82531c02131c70484990a3a2e3a034c069013a4bf403b822324320d8c1798e33262e38ec30683c99c721b9437085831c6a15d467f42f3a4320d8c97e82bf05e64c8c95591de85e748641b1931f2651088e34786970bae088c07a806105e638cc6f48e311c7647e42de860d06272f940ab8a31241a01ba179c2bf260e1b9437082110ace15ac255858684230afc97681f91cc501de034809d0446105c0628061016e472434b868f0daa09d42a6921923f6175c1798e331ab637bc723821f1cae0afc2de80bb17b21ca43958817100e08443c7807706d50bce347809d0d2e4724034822304ea48642eb91fb0a9a105c06280b705e637a471881fb1c760c3c2de80bb0c1a1cac09d8be5100e055c3c78a3106d60e2c90742f3a3f6105c0628129057e0c4c1798bdb0c1a03b405d8729102e1cfc3ac932702bd0c4e0de921285e70afc8fd9323082e03140308df7037203b405d8729102e1cfc3ac820d042608741e6919502b6000407d92171b5a3654025923a84eb09d471993391ca909d637086e50b0609d471c93231cc509d628e8275265238ec2ba860d19fd088e01c86970d1e359c6b78d751afa0afc3068bdb0aca48642eb82b71ae5027612d8061016e00e437286e10dc6088c4c08dd91aca376c07a80ed013a0b7406c9219010a1c742c18ddf08220f342ba89168447096c03480610072088c16e921905e635ec07a80d9002e00e46bd806100dd0bce37086e52432160c1b1825b00c200e41798565262e147407a82bf1ca24d2406c42f38dc21b9490c858304b6018401c8bdf057e35bc71a80f50aea252c06c422380d202dc04e81fb043e07e40768798843f03b472841fb81da38d20fcc51d2651070601c80ed1aed02e634b868f1c02175c24b92da80d3380c05c8e0b084a378c02d80391ad203d46e68061016e472403481c10176037c8d38d868383382c2128de300b61cac403878f038248642b58e01091a0c3c24b83708383382c2128e090a3a4caa034ce031c1610946f1805b016e01a405d80ed1c0901a670584251bc6016c01c8d6901ea1cac403878f00d207e418784971c0a0dac1c5838d1bfe01e6024807880d31cb43fa87d10e52205c39f84251bfa1474034855a817300e46b480f500c2096c05c82dd0cbe036400b802700e20dec09a40b99c06381420c8de300b600e46b480b7239210dc21a80b90176038c6c3816b808648ea05cce031c020c3c6e68e090a3a106401c8d6923921ca440b879707a60fac1f78dff1b0e012491d40b7816e092c1248de8816f384c6fe409d886a47ec20b91c901761ca440b873f013902d628e8e2a813b10dc06280610072027405a8d64813b03140308039013a35bc05ac06f003204ca04ec0c500c200e40998019038201bc2b24077871601da034c48d0b6900e601c82f303f6088c045806902d600bc1f3842f07ad01a601c806903f602741898dcc813b087c0348dcf1b9207f411191411bae0f1c04e80b9016a02dc01c805707921c0491391f50e120e646ed43c9879200e2111c03903f6)) (q (ReplayFast.packedGroup 6 0xf3c15d805901761cb43fa877b041a18346f1822d854e2dd2106c1931bee382c15392c283770a9494792a283631b8401a830500d208b46f281bb1c3a016c0d841ef97722eec28e860d1cc502763708035060a01a46ae80390dca02746ba8def1c2a016c17a80eb062606f472a81ef0dca363c0c083d0837b064c03f92b3017630445e0872702ae20543a481b50aea394204ec6e1006a0c14034809d037a08b41348d5d05ea0ad46fb86e10dc619ec1068df0856b1b9437082b503de064c03f80eb00b6109405d872b100e1e3c17a8039056e15ac24682a91ac648648f88d72856f022401c80d7042e08748e842b580721b943708d7d03df010c07882b50ace15ac0f78586856b022428a42698a9a35743728181253e035c2b3856b0ada12340c9807f05ea03ac1348d8502e220d415a4269832601fc02d82b502e2365421282a9017636043959223100e0c3c2de878f06e108b63708035060a01a4116825300721594967422d8dc20c14372818105ea23c417a822d084a06c41e88d92845b398c6ca851d02e227520dec6e1060a35746f281bb1c3e016c0d88e1d056e016c0c9807f1b12037c05d872b100e1e3c94f80d70ad612341548db7243247ca0d8cd5d032601fc28e8c11036606c42ab80bb24ea1f4204ec6e1006a0c1403486e304d20db411681bf00be027404280f101b210cc33d8211057e06f417a866d177908467058e0505ea08363358c22813b00d403486e1060a0db437286e3047a06041eb8367006a01a4370830506da1b940c083d7045a02740dc805b057e35740c9807f0866083440b8729042206f60de8e48841b0afc03f8759264608341108d9487af4ad46c343d182e2277a0dfc0391afa35a430682bf037d0db6152928f17d501a699d806901aa034c32d803524b10d9e3918d8480d300d403483139c060afc70a86e1060a0bd45e041ef80be07ba15bc03904a635aa15ac1b513b227543a683cf250109d639680ba845b1b8401a8305016e094c0afc6e50dc608f40c0815f057e08b41b3851d0e46364a116cd891c3a05c428e89c882bf37e46c38e0902e20bd428e89d4816f00e46b48d6b0aca0afc1b3406982be378c15f80351bca01a402f86e50dc20c1405b80f100860bd45dc851d045a37d2038c38b00e1094e021805f2475057e01a806900be357437286e1060a02dc078804302be08b621b85670ad6161c0f7c4f900e1057e078805b032601fc09d82bf0372088c39488170e7e1d64106821d242207bc0b6815f02b603f499042238422385c72d80eb2551084620c80ed017507be02180f1010a017c372868f0dc61a6490880af02fe483c20580ff07760edc8ce413b8dc21b942c18df91c12381417a851d0aea303a05bc6e1006a0c1437286e30822060405b8437013b159c2b585870956027205bc6e50dc2160c05b82bf042214744e48bd7035e2ee205bc6e10dca160c6fc8d871c1238141f782f50aea2fea034cd5d032601fc01c8d671aee35a46b5805b01de106405d872d0fea1dec15f819300721b94370813b05ea10dc2b3856b2586161c15384ab1ac500d601a803900ee359201ac03500d202da05cce351c661b943718d8b082206041f7817113f502de01c8d6f011f0304066918880ef011c8a1406980ee37bc1118077007235d401a80d3018e069404782bf00d2380a047d2ab1ca901de94d8035011e02dc05c807682b349a491b40b982b202740f782bf25da1a5c34785cf0dc21b8c33a86e51bee371c1538b6701722dac20585e3076e2d72102c0390dca15946bd93291ad208b40c0836d1abd02de03b807f006a0354069865b0cc202dc6f7805b049e0814111cdbf1cb20a9c96842059ca20d8c0c380d5019a069410f8e5525aa02ec39388150f46470c1c583a3075a38fc7298315095e0e0205bd29b011e00d403b807f030e030406680c700721b9437180b7013a07bc15f82231b62359c6f8805901fa010c20c80ed01761ca440b873f02b605b410280ac84470304066803904460a9c8d38d62844706e402d80d301aa197c2d681870dca1b8c05c8b6916c207c420583cf0eae013c3e9872f017607041db911283df03040668039234e35a204ec6e50dc610440c0809d057e02e411182a71be207bc6c242239b8207bc6c0409d9c0a378c6c38db307de05c415389bc811f4a6c01a81a500ee0d8c047809d057e04ec06080cd234d027637086e50b06381498a92211c11023e0d286e506c61b8c2088181011e0afc04e82119b26396c0f7c17107de271a09dc6e10dca160c01c85651af635dc2ba8bd681732da45b083cd16bd027628e8bde811f1b8437285831c0a361c98a8e090aea355a03bc03501aa0b7403b8e331c76023c306929b1bf9023e3478de901aa0b7471d8e310b7a00e46b786970bae1b9409d8be502ae28c4934817e80ef1a3c01a80d505ba1a5c2eb80771bde395c91682b51ca21b9437081a50b0639542ba8d1e80ef00d406a82dd0d1e1a5c2eb8077011e023411680b9013a07bc9918cfc83df0a9c15b82bf1b65027604e82bf11b5056601c8d69057e088a05cc68f0d2e175c6fb8dc71c9e4a5c15385b316cd023e34786970bae1b943718411030202e40478df11b0a0fbc0b88a00811f1b8c372841103de056404740b99bee371c72e8d9525720a9c1f782bf16bd01de01a80d505ba034c06381a500ee) (q (ReplayFast.packedGroup 6 0x1741b8436f80ba0dba0f8c05b03e107b602d81ec8263016409843d381060f4a04dc07d0135027e03e809e88df1aa423744738d5211ca238c6a908e111b6354846c8427020410943d981060f62161c6db0585149e36c85268a471b6429142c78db60b1a162c6db058911ae354846a8c9701848ec4647901e2002320c80f0f790f9640e83e48c1f20743ce460b903a1d7a009c8070025182640387e68c0f201c3994605902a46422ddc8150fe116e63c287768b6f1e143a345b58f0a1cf22b7c7dd0fb515963ee87be8ab71f743da45578ff61fba28fc7fb0f41146e3fd87e28a33209c3f545158efe1eaa289c7d30fed125e3e987e8892b1fd43e84439902e1e1a1f6c8250dbd0f9e41186de87cb206c36f43e390321b7a1f0c8210dbd0f7640f86de87af201434643d190061a32009c70300250bc602d82f0879f018c93843c98d7245ca0e7c6bb039d0e260449152870f02248a340b3810a02ca057c085015d07ce03181f2870b022c1f0438381160f920fbc06303ed07d603181f48437022410d42158112085210bc089042d08660448218870301941c1413380c204ca09cc061027102b604280ac8157021405540b1810a02c209bc061026d04d6030813480e7017c0394165810e05920b4c08702d10db6032838486cf01941c3431380ca0e02034c3c700d10c4601c870485c31ae48b742c1863a44ba15dc04722250ae603190e0856f00e46be42b5807235ea152c0391af109a601c8d76849b00e46ba422d807235ca111c0391ae1087e01c8d6a842300e46b4420f8072359a106c0391ac5081601c8d6083f300e46af41ef807235920f5c0391add06fe74681731cf106c6030888c82d70a8483241678ff61d820afc6f50cfd056637c90ee827713f405dc6bb0d9502e60b8816f1e5502d60328388813b1f4c3be4071849e064c15f919b05c21d4c403877880d300d4952929b017201a404e8035235a09641768b97016e010c0d3918d230e01cc5618071016a34240f492771be102d634b868f0b9d027605c809d130101a605c8981006a096417681a7235a1b940c08069016a056450e40b5806a0bb40d380b480d300e42b28068817300d48d680b70172010c8c6918700e602ec038c043006a096417680d5018e0b948c386e50dc60b7432d83b7050601c205dd2ad0e0102e601a91ad1ba21b9401a8181013a46b412c82ed016e03541728dfb0c1a1c0432d828302b2272410389b2813b00d412c82ed034e46b405a406f8efe1e6a034c03913021b940c08d5f02e2287201ac03500de01a405b406f806a02e4034c0bb013a017c372806f2476030403440bb820249a417340b9a33200e492640b7807235b204ec045010e1b9457f4071881602ba034c185236100d60388dd9006a4a3497e80691bae0c3c21082651ba6373412591c91bb60e5c02e818d01da02ec393872b102a201c3d1878f06d616b432b865f0cc210dc8e18dde80e301c47198035251a37f48e4809d016e38ec30680391ade018c0b580b8816f059c0c48e0f01d64a342dd80691c62017405d872d0fea1f4439488170f2e0c3c6fe8d590dc21b9436a8e35062210dc2c18e390a3a15d41e483d317ae1554303860f07da0ae4160849480e31b8404e8305006a4a340388e151c060bd497240758386078a038c035013a1b8418280b7251a01c40d882bf02be04ec031806f0dca1b8406080c50ad6159c2c384f900e906c637086e30cf608446fc413b827607e415f8e1d05ea07ba0afc6e50dc60114021920d009248dc20989c913960f344e34071806a01a4132809d0dc20c1405b8193251a16ec8e480630622031421b815f027606c402182230e521cac40b88070e7e1d643c792e922fa4a3403481b100c616b4038820f06d63934724851d178902de94680391ad602dc0f581be813b02740fdc03900ee35ba04ec205006a027403b928d007235f49918d68813b027401a825700c600e421b80690cb6197c33085ad041a35bc71981671c6a07ec71880f500ba0c3c1cb836b0f1620543d1844b088e15dc1f58e37045a38ba106c03504ae027421b865f0b5a196c3308069251a47240c9820d1c06394410f8e470496017420d839701761c9c3958815100e1e8c3c7844b25820dba116c0492235083601a8069251a472412b809d086e197c2d6819300ee0832107c4212389083601c8d69038235dc6b9824b0832017418781bb872e480204ec1bb013a38ca0ddc1bb040b00e403b8d74837701dc10241b18dc21b942c1805d1c02393472482bf0aea2352034c435244900d60348dd9006a374c6ae8dcf0dc20c146e98dc9130206c41e792ce8363020c0d8866d1bb506c6075818d00b602ec39388150ec607fc451406980d200d4719807f031206ec92f820d1c46383c6f48e3b0dc20c14371867b1c6a19ac10780892376034c06b81b0841f03ac02d824301761ca440b87591bfa06e4306820f183a2b9a106ce331c72147471c8e3b1c1e1b9437086e30cf638d42c185750cd634020ddce23037602720dec05f008e01ca0ddc4370dc20c1437181b101a648d20d8c6e50dc2159c2b5858709f60aca04ece390a3a1b843728e5f1c6901a603480351aba1b84182809d036237bc70a805b05ea03ac0de8e55034a08b46df41b1813a034c01a80690362069494f86e1060a35740dd824d032601fc17a80eb24c6) (ReplayFast.packedGroup 6 0x21c3d048b7810a021c8ae48a58a7e13cc44648158c9a144c93641778562264440a81771b111e3e05e878e8b6f00a410e801703c505de6a98d010562264440a80c9005207cc1038d8505f214a416586db0d4a22dc42788a51ab6044c6b18545123618b404b83ed0b6e05da6adc085010e356c6704d859aa61ba406480c71aed360640783dc9aa734041588991102a354c6c08d851b130a846aa885c9b0b081c4524d819b02081c42781ad12b9360e376862f03c5360604480871fa2022404382a1027a3e426bec08b010a10426a9c2b1132220546a9885d1aaa35ee10389829af3081c6aa4d7785da0c126aacd5502e23554042808902de3c7a6b9c0c9018e022c6aec2ed0069354e37c8d630196031c2c3858309e615aa452cd53109d2056042808722ba205445285491ab920862998820902b0b2c36d8085010e18b46b988150a8e35d40be86db02262084458894b0d621b0a40acd730c5a0b2c36d86a5010a021c0c18113024635d441088b109d220541ee48218d4a13841f383dd0ab620826bac6a51152249c92a91049ae7021404385290a7214d40c18123124d229616586db0d4a021404388a5122e44144068d7107ba14a429981830246244a6b8c621123535be1e685209adb138c6b5c45308d935a67bf81711e31359e35b91649acb1144268846c9ac7009c00b81269ac3081c1e6906b1fc20a9c8174d5f8b1a081c1e686169abb021404382a10305356e6ac82a71efe05d479a4d59810a021c7c781751e811d2636d8089010e0b1c6e587489aaf18cc11e4d55810a02240438f4302ea3e4247bc8f71185206e11e80c9017a0a3a309c2071036184a0e9c6db0596074a6a9c15712a135462fa85ed10f533860428087183b307467042ad8d620ab247bc2d711ed204e11b828c855b0ab48b3870f1025343e31088b69a131aec3674d01804e031c0994cff819202f414647b18f620f7267ec9b308d533867ca81751e9130760b781711e49303e12b936a8587013c05741d38c42081c1f19233058507460e881d30d450f66210830f06e2392c1ec4bfb8b7a0dba5f3c083084618125f2c5710ab12f7e2f985ed18b12f762f085e70bb6314a5dec06117792f6e2a184f308b245aa5ecc58d0b452f5e02a877097930fbc1f58f26978b0b3c1388782977b019425f4bbb8442026490f92829773064407e815a974f09641444b9784b20baa5cac05500650b7e12581b9054e0b7c0f84b8f885216bc1b54b8381ae03140fa801b00e509ee335827a96cf0674083813496c7129c5b0c43306cd272621689c8904f067c413423984720a4607980ae85170a44061828a96bf1524054818495ff1bcc3764ac38a7e1bb255bc53f100d29d629f848294631bbc3664a1d820205924fdc3430915276634786ec93ab120c4e5c69d0b55272618e8380938f1bbc37643618c5e19fa1abc357003a0d824dec31706b126ce2ad83e692a71bc4376494f8d221b2a49dc34f0911185631083e30a321852478c459090d236e1a4848a91ab1be42be48d18dea161a451c3e10aae185a44fc69d0b56015418c8358911b116424248718dea1bb2426c6f906051f5e3eb8578906b0d248a647b18f6211b2413c25f05d1209621c87a490471bdc3764821901a11b43419166903f0484244481d8b2a164c019481b8a320f8a40cc4e108d60ca420a481784fa4b5a402c52d1009205640690e68ee7059c3b9480f901a459a403c6f90dd9201622985269007097c927480180b61e4c8ff91a9240a00240f647fb8106109430247f7862a0ed418947f59c7a389c18b91168fe31fd40c887f08feb1fd47ea8199204d1fd60cb819303363f5a3f8c1950326400a37dc36b0df601b23f7c0590932198c899813085b705d404c40e78076039c10183ab00d9027612282f524da027416d47eb8a8606123f4c19d020e05922c2c0c50186196a2bfc5850dd215fa3f3c10d02c91f8e0f1829705451f860d385688fbb00bc0818105016a1f6e2df85c50d451f4e2cd86a28fa302140c147bf8a8e1bb23dec321063e1a8a3dac081049646ca3d5c70906b11e862a381808f3b0bf4376479b851a1bdc1814799883a18123cbc1a502650bde8b482f68f2b006488e478f802e44723c5c2f905c51e1e12d82888f0b18c4376477f8a8a1bb23afc1a70ebd1df627a845922e91dee2bb84448ef30c2c1b4477780aa0d623b8c70906b91da629c83ec8ec307b4008836a8ebf099c893475b87e6026a3acc54509091d5e14d86a28ea7030c06082e88e9b08ec3764749a4660f8a3a3c31506b11d06018835a8e7f071c0f1473d848616c4334913b03d91ce624c81308e6f18149ab4735862a02d2399c9a500d91cbe21a872d862a0e02395c04722391ca62d9872786160daa391c7a308891c763f085a28e370d1431a91550b551c5e18a835a87af1c3c1eb4713862a0d72384c31b06321a8a383c1950c091c1637786d28e07011488e41bf854206fa380c05b23491bfe02d91d282ab10840aa46fd80ba1c22038c05b00e11b7e04092868dab10748e1468d8a9a24ea332c24511450aa612782a88cc7108c8f6406d80ae01b230ac6d70c29185e36b86168c271b5c30946118dae1842292c6d90a49148636c85208b471a9c2d1415b80fe056a0aec07f02b9058603f816086d701741b5409980fa02621eac08307a90da602e836886e3)))) (q (q (ReplayFast.packedGroup 6 0x2a5c2f28c5a9c4b44f41cf8e249e933cfc62a85fb15213cfe2fe85f915b53cee62e832d19353cd62ec85ef0bda316a5eecc5517ba313a786c04522313b960e281e29d1701ac5784e638b3200ca1c4c6f70cf50c3618683eb07a5072e0e583889cc3043c1734e5f820e471a72ec2890c660a3a72dc5430dea38c232bc1a305d5195632a80d70cad396612280ef0cda4432412c04f015510e61d083f3007e038c20d830b104a37143c691ff08721e9c19984e3088920961d083f3007e038c26884d7066620942224e5780fe03f40c88e2c9cab134426b84dd1985392e00e831287ef14d41fb4dfd8a92061237dc06100be1bec7258dfd1d45394e2a284889ca314b4229846a8df704f437d4e4f82ea05bc7a845bb8b761932726c3ab07624332725c1490df539260ba80df0135372e2d981ff048603ac4008371001600446e54e478a22143c2a28459091139161d18f049c83019403186bd0ba5387e1cb8e1e8e17440c2a484888df71bec1508e410e160e7c02f8e8e8e170e5c72044498e161122720c06500be39047e283b11d15390615086fa9c7f0194030869d0d22131a37dc05f1c7e1bec1cf8ee68df738fc1cc86fa9c7f019484e805f00ca38ee1d88ee49c731abc8b34e3787560ecc8674e3583721c02719c249243538c631986ec9c5f01a41264e2b9e1a0fc473d4d6b8a5a35aa712c3b10766435270fc3911dfd175634e8691098517462ea86910ba138762a2888c9c37062c78c4e1782ea05bc7a64e158b4e1d5a49dc4590a8a24ea709c63901521052708c5472595383e18783d29c17159c15a4e059c0239940b88e809c0305d40b78e689bff07a47ed46fb80ca017c1cb8ee48007004400186fa9bfb0194030805f072e3a7a6fdc62f0b5537e614183069bdf018402f8dee9bef04bc74d412b825a04ac7164df588a211aa49fce9902823a12455c65b0ba921ae49f88ab03d221aa6f8cee9028a3a6a6f7cdeb1d0e018402f8ded827a3a6a6f5c14302923e12098c1f10eaa04c26f4cea3027a3a3a6f2c0d1019a159a6f1c06100be377e753813d1d25377685085bd21651f563ea91589bb7050c0a48f889bab3a141008f9e9ba70194030805f1fe6050c7724dd180ca018c6e7c5910ba51f563dc87d49b97090c38046fd8dfa07b26e3c19d095e04d26e2c30b071e0da26e0c4450e671ccc3d34db9808636e26dfc049233d2eee00e8025005600c487284868ebb44c41c04745886a0e02390c0c50186197a0adc317070902660e681f280030afc110809902b600040068bba81331d143a1875d0e421b7c001809882c314740b04bbb84822eea6dec3250d4519f612481f08cf319e4373867c9b7303c40394db788620c941c247c98aae1f226d8c045230136be2a185828d171b9c18244678d16119c2d143fd85a60ff26d6c6eb030205fc02580ae9b5716442d549bd8b5601544de43fd8c5a025c1f0851f07f936a619d834d0065369e02780b29b4b426c77683932145368e35d88b09b433adc81f83932081262e112896f9aae25bc4c549878bf61784439496f92de220c2f2897a92df08946ab896f0d72262c4c885fb110525be1128d5702ee22c44b7898710f617d40ee896c92df08944b785ed0bf60774437496f82ee22c4112887d0be207744b74d7b8d7222c24adc6a509d614dc6c0422591ca089444e88b710ba05dc4ad81571af60224043901a9b3b04bc6b647fd8a7604546b242258ffa08944c84d5f822611b2461c61f1abd1ff60bb86f311863674366458b8b161a9c3fe4d9d8d762522684c4fd1a11230e4b288c29adb35b479f83eb1e7535b61f783f1200d230e461848d02ee340406580c9018e0bb42b48d6c9b331ae43664d6d8112021c8129093057e04bc7f14ab7861e38b24b2c9650a9e256a4c1c02903e522c637986cc91530a3418347498d420a8a2dcc9b31ad90fb627d8d08844b089446142c58a823662112cd011ae605dc44e88a911621d2442e8983044a2adc4a542258d4a032404280890052021c2988157052a0b2c36d901b1e8e3f4c11283ed0b720b1415381f32021260e44e88a902ee22c442e829505961a9436d86190dce256c298815707da16e4162893585aa0c0a3a4c89d115205dc458885d130624d41038621052a0b2c0428027002e022429d87491eba05cc0938faa91631e8445b808b011222c42a489171296257410383cd20c90f461e88d9b8ab611aa458c8b7124e22c43588085010e060c08986c3129535c631786ec915322740d688a91ae20b2c35286db0f42211c295910510160f946bac621109d35c6454885d1ae214cc29589249ae315b416586db1aea13846b84d759aea18844954d7185961a9436d808b010a439c40583e50c3218b46b88d8b8a921042687c62d1ae122a616586a50db6343c41887a1115214cc1f3855b0a660214043817d022635b44574d519f2605c479141779a020ac44c881771b16354444e4d998c6235f26c8c61f112935464618d91019200a40f982f903ba36146a84d978a7a14c448a4d519aae0a846ca8d51109536566aa8ce1057e356a6c8cd57010a022411e86371b1b36346c84d9389fe120a6c8cd5112d936362fd85ed10dd36266c488de9b1705dc4428d5711be0ac44c88d898bf6218a6abc08501120a0c6ab4d858542358e042808702f9354e375823c82ef05dc47247a1810a) (q (ReplayFast.packedGroup 6 0x13d444652378bea295291ac37b077945d631884149c930cc48ba8e48a46749bc2224b2d8c561874596522f85660a8a291c6b70a45474e35b8ce88a4704bc29150fda1fa3922291d1d30a4548b687e8bd8a44f340c2968cc4a44b14cc2958cb8a44713dc44652218a92486a8b7c6bb09fa45ba90fc4fd0da12d1e09f8fea968b2d1430d86210c3a2d1a90dc631138d2a362f785f11519474e8e9849c8f9310c46de8e268c231f243085219879a0fd258ec70906b527de4fb8b1ca42f19fc03b83c0a427130426184330acd48461328098986713b426b8c329883139c2688c408fab042c09b45798faa15e2907c273160948368e990dea41710bc71e5207a1ce2e72900c7c30a4547f637982b10da71b3436986bb0a1147ee22b854f22b1469619591a4a3f314e464451f78386174a8fac6e7060d47ce36b8d4aa21b10bc1c250ed8b2231fa639c6bd18e534461bd83c298ff0dec8b94c7386f6174a635cc7f18d51f663ec916696332c64316861f16592c666398621163113661e684d8996b2d545928b3d08a643b2636c01b00620d62635cc6d0a6a14ac6354c6d98da14bc65a4b3f8dae344258dcb3f0c3e188458d4b3f990e18b459f5103a28212f2835ccc509d630fa269c4ef19891336266906b221a134a26cc52d2205133626c91f3099913666558cc309b230da8f9c4cf09ca3102266cc4b099a339a269ccb109a630f28f8c6b10d5a2eaa8f7c43b0fad47b63528d80a3d713742788c40a3d303142b150c58ae615dc86250c3a18615d486447d1810e1f428f3c0d7018a0a328a9d1411c7a454c26351e5869e056a590cb210c3e2d4e3108b2496432d543168ca08faf153c3eb90de963f2c7c30f86210c362c82591cb530c3e18845914b5396a618b464f51e38b2a16443ae51e188b213dc24151df8ba6173c8eec4350625449e31a91269a231b646884c9d8db246925a8d24b07812c7e58f8c9d0c5a2d428ecc31707052c7e3128627163d44ce22c9132a3a719043e34b45a3a6189c3118b44a3a734c43158b508097012c05551d18a9e2e4a899c4f72265473e02580f30155029e2a280a706a21052641d1cf0a5614d464151cf991a14bc681439b875a0e9c1cd90cca39b17d44d551cb8bea2a9a8e4c62f1b55471635e86a2a38710c433c4c85990a14d429b89f8a37b14f44d04c85990a14f451151bba376323429e8a2aa37714d429b8a00a373346429a8c96a30718bc8c150a18c664282502ca050a5614c45034a05996a14dc5024d9b8c560f923f2cd9b0fc9286e29d8a1aa2e315248b851b78cf638f28d9c629066233f250dc52d0a66286a8d3c05506b946962298cfc98ff14b429c853318fd467e57d812f167145a68ca9168a2eb45d43f2519d8a720f828cdc2890cf14656948867ea3274a7433f4cfd8d5233f28c8c50522dd463e02680b2a31b0e146dec3231b7946260f48f5aa3071bbc33a4ce38ba24a1433c4c91899e138467149f78c3a27da33dc0d7018a19ea58ecb1d0c5618a458f4b1d968a18b464849f78c42187c58e467b851219ea4fac9f7230627d429a8a06a30714dc29e8c6c93ef14e4299853b13ed45f602680ac992b187c30e8c94a2eb156c239467b886219ea4d9c9b308e545ce35e85cca2d70ef402483c2a2d310c432f5165899e28527bdc2670cf53db67bd866d1ed945862ff85e715ad45760d689d6903f15141a8881ea2ab1bec48847758eea0b1a8a9c0d50265451e016802f0436035c713512f81a6035489747d78f8a1f5a89ec45f006544ee2fa8aea864b0c9471348198a92202c3d78818a2671aec25e50fd8ab61f92402d0fd100944be10d80311c4d449e1a28daaa23f10c432d511b8b22444a88ac1f30ba1444e35c85cca0e741bc2ba9072a21b13542758c32a20b1184351510388a620148b0846a8fdb045436146478dea160a30bc6470fda185a870c5050af942861418388a137098433c48398df620e2451c6a7114541ae26f84e10996310a451c6d70c3a1634451506584c2196a6e0c0e91b810006122800087fb14f41fe47b583261ed27c4c4311c4d09ee077827a85bf065c16f4be5883a2f923f7c1990fdd1f7621a87dc8e7b07fc39e415581d20552724c61d1f11387e1cf8e1e9c6f0e7c71b4161832a05825fdc42917f52f7e2ed8bde8eb7038c3ad42db807a0b6a36fc6310cfd1b5612586de8d1b03b436a412982521a32332c0eb0cc9198e02e86629b2714fc6c9430d88320c32709c1a102c937e601e8e489bc315247094dd78dee37e25ecc61d17b1371e0838dc69b931bc488a45d780fe020c6ec91411bae02046e6928d1b924d1c6f086970d1e175a813c169005e46c406a8e27033e00d26aec0cf019a00940688e271ab9409635291049cc3068473043ed8de20fb26c8c62d1b21401e36d88e4846710141199007015e006c00e821501ae0e12803c0c3018a085401883848baf16f42eb89789fc710cc25387f69faf10fc2bc4fd58e1a43aa7e8c4ff0af9241e2828501120e0cc447e4fc589ea120a7d5c06706520f0237ec1c303ed000e00186fc9f2b069c2b3467d837219f27c9ca19059a2f527c8c7af08d93e261988bd89f0b3e147c486250c4632427c4cf851a6218a464e4f858c36187c30e8c929eff14fc2424f3f8bde3cfa7aec5ef0bc617e46964f5198ba18fc6314f4d9e9a17842fd8a929e9b) (ReplayFast.packedGroup 6 0x104497392df0ce64724671914b062a441a96fd2df0b2616ac15d831525d6144471252dfa5ce4aa496f52e7817a032414452dfa20e04640c249bd8c5e26f47138593067e16aa954c0bf019e0a224dec3850b2626f2853c5d125520b02811c5ff0bce2b92641c0d7214d227e024918089d713ac374836089d715242a185470a521ba40bd831925ce2cfc2758511250a46ac0f0929b05762e9c31786612122063496f91c90b22452c1ac8315113e26f41738c830ac2408a96fc62f25bd4b9e0bd91ab0a8e152437483190c5e0a840be82e72296472496fc7870ce946ae06991aaa5b70b245814ba78ea62e9a3c3c7210f0d4b6602a85aaa14f0314144417b86321bdc0bd8543214d05ee18c817b0dee151c8534b35a2922cd411082108eb700fc3ad417b863205ec37b90a6a563071410c50a78302061491f92b0979f18bc586c6f70cfd13ae58684df09d22f3c275417b83ba41ac0bd4bcf85961a941358c3b1632081c87a44eb89d62f3a0bdc31903c21bdc8c092d906060c1c13f92db02f615240ec83870a2219848c282ed01aa061c0d38e3d20473ba481190471eee429c83490af215203b402b807f0492108c2ba83ef08914b6e927817ca5b31444150817d259b46641c452499aba06040c2808724ca040491f8053006a35de18b803289d713842754389a59a3a440a18f8a863318bc04283190dee4b646bb88711aba36bc885850d0abe15748ad830524920e2296cc62f0a8e048c3768699091207841a781dd269602ba6bbc3191b72077402686f70c5e35dc3768511054a02dc37b862f0dda0a840a582049aef1bdc2a480af018603040798d76a59b04f40a48ea4a597097c10d5265806200b4173918b01aa466e7138034a2f303049324bc184c607d23e4c2670cbd0c96219838082c7058c0bf431983ba45e40518549009a2f0418c80850c5e455476f85ab0d221a5c20583250f92035c8cd528ba5be2d6a8f2cbef05ae2ed28bcc04d03ba0c648e492e7015d3586173817e97830c6431785930b55221e3108aea87ef0e4478343198c5e0c6437a81dd25150c66027808507ee08745e0888722aa0214027831925b113369658fbc86332f041fb821d22f218bc6dc802f062a0cfc18c8e250586030407987530cfe1ba464184cd05ce05fc15092cd17f1320e35e879697830fdc10e91790b2218bc0278085099214442a3834f068211fc23a82c3017e030c06080c501e61d4c33c867f0dc2085c8f2817f25b600cc76f81070d461aac2e38bc1176a2fbc6a58ca71ac234525e0c6a522ce202c59f821d1642320c1f28b3d85960b3c5e04887869e0d0416180bf03b24b3a307d1071dbe4ba21fbc3f703ba221c0428db90c1e441c08c804f1dbe48ba307c3151c4a2c5a1fbd1790b2218bc0278329010a02342648511069e0d0423a81dd058602fc079867f0dc23b7c35186ab16b6459c405860f16862d545928b3d079a0fda96dc02d05cd45e631792db043a45e437a928b8cfe465494552e982320a8a8bcd2db043a021402781d925d203cc14480af019e0cfc76f917900654ba696d821d009e4ba42888db90cf21c84057833f0e8a3894975cc5d153217a463452e9869e0b0c973c0f325cb1c8433c52e398ba17a454c5227862a3b7a8f5ca6f14f20b5c5444bc389de47aa275c4eb178548969129226a5bf352c1038beea5b7013c04281dd25b603cc0578289067e033c96c4e3b872e38ea96ec4a10952071a96dc1dd0cf2013c04288870e4202bc19f92d9a20e3b7c8bcc119245d40e608c80329dbf0a5c14c80329b031a948f88d80961b2c3426f4ec39dbe40e41018ec29dbf07fc1008ede87f745e401a43f78a6a0fec1fb52d78bd22baa96ac577211d4b4e64683cd1a050fee1fd843b0c3e318a968c16302f94b3e2a390e50066046c24248718a8621c2835c4df09d241aa26fcc6919be137c69352cba5964002966d09105ea41c2965c13f1ded30ce2718c329b1702a46c549538a86254a081c103020a1a8a963d2b92066080476b52c59e9a2a5462c85e918c94b0e374817ea583263443f85e912ed2ece5d982d717d94af608484c2a5772b4c0f48d1ca57307fc1018eb6a56f150c40352b5a56e139c95a52b79806136c5f84ca989d232a295ac4d117e54ace02680aea55f10cc1e14ca989ba32a21edc3db22494ab620883db8fea0f6c8964b0d89d213c45864c3b89d213c461d52ab89e213a461f4b2789d213745934d5f88a614b46af52a98d7a173a952d2a925494a9e95392a989ce134462252a7987e136c65952a59962136c61e479789861e5c25e52a3878645ac88e4cf98d5e33e2950c6b11765221e37d8886a53b0c541b652978bba3502948c5f30bea17b454a528f825e3fda8abc45122ad498e1989262a50f13e446840bb8de213ec05d52818a9a15fa93dd22d1ca149e62a18586a40314144684d5fa4020f8a291c52d08a21adc0978523093a054c3dd817f0f5e357a93bc2b1060549d635c926ea4e3150c935526f8de21414365526b8de214142c35265818a15aa931c32f185d497e2a38484a4bb13546565153a416454a92bc6f722b60c1a92ac4c921cd494e34e845b23bd494635e86a31cc7165c731524d8c620d0c20552458bea2b52921c33d0911490602a835b247b00c40f1523b89aa138459347df8bea2b02292cbd9079a1f7c3e18524a473))) (q (ReplayFast.packedGroup 6 0x39f47598ed3057e0f4c3c691c1177205cc1508e9287a7022c787830f08420dac1cb8f12837f16b4045802b002e0224043842709320f4c7578ecf057e06fc1b8836f06160e2c77e835d226625220dfc08701163abc042878d238206fc5dc43d38b5a021404386630f1a47041ec83d31cd20afc07e816087b3198c3c884950932109c0cb8089010e4bdc75443d38b5a198c8ff8427032e017403d80870496024490280e31d6104ae2d6808b010a01ec04480871ce63bcc7558ecb02563a740488ef88257022c77980851ce61ae40158017025649d48a7835d1c3e3bbc20683f111f504ae06580c70acd02460c880fd061e108424c851d0fde198c1ec878d2382381c0b0815d07a608241058091012a04aa46fc6b90196032401486cd0dde196c88a48b9818e009c09985f10bee23b445c88df121e0b5c09d8e9d025e250a44bc89712fa081c46f487390e624244c84941857e3bc2484c0871d5a0224766808b1e06032c06480c70d7225040bb80c9005207cc75d80871d5a022476680c7004e04cc1718e9f1de20afc6f94873921221ca437c86f0bbe176443d486f92da179443749418d9a1bc4377865b0ace3c2c784860d12a1242606580c90052197c0fa88b59e1616c475d487392ea21cc4b380c7004e17dc2f8890912e645bc09a89411d3e04bc45a49fb8a0627ea9a8c6350b554d3e31989c6a69b1b5c30f853d07c94d2e169853707c94d2637586748cef01dc18344698ca619da020c04108d12cee0778b3a858f081c163534784e64d1616b93438db60b243c152bda57a1e5a9a0c4a705810c8e1918e268ea70b2c3a9474180361d0299fc03103e54ab62a2834f09052cbe0f492ac9497292c1398b2e836b15d40da49bd8a860592021c04313794cf68cd8317006935be22b8d6ea67310dc99353378a8e12227e2c4591f893d1e0ba8f46a66b422c2d9903ca667090c998c5b326194cbe06e806ca1a7098410d4711a1c60b5c388505d8a8a122a82dd0d320b616bc82e50d38b6616c48694f979f2e3ca27c7cf8f1e393e7679781711f393e5e0b88f969f1f05c47c74f4782de3d1a996d32f265a2b6c57685d915c54cbe997933115b2178456b53318bb617b4570532f8bd217d42fd8d2aa65b4cb469b85e51a594cb62ef85f11a814cae2fb8d369307260c06c532985420c1a993c2670cb537c66f8814f02863fda991c53f0b0d4c86015835a8a4b14bc292531f8bea269a98ec19f23613c26784851d1e050c6e18d835aa6331ac43578b929f1b006498c4e85834a04e2307cf8d0c1e3a1259dc247167609ea98dd19f012e2e1c0978c7ca63300bc1ad5317827a3c8a862c6f10b0d430e86290c2a4d303fc9348132a62b475c02380c322394c4e0698132a62310b418e80b4a61b20041b5930b8016004438049d3836606b44e95307a60e305c0d689dea60f06cc0d58a2a8ef70e543bd5305862e4432981c0ff026d4c06132936aa5ff068c09c52fd89d214ec8f6470d8e1a38e297dc419088d487e35d921ea5f3165c1be85d2a5eb1a8434a84c096832cc42718b40a5e713bc2748b28a5e311842615283859a0f92881c2831a671bdc1824c9fa25a440a550c067258d18963128aa0813f34cc3148c9e80df0c3c210805d01060644992929300de487491583d32506055c04f52ed8c6218e414541cd839a07da975c0b5006207da6e2c41b09263712974c421061e0da2709c1071c251ce60cc873888d30c2c1c7846906653e360a481431f05378e0308de30292050c7c652e79fde12648454eeb9ff2050c77552dfa12a16f48454fd78a6a3f5a956c295055549ae1a48dfaa3cb018402f91e4a49b018c030805f1d2a05241508f80a3cb080473f51b78c5e464e1a48daa8feb38f431887f4a24b069c17650e18a82438213dc24704f544162a0926a9d8f15149264a1b8df236ba502ca1b1409185637786de85b7037c16d412b80b204aa04ec18d0139103e36b8614881b103c375840c9d0f011c3c04d9b8d4e366a71bc0532296049a707c299054537b68c986749bd7034c06a865a9ba3021c042818088270214045841287ef38dc1fb8f00993b130c19284c09877108c28e8e0e974f099433b4b358d261a5408849bd81e202ba482c593068216aa000c0e100011f462968c9c8c1f052409e8e988b8f13bc278890489d7171c351447188a611c20bdc1dd02f5137e2d98a9286334794612422183c2183a0bdc4eb044213240bd91c900aa0c640ec8123090a1f443498dd121c90c660bd84eb063237ac8e4862f249221c21fdc185030204644de417ba20a088426484eb063218bc0bd8deb0dea4ab42be417b844205ec18c862f07f6137c37a887103c246dc8c0803503f22e9c59a821e87f708840bd83190c5e37ac37a8871007207848db8c3b23020fec01a824d03f24ac415b8ba70c1a2cd47634deba0d608823a9c207044d19ee6f58ded1d0d088631782210dea05ec18c8753222e449419f867b1c4d1d4e31782210dea05ec18c8871236e00d43a98ba7037a4aa610f8b3503f10886110910589d6048c18c8184a0e3117488350698682116c244422182f6088461281b31a4d3dde35e9104937b021c0194221863226f495892df0542144483490711eee088495452df863213ac0c24d77811635da954ca550bfe2c5a4dec4eb02f60c643178ba719064aa44de80350dda) (q (ReplayFast.packedGroup 6 0x217442480b9076a142c04a848d08424ba48ff87a7035a249c221811510c1210616882d3059a23144b788848b8f005c0138127065201bc36080850056021c2e3851106ba21240ee8847106620b442082cb1aea1f42424ce4f1f3920a600f80850056005c014852910520fec423852f0a5620f41628848905314dc2988d97058a252a05cc08b010a021c05c882902ea3d3a433c4ff11a1219642585f51055218604280871f3605c4796483789d22102418c4e9125520a60458085010e02e47cc47918692272c6c9478f89d224a23aec545069e104a331c3491f89184629f84ff11b515a603789190bea21a2207c4ff1efd0bce6878d9116490b8e47585f510c9082e6c6806e841302f400b911d00de1a94064828d041221b443a887b10c6217c10389870bf20b2c433912710d20f3487b852f0cd2103a104c06f011217ec44b8ec90406418a037c06f132103f61e6861f0c22148206ec6310ce901be03780cb0056009c00b802901fa1d7405a916f09fa04ec37480dd08b2120c1a4886e81bb005c013820900de032c01580fd016a00a43ae813b05c6032406384fd0de6022405e916f0dd2159c3c781f5223a082c4bd88830bca0374761889712be15cc76840fd8d7203f417186cd1b0a03f2171c6e91ba103f6065802b00de0bcc18986b90412031c01380fd09ee1164099921281fb03241e9802903e603f400b82f3017a01cc042808711060374700885c841702f4064828f002e009c09380c7010a022401481dd047a1b9c09981f305c622cc44180dd117103f600b8027024e0bcc05e807307a6031c10480cb005601bc18980c90116021404480290f22082c0ee835d026607cc17188b301fa0a3c331823d081a1b9c6358873225613247248a8d125d03f606480c705c600a40f980270266005c09382e1094e220c06e80fc8417005c05e8073040a032c01583130d72009c01481e323c6082c36686ef0ad1082e35c80c900520a6c0f986a30b9e128c10545698d72032c06480c7003e02f432d856881fb022c04280871d1a3a047328e7f1d263a2421180df02e2016407e87b48fe308041018f9e8f2335543c842f385e60f4e1588d7a85e701bc1bd86b90412032c064802905e6140c3fb83d30dd21b340f98d850192031c1718085004e005c04381270f2230743f888f711411fc60458085081a031c01381351ab6365405c88cf1b3a23223c8c837036621221e9c06f04120dec17983b907a515a64c185ce87a70bcc00b80270a06031c0428029003e00ac1fd8127026a032417181f307a620ac4318d9510c10f4e3c780c9005207cc00b80c7010a007c01583fb019615a41e98ec281bb080406e478f9ae6032405e828f1cba271a1e9c96513a624f2179c0cb0192031c05e801700520b842b4828f223a07cc4418ec312ca2522105c0cb01920b8432d420980de032c015899101760c4c93a80b4837f18e488041bb8d2a1a7c2e640e18c4e2f12048c1431fdd01ee1cf8e4c80df01bc0dd807b10c601ec4c580911b0a20ac43088650192031c16b82e30542338206ec027002e049c042808701c2032406382e31a0220dc419883105ae3f7409f8fa280f70f4c4c5801f018e032c05e80c9130608040df82eb01160224043807b201e40bc816851d11a623a416b88ae80f7262c00f80c7019602f40648983040206fc680808705d61fc402b808b010a01ec1049017202a3d047e7901308460e7c06e84990496482497442099a02262c06480c705d6080c100801f019602f44c1808b05e641447ee904f206a147424c839f051e24048b78938837f032406382eb0112021c818905705e64062048c01f018e032c05e80c91306262c045808500f6009c0448087037e082436686bb026a15ac32f8883040240ac8248fdb20863d548089041209616bc0484209819202f4377828f1542220a0dfc6b9146206fa0ddc8e100de21f4100897f0376015c06580c9018e007c05e808b010a022404389831a0205dc8218f55202241048158fdb01ba00dc210830f0416082472b41bb90fa25fc037820100ae032c06480c7003e02f4045808500f6022404388ef130622f44708d0105c60b5c81690131eae41447ee904f0416082406e8037032203f42108ab682bb234c103895081c7081c46983cd119103866ac816f1f1d01be03780e103ba038a070c0c9017a262c14440959c2e3e5a037c1bb01c6022c042807b0112021c476878f0f2220a445e897f11de3404470890f05ae3aac7658e731de63b6474e8209040e082c0708421061e064407e806f04ea38b41e68743012a05723c8c0e30f1e24244bd80c90196197c01481f50f2222d2484c0c91211243e04480871d9a250475647918b661e42484c5910d72475c2e948ed810a022411286370479237e81d85b3210122ce042808702fa22cc4258d9511b121ce48c891d0bde23ea437c86f12f5038e3c780e28fdf397433a40e381c621cc3f787918192032c32f80c9005207d40458ebd01121e4476285af12e11fbe2d9897a8f233ad43068ec48cc721d44b485f112f906fe06580c91155038e07181bb8192031c176412b88fe0d72071c5ad10e6022c042807b0112021c4c88d0102560f4c3f881bf1cce3a5c7538ea10496109c1878ea300ba038c0dd43d9a3fe0daa1e9c0cb018e159c05d856a837f237c680812b0b5a02140448087037e) (ReplayFast.packedGroup 6 0x3cbc076825109323cc40d381a11e4a3c6c127807f240a47fc0a18e65119a112e1c583bb0e523c9a128cf2d01da106c1e58f1d00b6061c06081431cca233c792819f1e3601fc4698251240a47fc1b7838b037909464698f2d119e3c940d38f310aea106c07683cb1e3a0354128824904863ccc78f8f2111b20e2c1b791ff0f4e112c330906491b3050c46bc2bb1cc9234e1e585b31e39233e796841b01da0f2c78e824f0b660022466c0c1037923260d188bc8e230b2438848c3834a22f60a18f189173035406083b9116b392c03948b382863992457c8af011f023c73244c58cc21312457c14f1e5d228e24c836e914319ac796489da23a399240ac4350169137e10084de84bb10bc798413183e600b409b40ef97ca3cb2006c5ad1e5a097478f808104ae3c841328f3300b208fc077841f0cd62052004c19700b20a9c003920523aa43ec00681f0800f001c0048130912f19b47964895828604cc78c489389723cc2448c41d25dd223e20f8f2c910b0ee4441c1451e5d21f637a867f0dd6234243dc2bb1e4121d602f80f501b121ce3f58e1290df0e64796486d8102092c90247f38e122e523c9d2991e5d1cf621b865a8e6f069409a47018cba3cca326c0c3018a1972304c38d1e4e01241c591808c0303bc336844a864710bc19145bb810238d2289c06d1e5903ae075818f04bd09ee20d8f2c84f303bc796427783163c6425c8b6684bf19a42d881ff04ee02040048f1f0e7a097c10e821684ef090c02d8701245206dc0dc821d070e3c7a036c2470cd603bc20d805d072e16ec036827b03fe3c748c28f25031a09dc5c7830900160c3c72c87371e5615d41f4910d1e6109de2dd806d04f607fc78e91851e4a063433580ef048e09e410e841b00ba47fc902808103963c7a036c06d03fe3c748c282f51e4901b62d78397048e19ac20d806d06d61e4c289864c80db19ac12385af083601b43f9864c80db0c2c7938011000a19ac12380ef0b7609dc10e85af072e269487d860900da07b43008e651e3a167402480748b7716bc123866b083616ec3b148698312466478d48658b7a0c2c2148370814302840c2486390c63c041cc90d090c70e341c98f1090c30144093485f9e8e354242ecc1b17d20b5c5d54853974a306416b8be2909f12b425186a290972c2457d82d71605211e6048c1709c23092420ca550bd22d3a1ffc3ff0f3920f69798b40906f2f247e147338e663f1c1f88f2c8e670fcc1f58f2a81d303a4399882890670c2c5c74831883615dc1ca844a905b00741c0482b87d620a430687a51c0e0f52414c3eb25f520864108e6f03fe39aa410c20104063d4a3f8c1a123611e3e2e3878f0402080c09e8fd88f1f183c0ff813d1d291d763ae81b3035a26623aeca81035626822e3cdd50fe207fc74145b98b72280c27389e48b73136c26889e28b6f2e345e982d7181115a65ea8b9305ae30321fdcbf905a20b244e242f3859e0b444d8422987464352105c4592389082635287828173059c114406f88a2133c236401f8412082c0ee82f3003e02e403742f3803e362403740b9817217ec042808702fa20ac42f8d7910e9082610581dd003e0a8410442e38c6a1d72105c01f041505ae229811508d902e6042808702fa214c44b8d54803f05ac4a8806f0172005c0428029003e00ac1fd854302d625742a49007010e05f4091811310521a9417181dd11ba24ac1798895059616e2171c16b00de25a42fa887482d705ac2db816b0172005c0428029003e00ac1fd8549105201bc1718569010a021c0be81130246005c014801f00560fec2a1854910420b24803861f0b8e187c042808702fa044c09180170052007c01583fb0a9220841648017010a00a400f802b07f6150c803808702fa048c35283e70ab61e3c0d989268f1f044c22984e908d90b8e171878e9043233446488d909d239220b5c8e503ba227405c8017010a00a400f802b07f615240ee82f30a86401c043817d0246044c414806f0d4a0b2c2e3816b122616e448b45c7924a20844a5416b840e022c04483cd010a02e4043816b02f9155e873915f21c50b1600b802903c502e641482c50172171c171878f0aae211c419884b107a213c10382cb079a228a171c06f1aae0b8a2abc841200e01bc35282f307c2155c3c78569105a253446c815d12d120b603785f510da21d446188628f1f01bc44985f510bd171e05c806f035621920aec207088502e605c862f058a07740ae885d0116021c2e38b25112a22141e681571bb206b407188908b8f022c04285c70f1e025c41688dd079a363c0d680e311ad20b60438157040e26040d680e312b91e3e46482071235171e0448087088623240ab8dcd035a038c48b4443811602140448087012e3d8c7a183cd02ae23720aec0850112211c48a888f012e05746c381ad1296038e37a8ac28173009c00b812703ba02e4423888f02ba355205cc2c5002e009c09380bd0116022405c8833107a213c41683cd040e3eb40a4911d1d9d02e604280871aaa02e4071892b1236237444a8115012e055c78d40e381c60f3459242c58c620b14037808b010a104420685450652171c1a284430f1e20dc03788310c3a401c41486a510820f8428d8bd88887022c042840d058a18c420885450b8e022c042840d0716005c01386310822151409382c507d2198403786c1010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c459410d813a3c6c087810d005a35fc0fa410b84263ca403b806d1e41001e0038f1d01de3c640cc802d03ee00340f9400781de3c6400382a702163c92003c2131e52064479985bd01de3c640cc8499033603e42e5800723a9042e0858f2104263ca40c88f330b7a0584001878b1e4505861098f2901de3c6407c825504b23c7c79282a702c21ce20c8c10b1e42096c0c88275805a020424a419182163c842e580ef1e3206641098f290932066c07c91d5262e0a9c4418f24821703bc78c819904263ca402c819b003209e40858e6503223ccc13a9325028a4a541b8cf2f0896460213ac02d0102434c78f41918426144c794410b84f203bc78c819904263ca424c819b03fa16cc400930b06e1027604e8f2502163c842e0800305d902760858f2104ea3c740778f19054e0272085c4251e6603bc78c80270006096c2e5810b084a3ccc0778f19032201fc1098f2900b2066c20b8431086e4c947958f311e5a4a54187849909d60da204ec5c104f200b4380809d09291c0610988648b8309e42128f3304ea3c740778f1904263ca413382611e4a3c7c153827b013910961098f290cfa170413a8f1d01de3c6412c8f25054e172c21245c18b96084c79485c10cfb144c79045c181de3c6413a8f1d084a3c8c15387011e4910961098f29085203bc78c8191033601fc02c9325252a49b48d482751e3a16f437f81f10a260044790836b071601ac46b427584ea108e01681f68843098c0f9409d81de3c6403f8059057e027213ac0ef0426054c13a82650b8109d659a81bb0b9a1a7408842578f163c82109c0ef1e3200641098e65049322148c0421381de22f20b0c7550cf9042e43a88b281df066c07c802f020e3c6c03f80ef04ea084c799825b04ce09841328f211e4a3c7c78e8279057e016c08582491e521b547988f891e56058421191b4849303bc1098f3304ca3c7412482611e3e06e40cd80190186096c79082570b6607b212bc1fd1139092607782131e66099478e805b020e3c6c12d8f2104f209d406b807f033600bc87d84212409042e07782131e66099478e82611e3e096c790827904ce3c9406b81071e36042c0848d7f0b5a1f6c79481ff1199084e07782491e42095412b8f1f1e3a084c3a884250b5a38cc03b82011cc9109607782491e42095c78e805b04ea041c78d807f0336084c21285cb2525084e0838f1b01de092479082591e4a095478f82bf04ae3c740dc80d7033600bc90e82130c1a2322124c10b021200b46bf87431e3a092479485c38b8607da124c7431e3a09e44348e650406041c78d81090216066c016824903ed21a607780c30f291d0e0ff888f00b609e413a81071e3601fc0cd926d0ece1d0c79288a10cc91d0e13c825e84eb041c0c48f1a81df000c07782ed1e4903be0838f1b01f200b407782750e8621bc21b843110d23cc2437c0ef0b96041c78d85c11e3a042c0848027005a35fc43785ad0fb63ca44618495119b064c0cd802f0b76108621088c99c4e3caa461c00303fe080479088751cc921be32f80ee90d33cac0b082bf0929219613d8f288dab12e440a427581de172c0838f1b0326170478e805b00fe042c084819b1afe09d436a8f311e5a106c20c8f291e5612e43ed93108dab107479640ef81de172e0768f2c892b086c78f40ef9e66041c78d81930b823c7402d807f0336172c2128275240a12548ff86d5091a03bc794886517f63c9c1c5889f10de3992077c48d020e3c6c0c984b9095e3cc40778f2e8dab000c09c44258212041c2158429084a3cc47948f2b228a4c422e5c0030b961af409c45cb9e66041c78d81930b823c7402d810b021200640168d7f0d46164410d8f1f0372172c36a821d03c5172e03f819b243a223c94945c38b86172c35142499afe092479984290b5a01fc1cf88692405066e0cd823f0b8300b40f944eb8732182473241f583ea09262e084ea83373c741248f1f047e00b410d4195833206540cd8f191e36397c7924891831e224245ccf290b5e3ca4185841b07160dac8ff87a70cce1a3245acf271e520c2c20d805d01160e2c0768003085e22d479983c100be03d443a87151c86096478e8f1f1e4a16f40c683d910d922d6217800304b621d41e048af886a000c12d801f10e9220e133870180061e2a128c003047e091c43a8f20811f07fc43d4003811e000c1d88f2c80073cb4128841d1e62000c4618e6480073cb412884191e56107479880031e521c0479783b926811c067968251083a3cc40d281451e3109463808e6504a23c940d18f1900063ca406081451e5e0ee40de425184a21c0473280031e52035406088831e3222bc1dc84af1169220e1e58f1d1e5a03b412780031e52002424688b911051c06380807f1e36067445e47019e5a03b412883cb1e3a061c1009309049e232479242518b5a0f2c78e80d501a616c432f8f3280070f2c78e82511e32068c792824f1e5a03b43808e650732106c00185bd119a3cca001c2010005233679682511e3203b40ce8f1b00fe061c1e58f1d00b6068c792824f034a3cc43808e650732224433080d501a616b432e47018e022332394c38d0ef11c06796841b04a23c640ce8f1b00fe061c1e58f1d00b603b40d18f25049e48148ff81a51e620354069838b112219842258f2f091e0dbc5fd85ad0e010946796841b07963c7402d8187028a) (ReplayFast.packedGroup 6 0x9ee08a87b084ef395413b84e909de32aa13cc6e7060109de72a8ce71caa138c65842759a32188c692425f83420b9a12ec863074a3c1a12bc4a708661f82128c459255909261a1905c847f0d24243869d1bf5084e2fa8ab883eb1144198853908d507c61678d9a83db01dc33f41b7a48a34620cdc6e9032f1b9c20541958db21aa46af410d8c72362a085cfd302e23cda074c6e9030902760768798811f4504206407997ba2f7c79a8c6480e315d42ac406d89aa13846014011862a0c4a006c03b074a03a2003c51715d5000e0068e65000e000c44a400d80e216b4047800d00f23c82006cf2d011e01c42d6806d1e520034799801f00be000c20d83970cda004413280d90862027479587a7061e0f62047c0c3011e475c78e408f80da3ca47968397083603d479080db018a030c03885ad003e230c121810b032101c60368f29003e01c478e85b3011e030c06280db01ea230c7908f2d0322090c20d83970217042c70d930c811f01b479480711e3a16cc0068f33003e017c001808f00223c8412d81611e5a0364795841b072e10dc1878f3106d6443c34640119e3a01b400f805f000607fc08680d900223cb2086c1ff00da3ca42d9800d1e6609841338f1f1e4a38cc89c8664811f01b479480711e3a16cc03c88971e4101e60368f29001a3ccc00f805f0006096c0b08f2d01b23cac076841b072e10dc1878f3106d615d48ff87a7088a2f24024c049223901c600693011e6501b6038800d1e6622bc790806d1e5a19b4061804726d63c740ff80790f521d9c0ca82491e3101e6038800d1e6622bc7908f2d0cda09e421a8079070220541c588850d1a224c78c4079862a0c747938f2b074620a2038c0711e3e003479985c5003e001c6bf8f2300be011c0e2803305361ef2038c00d1e6622bc79085c91e3a07fc2d68f2d0cda38cc87d8765032a3c64023824880db003479988af1e4210d400f805f0006036411f826504c2099c78e8f1f1e4a07fc0dc806d0b5a07b487d8765112e1992036c00d1e66099c792818d04c23c7c04088af1e42099478e81ff00b608fc13c8f2d0cda19943b2876321f618141788419083a0a9c7958f311e320c7436a400d803e017c003800d0b5a16c42d78f1d1e520ae478f8f2d01da107c333804703864dac01980c306120c5418e806d1e4e3cac1c5882a80db01cc5c1882c801b3cb40068f2900da3c8415d80711e5e0034794806d1e420e5c33380ed07763c9c07788b923fe3cc43d388b500f101c60388979001a3ca41cb866701da10a402e801f10621e9c28a91ff06d60dbc187848d091e124c7958f311e3204342178251264901c60068f2900da3c8407a83970cce03b4214863d003e000c2e8871500e2023c79383bb1e5e20c43d391ff06d60dbc187848f04ba3caa047c00d1e5218f42e88071003e000c0368f2101ea1c541cb866701da03bc45c91ff1e621e9c217807990523caa038c06d10f5003600680711e4201e431e800d1e5a199c0388f21033610cc7988575032e346c2bf83b9011e2e0c78e41978c7a003479684331e6215d40cb8d1e833710cc7988f2d0aea01e45708acd032f191c075c6f5269101e61bc82ba80e300342168f2b010610cc798818f1e5a15d433380ed082e031431e826b048e19e40388ae110ee0de42248079179101c606280d703fe3c749b583790379003600f805f000e35fc00680771e4207fc78e8f23008e070c019831f0536170a006c01f0006003478e80711e4203d438a4071801a3c740e184211e4a063417a8f2d083e19a4135863d1e5a19e443c88771675003600f8251001a3cc40c780eb1e4a065c79082790cd201c43324197801a3cc40c7842b003e094402f800301ea390c78f85cb0b7503ae215801f000603ac790825910e90036006818904ee3c6a006c01f04a2003479082790cd201c43328f25111e097a038c05b003e017c00387650ec643ec3fd81ed1e5606dc18e80470065003600f805f000603d472188751e3e09647928071054e003478c4071800e000c03882e71e3506560038665238e3c920c8c24308360e5c2d986010f4e47fc87d876082c310c412d8874821b000c0c781891e623c6c21788730ac5042e00385750aee1e4c79840ef88360e34393409d883610dc79886090aea1802008cf291e3a090c076841700da3ccc21b8f3109d60654998400d800e000c0994009831e2f9a003c2131e5209ec00382750b96003478e82131e5203bc78c8059033600640c58143240a39940a291ff06e1001e003800d1e3a084c79480ef1e32066c2e580111e6616f40048f2504b219f2008c007001a3c740778f19033603e413382611e4a3c7c0cb82a71a9d001e2e580ef1e32062c1098f29000e3c94008825904ce3c842898f3280231234086800d1e3a3c8c0038f2504263ca400185b3002207fc12b4011801a3c7404e8f1b01de3c6402c819b005a16ec78f8387104e4a6c10e82ef232e3c82003c2131e5203bc78c848d001a3c740038f31054e042c0088f3304ea10dc2d9819b001a3c7401388c30dfd0046085800d1e3a084c79480ef1e3201640cd85bd021a48148ff90fb0a2607c4790801106d63cb41cc80771cc904360038f310042009c00180831e5610bc8bc80d88217001c798800301ae15aa006c10b084603bc78c82631e4a065c006410b9e5a03bc78c810d1e66)) (q (ReplayFast.packedGroup 6 0x3cf41f99008924b18e488b491d899e138455c48ef95da294c1388a8691d710dc2b548e58a6a46f2391c8eb13fa14dc644470780fe1c1a004c41901da002439147e9833e1f9a3cdcc2b18e20cbc647430991ca273a16dc54f188906e6477912281f7436433490828027337c2718d2680033ed4493892b0fd2408407d807f0546340414c800120de370c94d92851eea419c82281b900b6004c099821781a603040d1879b2355004e01e8061043a076c76f830900261c7c16d400185460a644958001238e423a000c2a305323ed4493892b0fd2408448e89251eea05cc00090672626085a48ec2a3053224ac7da81db0266030488e891c924b249c0268925015524ae4958fb4924f3ed4493892b827a3fd2493c92704a624a68cc817c924f24747da49259f6a03c448ec1491dcd246e5318a6d09c2297248cc08100fa3d82208c6f50a8219fc20880f30815245e24784911ff910be0d0842f05ce00bc71348258d2a1a7c2e7440b8822209420547b18c52162a2e0c6a70c461702128c4f704a1065622981570db606542b987b0922b005c9904913a39a28ba178c43105e1243e74481471f0d24260a28e7e85d30ba412c8f7a91df0c942ea48e591ca277a476c45914e923ae29a853d144d23a66a68af104e63092472c2d71381093e7d9813d1fdd092e127824b2055237634f86950d361a840e8928d21a6173a46dc5450f091ade35b8bb482d714b40b540fd8a8e03f20c8c1ff0321228e21388a28ea718843a941938a5e35ba000c193000121e637c88788e53106c39441618116058246cc5452485235e8df92a891a715144fd474f810a1d3a01bc037265d233e35e92f8919b1bc487048c98d1e1a5c32a85d3086a4504993803490eb10dc16e9141006a01a412d801f06c60c440d38874810f0b9c08090270dca3574043802f2336061412c930e8a471344291486380be3a1a1e8c6a907a11e0695592a48ae3150471444038b26478a1d7c5f322c10ea62b8908e87431bdc8ca439d80a21e020cbc541032e161a1cac04f062e100c1ad426184c2085a1bcc65106f2338a12ec25d10c60e741ca838f1dfd097612e83af07520e8478243afa19a0ebc77d425d84ba433a461c6bb09ee1b2a45ec6330f7d22e616b888e916b04bc80548b38d6a2cba457c6f7050e0d82450c6b92236373c44ec26523ad225e22886af09c214cc8b3880b10121ebc3dc806f027a127244ac3c50e6a0f0a449c5911b9e1734132873c911f0a546b348858d521ec2441c6f924f109ee354827a90f704bc2688f8a897b0dec35e8459097921e62a1858090ef14ec08a8fd500dd21ce37a85410b05097612e90d490df266c2f289ec90d335146a6863f1a9502460488ee090cb3fec0a18eec90670b4c04b853d106343cc115482d8d4e1aa461c482b868a37ea413cc33188230dc26d8caa8257014c0954801a5aa4242261c4c301fe1e5a3fdc12f20011f5e17290908f8f096414680c10e611ea67ed81431d6d1e7e172906c8f33140489f479388b641c23c5c6db052a1ffa3b3c41b088d112e02e844a8ecb135471c44cb899607d23b1cc69189a13546224761a2b634ca3abc4ab16cd1d5613391248ea3008c00a81e28e8710dc3e446718ce619c4376473989563a12393c6f324ed1c5638a89af059226b238ac2cf0596270a380c2d3059a2c0237fc42f05e11b5603292268d671aa44d9467d9dfe0fbc77e46659ada4012016c7bd0625006e00d802d024d190608f81191cc5182602987708b831b6c94145599c4e10321fcc2d717f1060e028804d03050416082913c87eb18a430f8d3481fb0fd407e853f0b820fe407e853f09ee15622ddc2a30d2a1b322acc1ad19d10fe607e85450a7e0fe429f83f501fa15642dd85c1835a349a2ddc503035a31322acc55901fa14fc29484c90b76170496445c3853204da2e0c5c10a9e170c68f45cb8f7a0db22e1c5eb15a9170622b8d6f0f8e190435981ad1a3d16ee07e847b0a7e1bac6d581ad1a3217dc56a455981fa14fc2ac43f581fa14fc1fa8559835a34821fac0fd07ea14fc2a281ad25a50fd629f854501fa0fd41fc861f167e14a42648559189a13d467486af23da14fc1698b4303ba06da2acc1ad01f9125654c85f518ad0fe60d68c8c87eb0fd42a2847b07f217cc64b43f98a8a1bac2f385ab0b22326a1fac47b099206b429f83f50be634621fac53f07ea10f469291c90bce347a1fac61f0a7e14a424a83f507f20cb404b8d1903ba2d0a24ac79f101a481a07eca3b0ab2290424a8a2f0b1a03f42f989f281fb14fc2a28a0114420f3451585290dd21bac26484f51432115c2a787d701fa10fc31e8675147d125629f8559148215145008a21079a28ac29486eb0b7627cc27a9193143228dc22b854f0b1e125407e45bb8ab229042ff89aa8ab315145008a21079a14fc51585290992140c27b89f323de286228bc27104da2bba289c7570d9913ae27585d90bc62a42275ca930bde2b5a03cc0791eba13ac2f985e71a5513ae7ae8d370b3a3d7494b449b8062086224ac4d50d5e115c86f854f0f8e19042d7849a889720cc2149208885b011c8c0442b8db60b348f644258a8a486a211c6310dea43ba210c6f70c660a0c33f441786a2394a1ecc6e908290e1e27c8d1086e30dec6e742f586f645ac88e8d1085e30c5c713427b8a7609ea15cc53b13cd) (q (ReplayFast.packedGroup 6 0x21468cc817e908b048c350922e908703cc0584015802a25c241fc01512810e7600a839c8f2700543c94105802a0412417c01524a1190600a86408ec300543b047f3802a1fca40ec0151039205e00a8d76844300541104813802a4b3a407c0151dbd1f6600a92568f8b00546d4476f802a205a3afc0150ebd1d9600a915a8ea3005489446fb802a441a36cc0152211036600a80d88067005401946ab802a43922dec01521d10aae6328c2f055616f462546838d5e133c40742f385e627441698b048cfb0cc44f0462b99fa1a0c8f645bd887e43422b7c6b123d9158e055801d22591486315861d16250ae629682b889d717d42ed8a9288c717c427543338dae318a155cc3d24c63152153c4eb15290a2631a9116826b1b6487f412d867a1dba068c015023e40e2031c6f50ce9018607f813480bf19f473a40158512005415886fb1222034414480150de634246bd806300c2017c43587a881a322fc0978015051235ec4bb887f00c601846ff40cf86160cca066c6891f2101be31a8158802b005443f4065a13e411c2de90b0804b1ba418340238df20c1a00ad15500ca008c012896109aa123400a806f019a142c4568061025e04b47fb40cd92c2151c0d6884480df1d9440487b90a9e115c0d69159112e20bc2a388a680cb008c2468015004a258406880cd00c222ec26b812f12aa158c2a7900d0a1611f46f14023931a00540128961128e22fc358902510161ebc3e280230a9a118a011c4ef0a521f640d688590a92151c490893312b2114c72883eb0a41008637b8d70802b017c010806300ca0f041a48015265a174406880cf0cb5005614486f71aba00540118e3103c50086037802512c20a9c155856f0042018402f813d1d4500860108015024e15d46f1456f82920aae03782a700420054093802512c2018c02f856f05563ea42ba8fa48adf3a4c2ba8e8e8557008400a812702864792153c0251bc901be45f806f019e0334176806100c6017c3d48091054e204a037c02500de142c15584639c7e390496042ab804a258403784c90a9a263415588be85b30bec37642ab8d6224cc29990e7102215bc1448d5d019e0334030805f05da238c15588230f3a26247eb82a11242183c5af826f11350aae36d82891aba186437391ed060a0b2c44d8283037e26247eb892083cf18c441140bf852a079c16c82aa80df018402f8df1004a258409684ef09c624c2012c06f004a1084144402580ca017c0128021002a210c294853f0a8615044f38127099213e42bd84630ea20f0419485a7017e37bc6ae829b0d461aac8b3880b0f5e214458c883e90a339446fa8936907f20fc21588ca817f22ec4a2812f017d210e03782890df2357400a80231b0520e6150874d0fd501be03788be88ab114c13d406f80de15344f384c909f213fc4c686b121ce20243dc894722ae24ca096c06100be05aa037c12d05121be40378bbd08aa20e44a24455977a018402f894709ba05ae150838880df132427c84ff08aa439c40587af00de248c1448a1b108605ac49b406f8992439c40587af09fe0a2437c85fb125a01bc6d7885088ab13e44a2812f08a9215608a8f8088ab13fc05fc93105121be406680bf00c2008400a8a1b0b06215409389bd0a8204540568d68825b018c030805f13ce13e422a812d10f62512096c4ff09f213241c5806300c2017c873812d10f704bc7ed881384023a6a22ac2890df2357406780bf0af60c1c40986ec825b202c3d78061124621ec09684551ba504b6096818f1ff121ee030805f022619ea22ac56d00c2017c775842708a90f4622883d090f313446fa4839851221e442a8061004200544e18931024e045443d4555968e3ec2144c05f017e033c43f85550512018c4f282a10b8e0184307813d03fe49323bcd14f0a021a4c7bf455591e606cc4b081ab0aaa18cc6ae806500be009400a80e310e2108c41c83c103ba0d7a2aac87f0aaa07744b587790bea26123bcc7790df62434032805f0a0a0f0a3e7c17510411de647981b312c11556479887f04e6017c06780bf051e279403082a10c1d11566b585550f9e47fc3bc836908aa11ba501c0af02f927ee2d885b3218127b60918974925f24bc80146378c6e254a4d7c4991fd51c36267870d0a7626ba4f3c06500be0f0a4f2c05f00c223cc06780cd13ca0bac04849e5917e0b5c47149d582461d2499b49c78d721b3a4e1c53f1fa126ce29f857c935f133c6fa49ad925e4002433c53f10cd266616582cd1369261e4c389991a5a17dc62d49998bd6177c62a4987952e2b6c2ee8ae283771a7c34a869b0d42174c90881ba930701543f1498185960b344d8497d884225a24bdc3490a061b2c37386e913a925d62a3848a92e71a443498503106901be29d811500dd25c60818479073925be91d8b37099e2ca24b6c6670cda421a231c53f08c525a64b492911e92314c2ff8ad892d325a4632932b15d925a679f8f490be22a5a114c3910451259e03e80831e9d00262ba800892cb2d644afc26d184510a68bc857e86df10a41b7495d84da09cc5ab49518d4e1aa4666494d810201f40418f6284e309cc1388992929718cc0af4949a282065a4a1c4ff0a7e122a4a0d0e5091124f607e84889273124c248907e925f24bc24c8491217924be85f8493219124ae2478ff2832b0b340ca492789c22ac2332cd6d0cca) (ReplayFast.packedGroup 6 0x1b040bd86a5106518b63168b0b0c3e2c4a316c6210c5a30b2419c33316f22bcc4dd8b770c4220cc1358bce95b7194433c4a73a2ce202c1998c4d13e64d2c58b45218a422c3c3108c50949b18e43bf45f9a2f2160a1fec3fd0bf129162c88be687fb133c1fe407b80f6387c7228efa92b738ec773839f21390ff617983fd092a221e37a853f0c5e24148e4801f03b21bb4234896b0d1e22945a547d191ae0c121fec3fd0d621254179859117ce1b040bd85ff167e2c844d58ad514f22954165895a87fb125417991c9065216445f386c102f61a945c38b9d13822bec5d7843b0dae0ff2315c2b304410bce179862b0eef2f24633470d822a000a315c2f30bf317e42ff8aee88d737ac176433f8a7614e44fe42f3892a07741798ab50bfe30fa179c4e9092a0cfc360817b08d60bcc2ff8b8288d7125419f850723920ca4360817b08d617fc386446ba632459c40587af08d614ec4d5450783b2472402a801f0b221af46198adb05ca4cf435184610fe511ae283868908d5141e3158df5149a188455e44e5910e295219fc4e5099e0cfc61f44cf83ba125219fc4e50a0e133c62284950c5e1bdc0ec846923921b040bd8591119e30d43bb833f20d5141e24a84e523920ca4360817b0a0e1c32293c2950a4d1c36622870d13e5141e24a862f0dee076423491c9166e01542c8801f0d7a1f444678c3518661bec71384610d46083c71781ff043d139627285ff156913962ff84e50fa21bdc24a91c900aa1b043178b3703b211a45a585070d1e05641ac83150a1a3892283c6f70a0e38942e28674932f0d644c9c3151c4911a6942846903e51f4621084950b221af456d91c900aa0ca4360817b186e1f44619833f0f560d6499e9185119d0cfe317833f1c4e10423e8c495167e472419486c102f6281457586b10fa2264c8f6862114a9264e16682cb13251f46522899714e6188416987d0986f29a45218a570c420b2c3e88a6096931bd436f4557983234d45a48be3040e155a61ac65106fe1742619c01f03760df4407473781fe1cda605c487107e14fc2874b438b4e2d0a602c33f26a1300e081812695c32abc2f48cd08c872b842f485e10c852fee026805103092d2e2c88dcf062a477a570cb4b15c12d3e41583450b262d3a5f3c34f26a12f962c9845b22992d2e30d862716952f7e36b8d3e97bb2f74660853518e92f7629991f897b31b5c6a44bd589d213bc6604bcb88ba1bea5e4c5fb15312f168a083bc955f2abc2f08ab0955313a426e8aa8933f2a6c29e899e924f14e44ce4715978a249c2f087151599249e4938ad0978b17ec2f48d1b09c233425dec6d715d5294652885fb0bd233442998d1a9773007c37d4a5194a217845668533155d294656885331561190e3218a50969b2b942f08aee95c334f43108b4c95032a043608f4d152a17a462c4a818bfe17e42f38ae0923b24745404bb78b0a173a449cfe311252e561f88a8a972726ac2f48a36971f059c3d94b5380320d544bbc905003e16ac34e86970d2225da12ac6d707ca4d345a94095812a0e7c1cb8e011d1d046e08d9336842b085412a909a970726ac1688a8896fb007c3e2881d0b55205640a867496e313a42778cbd0bd22aaa503c6a509c2133c503883318f52d5e3708e2f06c12c6e1db93151b9d135666284d5196501b60368c0b099e301258ccb1b09c22c62503d165140d2d3e20685591906470a5a3c0ab1b864b924d8c9b10c5a27823bbc7771bf52d0e23a86a2968345f411e49cb869e272c95645958b2a25aa59dc54f1a3d2cde15d8bce8373164c0dc4b35a0464b8a597c4dd09d232b2021cda700860f12594c53923d92bf637a89850c6245a4208476f803e18cc3b7867e8e2b138455745f38e2a17cc16682d315f92c96018801d03c52a465a782cb17d124364868add0bd234ba486c5db0bea2b92275c4ef036d0ebe1d784eb075e24345484b058dee007c4c286df0ca21d9256dc65106fe173256cc6f7003e1d9423480d88ac718c42b1841095af14cc29c8a9c958703048f44ab78d461b942424aa186960f14022848a951b4c541e043f587ea325a543cab50bea333a109c213150217d492e8cba95032aa426a8aaa8427324426784e1042529b659e8a31a46e2d224f4d33d006a0f0412987f493cf2a242fa8c1893cb1abc3efc7df19d9270e34e8597137b25ac242498d8c820a8a4b5c12512d517ce1688714892b12542ff85f315b9262655385f5192d261637a80dc92ef0e74244495992b217b42fa8aee92e313bc26e8ce492d70474019427b88a209ea4b0c6d71a69256669c85fb15b9255608291c488bf117c4174947892a31a2476c4f311d9251637a89418a82161a49bc9f303562fe2499c023109a1cc40d38a1a9263048c4228f7e925b06cc62649238df20c1215cc2b913c614ec2988c3487f3248c5b8892307f22eda491cbcb05ae2df2490d00102863bda293c2070a4d1dd623e82a28c2f081c30b4527879a115c0ab87750a4d244602a86aa921b17a462748f388b220ba17bc2f71171238e3558484919727c427789e8917f122445dc45d08b6076c456c1d50065229e0dd82a291373e343f94897830a013c11c487f8a8e06121f8c3f110f721ec1f783eb1ee121ee84b83f31ee5017e02f8e2b07d60fcc73c43f19eea42941f8909890d7096c1824711840e1c4242cc29b1305)))) (q (q (ReplayFast.packedGroup 6 0x1b423491bb069911a6318877d0a8a0d0c763841526222d4211fc01f0c5e49ac4828595047d10ae309848884ab0954169884084ab2c848f88d8104aa4b5c5ef40a780da2dc4053806d05e6067c2158b4f009a2d1a053c0a700da2dc2053c06d014e10ae4fa834da3e2459c4058b3f0d4a2e4c590842b07ca0b4c581419f80da2432055c7e9033e287415140a780da1bdc17986310dbe19d46f68431121a0d146e1840c80db0bcc036886705e602ac03685470d82007c05384c9110e048c1a6848503e221121bcc54703d90d364ba82c310fd0bae15982dd82462754113c2a3036f0d2c19c880e814f01b4055854705e6048c91c9319236e029c4fb8b3f05d606dc8f68535239646e20f6c6bd06f613d422c84c32471029e055806d0c620bcc1a19171014e3b1c88e822680db02ac17981ed0c5e449c1bc91c906760e14036815f00ee4a145ab887080db07b4179912718d601b20f6c34d00da02ac17981ed150e14e44c441ed83da0b72208c411170214e45c444118a6a14cc5bf434d80da06dc2998a868413085c18181a7098d01b6055806d0a861bd4104862f06c2018c6d7928510ea1bb2104c0ab00da150c10484c911a1082617980ab00da1c3410482dd13ee1b0415982e51236424427c89e506990b7637a8985128a1b7c32884f9235615ac6d7420980da02ac1798a1b0a9a150c94389e50e1a1a945188a870fbe1fd42288777025e0a5424e87bb0f82182c3d787ff0e1e37d4157859f15ba34d40ff875283db286c37a8631130a1b7c8808b050ca221d40d385c913d1074e35092bc81bb034440782a280db0b7406e8b3f03a62c640f6850700da24744b782cf04da08242ab896087432cf496d8b0883a70b7406e80ab05e61b0400f81d323920cec31541d3967e27dc48d81d30d620d3617591ec85eb069c0d184be85bb037405582f3003e07c416e862f06f2472456c833b0586076437d80d125a10b7616e82eb94620b2c3fa42dd803e07c459f80dd13ee0bcc3bb82f50add07c606180c1018a0bb43b041ed906606da06ec0dd05e6449c53680dd05e6449c48d81d313ce07b40db41d38d4a18b449b89bb03a60b2c34284ea83db2a1c27081f081bb18c405582f30dee0e8406e86df0ca244040f691ad233600c41ba81f305b907b603b80b68217042c50985391401042e29d853d18f102ae085852905e602ac8db81ed0c620d0c76384152496089e8a083c0815702ac085852905e6089c317912706f247244fa86f502be46548d582eb267a35c2113c10b122614ec543413590c2244a055c2f3021604d48db80ab03db219c64285f502cf239454e8537133904d637b810b0a520bcc3608135124e17d40b3862f06f247246b88bcf03da4cf48d680b682cf059c637853d1411059e29d853913f104d637b80dd0dbe194414384111409042e08585f305e613948938b210216141c98c8379236e18bc59f816702be46ac09a91ec82cf4c64360884723da20f426a891d04da281a09ac4c90ad615fa085c2f309ca472431781d9065246dc37b846906e2042c09a8b2705a60b2c4e741358dba4c648b3880b1f261ebc6fa8a1308562f4a085c4e505e646dc893801f23920ca41a6833b06f20e1431788af15b2076437b846906e219d44078da70d821a9408582a1223a1f740af8b5704d6059c2648ca90afe4a8c2a687db089e2c8426e813519ea0f3463e416782ce26dc51d8a13139e28643a98b8f1be9059e26c85271642045400184730f661eb40b387c302e232d404b8227179a081c65047dd8a1609dc2a582a51045042e0ec862f01a64a7c17988af003e203c5be86c105464474089810101fe02dc3ee8a4502be4a8c13584c9021626dc4e08a3b1402273c50c8a21040e04bc1e68fe082172c8426c810b08e6149e5e98c791666336465985271971042e3d981670216467c98d822a89b32dbc5d78b87171a2e640ab84d8948b09dc457850b054a1f74951455785ae16dc2708be083e31ac459f91ed21ce202c2ab81f10c3a2d524b0c5b709c22e72423c6c116ea1ac442391ec9237214c2fa89e70fea0b5c53744e5922613940d589e68d871b0c151486193ce06bc0db47f594f217d45f144eb8e1a1b0431689370c422e948f685f51235139648987f509ca0bcc43382f309ca02ac4fb870d0eee1ac427591ec89cb13943fac2d314611b0e8d0886089cb1ddc35887f512c213942fa81150d86341a3fac70d0eee0bcc35283e510161fd4522815f0dd649544684a458d620a1c8f684c925460dec59785f509ba2b023fac70d0eee1ac417991a123da132410986bd06f61e5c34e8563a3ee16f2208c63108221fd42b1887285eb132417a82129377295c2fa8b6481571bdc31886df01ba15141a18ec7050e19447138415003a02aa4cfc331180125de36b8bae92c32cb459586211991249e4cf853b124d0dc635e8370926f2bd42fa8a42910f0d0c5e28ec686bf45ac0dd92350e120d7a419c4e1150d1dde53785f517491c3636b913b12c118b65d085f514d10bce1798b348c2f0a5430b4613823a25da267c0970e19125631e861284ab1a948b3825510150bce26782f287fb151c091906917961212179c3fd0eee0ff4360849502f624dc179849523920d5400f81d90d5618bc482896b101e0ff4522862d0d8205ec2c886a5110e20cc3588a7309921d8c35e8ab69067) (q (ReplayFast.packedGroup 6 0x3342fd85ed15b9034606685fb177a0ab417980d123261bac3318349224e03342f085fb05d604d400f81e107ea076435584e10992059c2fd84e4855b0ab41afc0cd0bf62ef2156c2f301a2449c06685fb026a0ab456b8aab0a6a2a6a156c2f3019a17842fd82eb026a1a941f2880b0ade13a48128aaa81a303342fd85e115be1b5c17980a705d604d456686b1003e13bc06891ed069214dc1fa82ac85d7186c56f912705d504d61af82f3026a0cfe00f83490c22364c08e821388b61bea09ac0cd0bf6084c5de8134842717ec05382f315520a442748aae826b03342fd82f30ade04d48938ab50a722a9a09ac5fb014e2d32068ca510e2a47b2066c0a705e60334068846f04260cfc1bc8cf90269084e358813588de03340688547014e0bcc00f8123026a3e145a28343117d04d617980a7019a03441b1846f0a8e048c91c897109ba084c36b91ed0a5604d2237c01f019a0344179834907eb048c3c9933686c7034406682f30d820c7e27f888312610a16017813681a3033405380d10a0e0a1426e86b10dae13a418f82130a6640941b191ed0c322d1426a80a91032114c682431f819a029c360932d05e6007c18f855909f20dec1c392a301e216143f5864122e50d8e26e86d7014e0a143588f851652165218fc0a709d20a1417980cd21ce204439d88090f72202c3d786b10d824cb4228812f093a127c2a683630376286c15982a3022611bc7d58150826b34142fa8ac481a3029c1798135224e03445ea8bdd014e0d7c0ee8bd923da029c5ec82f30d4a1a043588cf9175a2bdc5b5849521d90a4627c90ed06f61614951427d97f608d611a829081a3029c95082f3026a449c2c880cd003e1b041af81e109d62f6406882b30546076408c8b7d0dc625541fa91ed194a14e466e40d1819a1be406884c924f1034606686f9014e007c17980d1026b029c570827d08e613a435886d706be04d452891ec826b11cc36b80a704fa1ac427480cd05e6007c360835f23da14e409a834526a218d434b859302b218aa068c54301a2201c6d5868f1636286c44982a481a307640f081dd224e16a4068831e8857043c0f686fa81a30a8499480d1109a096414680f506ea0f0218fc7eb015e08e406180c105da1a2a0f6c031063e16f209acaa30bd23262066c1ed019a029c179834903b2078400f86ab1b2610ac27084f519f213241af813523da1b5c239442b8a521c8c31a842a89c30d2424388350b2625aa239c0a715ce17a469e413585e60d240f0801f03b21aac6c9835f014e164489388350e46132427040cd83da0d7c05382f3254203345078a39055a13a436b9127026a47b2066c0a7254207b41af847315c214ec274811525fa03348b3447383da0d7c05382f3224e11cc23483f488e7029c09a92a109c111a61b8889d21d90d7e05382f306be0774321435fa24e077458f40cd819a202a0f6c0a706be11cc2ab80a709ba1b0499682f30d4a14fc0f6855921d6202c9a684690b2b2a8c2fa8c928ab32afc2fa8cea8aaf029c14284dd0dae1ac4109853709de47b426a8d388a4f4bfc18144bd89ea12f2239c0a70a4e0d7c28384e9014e0a143588115014e439c3f6880b0f5e11b4239868923da16846824527814e0d7c29d8507999617d455844eb803e1362272c6a507ba203471c91ed0d62297a270cbd923d9084e1098d1689bb029c69885f515cd13660dd8375101d135605385f50c3a2b9a156c2ad0bc217ec4d1446989fe0d0c4a483bc87eb13742748cae86bf4c7c51643478c6a272a19fcba30bb62ea209ac33f02690bae30d8624855b269c2f48a3284fb09f45354285974617d4535427d8bd22ea2109c5f515a107ee7f781471dc104d663a853d141d029e01080a707e9046e27a88f0814f029c01082f30d82007c21082eb05e60084053811b0ca610840ea81f30c66464c109867312360b9409a81fb0a7e01dc770903d04021d720fdc1fb1c6104d601084210269084e053802105e610840ea811b0ca607cc31991930d82252c159891b05ca41b481e81ff0eb9046e21086c1003e49f433c827d01320754671837512d648ba04cc6a10d2a026441240a7814e0bcc08d80211bc20d1c19b84210d82007c0ea8212814f00841fa802103ba046c360842105ca246c053819f9cb60acc71140a7823600840ee842103b60754360801f033e0f3c05388cf04270acc06e419f8042108417981dd12362cfc319867f0dc2084c3bb8a8718d6279c3fa86b121ce0b2414a880b23da0ab43d7819f027a11ca09ac6c10565046e08d8021050a252c21081dd0269084e26482130d7a0dec1af43f583ba24320cfc5a107e9046e01081dd0236244c54388770fbd029e36082b30426142c053411b80420774486802105e61b041bd81bb08420acc15181db223a049c07f86c10566246c1728090814f246c3eb406d868a20ac36f8dc30b261562010c06d014e067c317846905e6029c0cf811b00422c846358b3f00da2dc46c08a910bd2131e52a82cb14f1046e317801f0a8e49ac1a48b530d3a046c40e44698dea018c0af8ded086e286c3c3434d8d3e0a5c14c82558f8a37ea010c19f014e0bcc360801f0a9220ac34b8593004218aa085c7430cf1029e17980a7033e18bc3c8806d15fa042c37a80631bda10dc5c9857f0992095211fc4e919a5029e05382f3033e08fc26482f3014e) (ReplayFast.packedGroup 6 0x57648588fb118e222c41d815d120102ae05581cf08da029c23141cf815613240e7850c8ce748f41ae4663882a38f2321d285230a0c02312c02f003a049a055c0a70155158e4c9835c85bf3b447608ea505be3bda235c7bd226200b21b1c26708d50656354819485b7312416d8c4c826339d473d838d1ced026646b8300802302ac14086250a7e04c4264809900220a842454011899214fc21688d51c4a10cc00842f38d3a1a4c2b1413181560a04312853f013204c400f896903b207841794131885a0d8c34c868f0d2e1a6c81382a504d235cc23f8969072e0d0411686fb06da0c4c8ef811101ae04c21b1c53f0df20d8c18a83130c8310cc2c143638df214fc37685a90a7e10b437c86ed06c61904878823b046e24542c180f7060a1d7c8c285d08c83015429f86f900ea17442c1933910d61cf21b1c29b085a1be432090f10d7e0d8a320c0551c4a11d40f186bf038d18ae1348223071a08b204cc42d016e189437c895b0132176e2ed83b107463b8a04cd29d062a0c4c8ee80d7086626cc23f8099054504d623f833d0269189631284db89da136c673460da15a429430690668c4b143c21686250c560d1c79f462ba1ba3a2c78844eb8c6a1dfa1b3c0d70c550a06140836689333d4463343678c160ac46bd865518ce3d4462282b106f23fec39384eb0bda42cc1b38499214518ae06288a88c1714042364281856235ec39382b10de617b41b383070b7a0a040de895a89bf25ac15140aba54e182c055850d09be310c4f88c3d022a18ac31f8b7b025e0a847c5462b8a1a14ee6218379251e2dea26fc60b0156143426f8cdf0c7e33ec30d84510a7604bc315463f9d0a15fa315caf10f9636c47c58115148114ee4df81150a762db22e4caa5079a2b1a26fc60b015628f467b8cdb022a1ff43db85b517622bb4097806b02a102ae15880ab0b9235ec45886551ea21a541518051024e00bc1b690a3085a1bf477684df2095172605582b106f235ec89088b10caa1a3c34a82a3085a0144093802f06da17241ac806f025517266d285c90c7e184e678812f175517267f883911fe502ae63386f901562afc2e485f719d5172615886f90b9102ae51f82b106f21c9c18380ab04b2006c6d881f30f5235ec32a886515de16c40358df71751182e41386130562194c32186410c56182a329c9f1035a312a305ca2915a6182c3fe811500d61edc2da81508c8728440d68cc28c83339c0d68a168c4b348c0d68a3c8c27184c63486250c26142441390a90882349a316cd270c5706b452046259a9a184e28491208c1704bc5cd45f5840e2cc22f9c43b194517b606b923089d7069c92387e081571bcc39380ab060d0bae60f82eb09d51706151805122310bae6a582b105d6132489042eb85621bcc68482eb06f23fdc5d7812f19e90bae6a48a3b056235ec3798d090a0a140c2e482ea8adf428c2d9904a85d715bc3938cd905d60b5469f81150bda34d42e08bea8bdb2e445b484510a75170629d85c108a21db44598abc8a7714ec36d82cd110902ae0558dc310bd17a61c9902889d7307c2758d4b099211b22cec3f1185913ae60f81cf1a95118e6308d470bfa2ba20e7cd490562448463182b10de616742318d7b0d9a1a3c34a82a308fa11fc0e786ed046e10b437e92c70bb6110456741cf8562118c37986cd0d2a1674151847f0d1e11f437684eb024a35ec0e7842d03c600c41b6895a89d718d421684eb0bb73b9c1d590988b3b118c8fe44eb888210f464344638562118c890446d85624482231c2b107da14042318bad19aa28e46798c5f09d614ec228812f08da1edc2da815100d62b9a231c2b107a6118c2ce86f30b9307742dec3070f8e0c0a2cecd290bc63142231c59d08c50bae17585330a7628922d0c089010a206a2cfc4950df503464a181d501a104d609a82a28b2b0d3c1fa44e986e60efa269c4e909a5059e0b382a28adf188c69a44ef8a9a13ba105c591041515660d584e08aaf0df4288879683a714440e9454d93aa1e841a082208a6f075406e45199b7236c40c245078682203a277c12313062752071c0e30d3202dc2448d931b6113ae08a8a3889cb04e45b393030182280a270c9db0366289a1eec3dd0356457460941358d4204d20dcc591037113763608968875f0ebc4c344d58d5e1ada038c41d00e1105e0768416836b03b40da43f58f420fd216ec7a105b90ff63d083fc898f1b9492444958b263012239c07f12cd11be3528950813b063c04e4071831e01c220bc41b0ef506d60c781b488234c0c42843dd93ae06cc5114379a606383c09b436383b62c721afc6bd06f6116427a8796867f03446c942f3854220fa175ccbf0a6e2832148c6d5105d059e35088d9026b0a5c4b58417101d03461a5833912d61aac20740cd8906122c22d896a814f03440ee8135014e03345f682cb16b104d606685fb098d03ee4b680fa8203150c3f58101030103460538958819b03444bb80cd0bf6178453382f3019a17ec0688135014e17841758167067e0d7c8938a5d14b614e414884e486bf13a452e416781a203342f085fb14ce0d7c0b380d1026a0bcc893841103ba03342f085fb05d61a941ee83e30a3229745348a5b14861a0c52b8a5f040e43b431e90f914c10ab671e8a8d086217420b3c13505e60d2406685fb01a2007c1fa8a63035a2652068c0d1026b))) (q (ReplayFast.packedGroup 6 0x3f2a16fc02512d10aae13384dd0555099e2aa83a307563c42055cc65185e10fc625402580221bdc01280ab04ce0ac416f862f0a9a22c4369868f12a50b7e01280110156099c15880551af60b7c284835706ba008c426922100620c5c5e08e2e85bf042c15887a1024604d415192410d364d3a133c0110a1a143c09187eb02f6013c13382818246151c0bf86f711b62d7c93281e284cf048c2a3817f02f63e34920918b220502ae23680aa8217151c2a483568157009437b8011015605ec085812309021212085c01102f6009437b878106ae0a943c240ab804a00442a3854902f60d5a012c0ab004a004408582b113aa142445b884d0c8e069c2f687d882171bdc008850d0a1e05ec3d08123266e1fac45f86930d321a7422d8bfb11b61bb403a86470472477c08583048157004423680ab02f61b02055c011004a11b40bd86f705de0a844ba8781054a38c48d08b25026e251c1fb836d0aaa0a042d683ab05f24a1494d82de804b00442a385430a120044012846d02f50096210846d0022151c2a188270dd61bdc592859307ee251a008c42d004a02ac00886f709be0a8414d847708f611d42ce834f04ce35c48ec9027006a4bfc088459d8156009415884770a1e137c02a80110dee1084920807511b62d244c2887524cd11de26f8055004a0a8400886f7015611dc242869908b6236c6b8835a88ef009405584df00221bdc15886eb0a7e15142ce81d9068207742c98da71c4a11da2cec4212481137e00886f7004a0ac405582a109be14fc244869908b635c42ce894689bf009415080110dee0ac4055850f1776121c245869d0dd637ec2c982f309bd167603d83130866191a240c69908b6015446d835a85d7476401a91bf230e45f210cc0c5081505ce158896880230094158801103b225a2008c025056200444a380ab004a05dc10c801100aa1aac15082b1069e07742d480b302e60bac7bf847789b6158416d8f151efa07e45458a49012e266a0fcc203040242141e7906082e7409c0f781f9040a029c0b989f0868f1c5c7124011814e0042175c025056202ac287847b100d08660128177056202ac150821903c225a2008c2ef00220baa10cc6ab18150096216802481c722c4890869508fe0a8a03cc6a51d6d00960128219015601e429f86f901c64c8c23f85cd05461a6c6b840e380f21be43218219015614fc0718a750d261a6434e845b0d9e35c48ef836d0d05038e10c8079015614042ed89470a7e18bc071428180f6477433c426786822ee210cc0250156086402a82250cb602ac03c879912d1086605580790a7e009436e811d043229d422d82250df629d434986f90d9e25a210cc0ab00f214fc36e84770a021be4064829f0c8625a40ec821904b7176c9624219804a01e437c8219015614fc4b482890dba04942c885ab0dc61a8c2ed82810b8a0d1c88f825b04ce0c021a3c327172a09e467f92c68503429c2ce860d10f6029c617415d80f64b12064cdc3060d01e603c80ab0dee032428784db054a236c012815d00aa49040ec8341044a09e20aec07901561bdc064850f004a1abc3588125239201d40f18b250392477c34984830dd619d48ee86848193448403c8d7b004a02ac45886950d221bf4151847f08fa37ec59286531af60db403d88b10d1e19c42d78c5c80f312040558281019200943588055253a01e40ec83470682057413c46b18d5e137c09281d917ca262c13c40c98156120401280c900aa1ac40ec8341069e09e4065831302bb38940ae44db89b61d8a064c48101561abc092811d053e1ac40ec85910b56453437180c88d631afc4b4465b83b20d0413c45cd80aa11fc3f144818a1e0a0614080aa804b02ac240802503ba1e641d7453b92b6251a240c02503b607540ee80ab0a76022c1608279062e137c24082370dfa4b1c03d8a988a7700940ee853b0d6e137a240c50f09021a3c458453b815607740128237181e38bc24084df88da0eba240c50f11622bfc34a8774867b07744b44279901e137a012c4210d62076c0ee80ab004a0cf4373863904f20d6c18a8643090214ec2e882670e7a26ca29dc47f114d12063588025067a1b9c0ed81dd0c72190c1ad831509024b1c7128a9889030f4c287433d8046076c05586b7067a0a8c46e81bb047a021436a433d8d7e076c0ea81dd067a0d6c18a8e2509ba1d8c29d433d89020cf46be896a804b1ac48fa802481931a4c22d86ab08d644c4064865b0b991b763a484888d83176c4a340258d62008c35881db03aa02ac35b86c1010a1aac01284828d8308f494692c70bb62a6235fc6f3138d1ade329850e8d6307741418d7b12d1136e5e184da8d5f1d242434147a08e051c7ed45af8b5e16c42d990a28b5f41042d7904a87e3256c1f88c308d4b41041cc90448d17014460146859c4a251a341c07b128d194e15886f3060d164e8ee86748aab43441d88f0080a7014c1ae40ab885a02aa10ac1c50429118e23181fd0aa9118e7d3813f1fbd02ae05586f708c6164c158850d0f02194c18292ff0711194e2c982b10f02143423186530afe3a141c4465381560a0c2c982b10f0214342318389026e04e401780d500420c4c71286528d0300844f8459388c60de433d446381561bdc150829f06f2375c18186c30c5e37c437b850d1af617b46f6439d858238ba0e7c051038e1a8c1ce859303c5) (q (ReplayFast.packedGroup 6 0xf4010801102564adc14d85a51106286c25084a90d4504ae010803d02560fd40bb82b10022144414d81e103b2045c13392c482570ac40bd403d82e6008401e810b0dee38c4920403d856225a401083fd05620044012851112464adc0bb8e5b03e236b48d0918a804b116470840218562004401282fd05f2008434c868f0dca00d404a8205007a04ac37f834f0b061442095c6e50dc6370c20a403d806a450481380390dca251c31586ff062e0e5415a8583025609a4702803c840b45043cb802f193d02568a9802f0705008601282fd02ee0ac40088021012a081416f91510b3e18d4037835303b241ac14c879d0a22045c20382a103ba117c7128481109210ec18dc86f13dd0b7e010802505fa0ac416f831b21e218e43bf8510863702540bb82b100220a6c02a91a10ce623cc1d742df856225f404a802100220a8402a8e1d0ce5081620083fe812b008401282fd02ee0ac400880950b3e125403784eb26a211842888dc30d22327c20640958042009417e82b1012a43c431c877f035314441d340958042009417e82b107fa0a846e18b251c8e10342a0912d0b0500860d481dd040a0b7c17d81a9004a05dc15880111b4e0a6c0f081d90b52169c08b879d109e11ec8a58169012a0ecc01092c4812b025422085ff063511064d185e713510bee23f8e3685bf06a40ee81a9040a009417e817700220a6c0f081d9022e0b7c256884f0f7a16941c0874508810b7e0d481d9002205dc14d81e1022e0ac40ae807b004231a20d4c205004a0bf40d4835708f61bb411b924083530ac44be80250536004410281770562468459282df00f612b425184af094e213c0e389690b360be41bf876502d206a216fc2b1128d081601282fd02ee0ac400882df05f60a6c0f081d903ba16a408b879d08be38949628e250a5200946e182a105fa05dc1588011050e1204102857f0abe1d42240d1990fe212fa102c2051196053c702445f862a1cbc1c084418cea479a1d9c3b313e110ee424868085f70b7c01281770562004414d81e103b2045c13382fb0afe157c2ae876525890bee133801102ee0b7c14d81d903c2045c150802505fa0ac496282fb1ae10b7e158801105420ff41ab805508b20b7c4a343fd85620e9a1d9cc2f187a133c58a436d8abe15743b242fb91e2152a102c333109227144d889f11302360201ec5751455009615882a1004a0814053821f204e07bc370830502de46144d481ff041d009601282a1053605dc1588011007a07840ec8635127601bc08b851120d61bf4586893b15020bec96283b106d90bee7488edd1d8207fc5598115135100f6158803d060a1bdc4b4403d804a0a6c0bb82b100220bec01e854121e2251c8d089410b06129c25492dd0fe601ea01ec2fb004a0ac401e851111b625a201ec02505420ac40088e1d007a0064017835d074f099c4a3403d8562009400882a11c3a41ac01e436d82923f22175ce250e8e099e13383b3074e0eb477f40b3952e2a4c2f08a94804b0db40ee801105620a6c15080250df20c148c281e101660bac0bb81d9022e2f3c96280a715e203e418d436d856225f401281770562463c4b486f9060a19fc375867901ee1d7c2c140f98f9e171a012c2b1004a144483580f9075e07845e782efa58a265c13340f985620094288906b054a0a6c0bb801101f20b660f082ab83b2045e2c8818c81f30ac4012851120d60a840da8421234241ac28886f7060a00f68e38388804b004422c82a1053605dc15882ab03c2077405982eb04160db41fe85a90b4e0d0435186fb01f24b1401283050dd2223442784b1022d009615882ab03ba004414d81e101660bac10586fd06da11641fe85a7258a05dc1a086fb01f21a8c2d4846505420bbc16c847b1c4a12ec25b8389004a171c0a6803c87fb004415083f791e2116449e436d979e0aaa18dc5eb14690bae37087d085570ac41d78011053605dc35e82ab1f1a49043a082eb0fe50aae150829b0022116424486bd01fa121c55b8055063506d61ab82aa831b3ddc22f8032822f1bf423282a10562004424682ef1c4a12a423d882305b2045c0358a8115a606b44d44117807a04d40c68f05084e3c4a01ec5c7104205d401e81170c0e1d2c09e8ea7036a3a8a0c6c1351dea3b6c7828ebf031a372a1a3c733106e3f0216fc347090d09f61d285e882c700bc1ae4135826a10ec2208aa2826b2b4421e8a9c81c7129c03d402589e213b45694011885a0044012816305be038c37982b1026a14241bc8549109a160c3aa8d7b16c6256c24c8864826b1e8409a89d481c7004416f82b101c60db4011854304fa1faa1b6c011023e0b7c07182b1109a008c12c8543046a493c0c040e380220b7c15881630a12038c4ea42df82c60044286836d0b2a0b7a1b6c01102c61434091850f0fd61be42a382df03ba07842fc80ae82c711b40b183791be1058e0088883054205dc008836d0a92009426d89690b3e058c09c838886db00441b6847707fa009402a8781054a16a495b8997229604dc1fb447782160d5c48a874102462444242436d85be00444f68781004a0db444181dd06f20894110849504ce0fda1b6c2df002227b43c082a502ee099c15084770a9201bc2cf816302720db223bc01105be07840ee89ed0f02099c012888309ca0fde0538c4316f602ac45a436d8ac20b6c78a900d027e) (ReplayFast.packedGroup 6 0x19ea08bc5c1042e041614c813281c702cc141801b08464904008802101c502ce00d802100220fb419e80b281c70fb436040b38042006c37c85bc812b1be427993228037008405b801a811f1b943718035267a198a028c035049a235c9428068803700840088da3003500f656a81ad1355006e01e80510c62006c586408b93321c044e6401b80a2006c01e80210506089404589c9012a0a8c6e1808e812b022c0288283007a18c437b801b239e272422f840c811f045c206408b80a20a0c11286f70036038c010801106fe1d9410b808b05460254181408b80a20084141822500221af4071812a80a3006c071803d0042022c059808f00a20a8c34f811726a225a2028c02100a2272408283150e260e0431a81dd018a102c3748366820b0084206819b0191023e01e808b0166006c071802100220df404782a30532045c08240b3811202141128d530165023e0088051053e0aac4b4408b8036038c01e80210116023c1518dc30532045c206831d020b1bec0d4408f807a038c00d808b011e27246e18051020a1032045c017010a022c112840d03ba1c4a082c3150e260e040ee91e6811f006c071803d0042004435e8dc300a20a7c08281dd0ee2023a082c29f0d7a041200dc02100361bdc183802101c6006c00886f70a220c0c17a873082570a7c082c6c3053e1b640e786a301fe14440dc401b81c6041400d85111c4a4b12082c017005608940ee835d0d05006e00880e3004204ac151805100360412095c0110d7a074a082c6bd020a144426140b381660892071c03d0042262c0b3803d131604742cf803d0a8a038a059c6391af900f601080111b4600f4010815d01660a8c4c5812b022e096a095c95b258902ce059815d007a04ac0288189024e04d40ee802f23ce0e020c4c5111c6e0974962415d825600f401080110d7a057415186a105320a5c0f7415d816600f4008815d0b22014414f81d903ba33fc0c641358a2241ac0da412b804204ac151898b053207c44a38135022e176a09ac0210256262c151829903e214ea095c03d026a02cc0088125023a05740ee8cff103a0a7c0ee8cff08b21bec1a0914d109e04aa0aec03d12d104d601080b3007a04d41518299037605740ee8cff03e1057615189470bb6015448a86d4826b00840088125023a0a7c479820b122a1b02059c03d004206240ae86fd258e04d4059415d80420624151829705321a54350815d007a07be008851120d61e5c0da837d03ba078411280328313057401e80210312144471b801b04ce07dc96380b28313004435e815d007a144483581b50b221a2a0aec02102ba17b417f415d807a0084008815d05460a5c0f781dd03b606244a38279040a1bf49638135826a0002102c37d037507be01082a3053208940f783af03e31bec48286eb20d107be01082a3053200440dd837d022e1bec360415d853e05740e0c1dd12f9062604480bd23ea2d020aec11d024a004422c803d044a23cc0e7869102560e044278315229a2c92095c3af0df60d040ae403d807a00846d18010812b069c28892f4807b00f437b854b1ae2251c1ab8204807b00f437b8021012a03543988302812b00f4010801108b20a1c141822504fe1bdc06c809505461a54104811707ee004208bc0550da9025601e8021050609fc143822501b2085c37b8df105f611f46b886c0807b1bdc1838021802212341588177004200f43718095022e04ac885818905f200d40f583c70622286c13481c10e72157c2ae83db085e106c106874f03de0aa41074189830e248c10f836323b5061e0c4818b03de4664106412b82f625140f88873128e129c2af855d0c561d9499e875f24c1045e04a803d00420ac400881170a22048c095893b12d104ae34c881f056205ec1404117a2da41ac1524095807a1a3c34c802102ee0ac40088095006a0be410f811717b604ac1b191db1106286c0c58739041904ae08b86990d1e025401a82f9043e461c0bd894706ae088c0958a1b094e18aa095c6e50dc20a942c0838f0ebe08b48ed84b90316083208bc6990d1e025401a82f9043e17b408b836323b6061c0c78e0a822f0be492c403d80420ac4008803d022e2f6c0ac806f128e04ac50d84a7095201ec2048dfd053a1822095c6f90a92161a08bc03d004215241588011022e04ac1a7851120d60a84966817e825718d42a483f50a220a840bf91990255009601282058a22099a08bc2b1007a00842a480e383ce25a201ec02102ee004401e82fd01c6081411c914b022e150c2c38a1b094212a42af82b51ac1045e010803d05fa038c10282390562144408b42398b521efa08bc011056205dc01080e302f608148b68c6d20d60a6c0f0811705dd08160088177004200f407182051106286c2a192b7094212a415a82390fd50ad608c811f053a2074351420580220ac4010803d01c60a841fa8511040a1bac0c2823997f608e2102c1e1046a24a4095c1b90b55038e01e802101c6042c1ab879d0246225a071c2b10022008401e812b05fa150c2c3894701c6286a0b9c36d143504ae0088021004a0ac40d4403d804200f409581730b524ada0b9c12b007a00840bb82b100220a6c15081e103b207742d3818d0dfa05ec0b98511109e151c0c282c30186031432c815b258a029c10285fd0bd63502102c0a715d22b8c2e4905a82e745b44cb92c48257))))) (q (q (q (ReplayFast.packedGroup 6 0x254c11b82b4854f05cc150842d00220a9a15ac5c7056a05040a68e9903fe3a5215ac463050b3b040ff8edc815b099c363839480a705cc00882b3015a227c94e805300aa0a6c14287710d8e3892142c29b015a01540b98053253a227c00882b3050a075435582b51c490a1600882b300aa078c0e4828505b71b2436384750a250a1644f8e24847b1bc487841638032058a029c0ad113e05cc00882b3047a014c8d3829b005e1c2409b86c706c508f6056889f02e6004415982a100aa0a6c3bc82a703aa1aac15a823d050a0b6a15ac6c705690b6e2b08364854f1bf414591a1026e0a9a056c17300220acc0fc86c705b610b414d85cb00f60a6c150850900220acc36386c90636466409b813925fe0fe400c91a1018243c40568c1d13e50c6e21686fd0a1200441cb90f105ca0a9c6e1831b236208e406a918c872f10b437e828b054f1e3c153431b87f2307418d43958b9601ea1c7c6a70d522ab216dc011056607e436385010dfa10b414d85cb00f6158400882db05ca0fe41a9905704023be21c1ca63025e2ae20fcc17305420044159842d04ce07041c181d5071e209c2b082db1e2a07e43ae438f885a004431f8362870710b400891a106cf04dc1b141c1890e122c34986e90d9505ce00882b3038205ca1b2c2db02d6053c6ef41c18dde0774008838282e70d9c0b9801105661b2436381c10a12078414d83650f5507060e08b4286fb03043f3417385420d9c94e889f00220acc1be92a71c4a0b9432a817281f303e4184437d8caa4a7444f87790ac2389424c82db1e2e3f340a690da86cf0a840ee801105660d9c36486c7085a0a6c1be8383a3061e1c1b0437d8b9601ec0ec81e106fa14242b684990caa00440ee828b0b961bf417283f9218e416483d819121810df607e883e86cf004415983670dde253c6fd4367885a099c32a8011054207840ec837709320b941b343778d56121a1b3c3f9254e432a1b2c63521dd0d8e1c492b5035616e21aaca59025e29fa11cc05f16ee2a2c4f08c27185608e46144353951e06cc53d40998caa158400d809886a341042139048824f049c4bf41e78a92079a0efc655056d075e0eb81df00650d3e8d58c830ad501b631786f7068a1c6c90b837700d90d1e0d58a14867b2bc42ef8d4482cf1a9c0b3420b88a6082a090c12d10260d44090848a847b1d641ad848682cf059c34386890fca168a055cca70662337a044c0ab1a4617cc63240858112021411e43378dee18c41a1870a82d705ac6f8431d815218e437c90f1098e445a18bc2b304b50b5e2a082d685a3305c1688a2a825b116c09642bd92e625ea0d3d141006a10cc7ca86e10dca069c15e42fd8a8605fa17dc29f10b109ee268827a85eb0e4422542ef83fe4cca175c0ed11210ba62cc89c2859b060491f818481630b3405842df86620cb461f42d789fe161a169c03505f202da166c6f90a7e160c2c384f322f10b1e2b483f906ca2172161c201206d09e613c88ee856b1c2415242ab8c5e057a154c9a9154a025c529427992ba30844ae8278854b071c3e9429d8f42048c45f834b067222b214cc29505960b1a146cd1d0bca348a143d1a10503061495980c11ac108d6026823484ff0c7c008409f992a027a13cc26f160d09a61348a1f0a5e27fa134c53d0a62320212ec1e109b1096e0ed81d504f109360ec824c84ab188430b424d903a095211cc1e9025e2152057c185015e05fa106c20d13ba0b345df422da55e2252114c6a70e39089e27a8459044e121a111cddb1bd1083616882c9139904d60d382e8815f013c057410182022c1c0808134841714e48d9420981520cdc49241fb829e051474e405f868e017c09f866483ef3edc0a48eee83e333ec0978bb483731214446869324a506a60dc81a8839f0b6c0e741ef93c619f44f541d383a63bbc1cf90b483a70eac1c88ef080a7189402940e3824a038a0e7cfbf02923be20e0c3550a0d02be0c280af01820b9a0dcc2cb059e2efa0dac0d722ed06a658082c9160d062666b85f517a105ce1fc84992195059e1f086b319fa146c233415d97c2305c16b8b9c8043008468f413585a226d2095c39b045243441cb90ce824f226410388e081574374055411783f64242080c2d3059e2772071c6ab067d026643490b2812b114c2c5402585962212010cd0d0a9e33c200dcd271a2a153c67d4011885a006c0108011004a213404a91af0abe286a04ac01b002200940108023256e08dc45b802302e6213412c8883051a03cc50d87eb02021284254829f039d009604a81dd004200446d1801b0022026400b802b0f42251c1ae80248133251c04c8094819307540ed80dc8133006c0108011004a015429b831512b5025600d80210022025404c8da302f5026601080111b460262059c29f0d450266112801b00420254110802f00221b642cf801d003600842a680110a22026417592c4813300bc35e8556812b006c01080950546047c09180111b4614444a3856304cd025634a829f10b2006c0108011116200944a3401b8042004400d83ed0382008404a868f0d32006c37c8011019201448a08099060608248d7409580361be4010830700361be405980e303c200440108283044a0c0c211811705561cc401082a303c2004400d8283012a049c0178e37108603541c2838107e1045e01082830022006c04a8117053e) (ReplayFast.packedGroup 6 0x1bdc37486e704a603a40778dbf082a037c98a904d1eae40d48298fa302ea19b41f989fc81bf016c01082b3002203bc1dc8077060a094c07486f70df20e2c12180df1f0e3ce47ff8fe70cda07fc0ba89a681bf04f40c580031f763ee47d780df08360bba121d1990e723074121826703fe26aa133d0770aea41e2077c05b00420acc03b830504a603a437b86f904ce466460e8047223a03bc121c9a1145217ec51340efa26e430a02dc2531ede037c02d8dbf211e422401f83f304863ecc6fc871f0e4a47fc3c48515085a0e2c1dc908b061603ba121d08f04a63dbc6df908907e636c4022838b0772447484580c301ea106c185906d0cda07043d391ff06d616b49b5933480b742440a581451f6649a47f740218042094c03b8047262a10b488e838b243e3724561908f20da3dbc81e90930cda01f402d40218042011c98a842d223a030c06282430d7236fc1db82e11155090e023911d262a1ae412191c90b222eda121c42d24ea1ae4129824305c21b2c379823d054203a2121c253008e4474062808f018210b498a86b90d920ee42e985d10d3a1cfc3b7858480b7016c12182ea847b1d7411e85f107b9008613d8271085a0ee427e86c7054e0064364825300ee011c98a82a1223a0a3c0c286eb0cfe2b0c32682b513f6008215acfbf027a400a077c0ef066a17640e042a784a61fac9378db0851f3e8c09e8fdc84f709c412982a104f50a1e89b84be84f724a4133427184e21bc421685050afe0a84133813b1d0909c63939306803306e427e81bd2302030400c813284cf099c09e81451f79099e7c3814b200108f627081ad0479092658d8daa847b156460a423b895e04da057c54724be25d422e80ae847320541e04219868a05ea0fdc6a9233907e61a483f483ef0b9401a41ef89fe09220f6c37b0d7a130a0e3c4b70966071a0e7c3f3222203ba0e4c6bb0da107061c68766837304dc09c8019018244720b5d08502d324e47f6848f1fd1017e069805e82c70e240a5814f1211042e26b84d1198902b60fd892080eb245c497405f81820a3a029c0110566014c35c805f0d2e0b9401a82c12226174c2188265267e389a02fc0110566014c35c82a100be358c03a8591053602b435186e9085605fa03ac2a100220acc02f805302c6358c35c829b02d2015408581e300ea07240b54169a66e070434e86c90159058e00882b300a61ae414d8bd7085a017c15081630a121b2c13386e9082207b20b1c0110566014c150805f0de202b40b489530d3a150c35c81b9047a058a0dcc63b047606120b4c69d0d72150c72d816397f61cfa090c2370515017e00882b300a61ae40dc86c9015a1a742c8859700be048402a835b149a1cfa090c2a100220acc02981b90d9202b434e8591127a017a056c29b0d72144c0b582f323ae035c016405f8536004415980530d722f5c0dc8509053610b400882b30d920a8402986b9015a0b0401687bd23ba035c06280d523ae04e40f7854101d645f40b281630f1e017c54f85ef154502b6029801105661ae415081b903f20bcc0fb8b3f00220b9428483fb105a0fe405682b9024208f48d0873f0a421e0c0b4804d183a073a0fcc509084602b40fbc42d00f502b62648c5718c630fc056927b189107be320802c839f09c44f741b98542004415980530d720a6c36586e9039e06e40e0848503860154179845d08d5073e00882b300a61ae436586f10dd21b9c14d842d054207bc0e78bd704cd07be14d86b903ba36ac45081e10f560b0410c802c839f209c00881ce83db0b941fc814083a73a142be41739fce050c76c416b8d4607b48ef416581ae193a090c33317ea2fdc5f889d117e6188c13d40538022014c21682e5006a0f1c0f582c70621014e00f8011056605cc02986ef054204849108165117a151c143416580a60044159812102e60a8414d86ef02ca1b1c28485431cb605fc59282a51cc236ba0b2c05300220acc090922102e60d5c216826702420a8421686fd00a605cc00882b307f20b940b2882706a63bdc100905482cb48842a18e5b050d058e3c78a9882430a8414d805302e6004415981630d8e048402a87090ee210941ad41218b9610b400881650a0201ec09041658b9610b4008816b0a12108c21686fd0dde00441fc82e502ca4684718863301d619fc6e181d3183a043c2898db7233208e20e9c1ef03ed0596008850905ca108c1fc842d0dfa04dc0e9918f153207dc3c781ef2356059460e41d3826e1424211842d0dfa07540ed8633006619fc6de8dc30471058e150842d00220acc02986ef02e607e494e8163084a4904718853f1c4a04820b1c16306cd04861fc82e50241073e1fc82e51dee05247de416b85ca074c42e85dd10a50506266890f029a050474e41218ac2073a056cc5705be30c2029c17300220acc02980ad113e4a7402a810b0ce6078c0b581c905b63892085c29b00aa075408586c90d8e06fc44d410b821611dc09081bf0d8a1dc20b5c01115320a8402a86fd113e0acc14591a10ce6078c09b82b503920b6a056c011056610b414d80ad00a60a84216801102d6466474292ff07f20bf40e7416b80a60a84153836300222a6437e82b302d61b2428481bf06350d8e2a388be86371bf40088a99085a254c11d82370932195441083f905ca30c485d83f3218d05ae21681c10636209c0b5431b885a)) (q (ReplayFast.packedGroup 6 0x102005c009207e411475b803720821ea425590470872002c7aa4037894e12e40a34031853e3e82004c0091d6e00c46df9046806303040a581451f4206c47ed400b81e23adc004c031001100160028eb7001600260a79046800b03040788f55000a05b40ba817106223e82002c0f11eaa4114002903f07e6002c823857701ea40cc19a80db0eb61c9428a866d08990016002904101ea40cc0048335208a03146f38315076e0c9418984b30fb619b4030400581e23d5400590470012411401b903f000a0fa41f7930520850016822841b01e23d540059047066a030420b87a70f4a47fc9158df91f4201040028369091a124c17e404181e2013c7aa403781e23d5419a904501b60fcc01f84170f4e1e948ff878924563714067804101363f6c2328fa102da3c32005d04501b6002c82080371eaa016407a903300ba40fc1f9803f0cda07043d2922b009d018633c8c6680bb36fc02cc02d0011013e06d80c11bf20c6c04d4037801203c401640318956050c7ed402d85e63ada005c009066a41147f184a7207e002c7aa80f101e63adc963903301ce19b438c800d092e410c98885ad014e180a005c0c500123f8c81f84a7066a411406d83f3001640cc07a8eb7005a00dc82580312622410c2628828806f107c0344031a07e41141f98009066a036c6f387db0646410c20c84450ada2b0a016c7a524560184173400b801241140468de7018a129c19a826b0cda002c1dc80f680172d840168c670b8a19e2004d045209215d482480372082002c7aa807d00ba411419a800905d600c475b80f50cda40ca004c00900623adc07a903304824cec815403180ce030416f400980ba411420e833501b6412c018903301ea3adc0279043061e0fbc22280090f4e1e9402c8e0700e5013e8258031206603d475b805d066a4114060804f013a1a343d187cd00e21ea40a4848d05dd0276018903301ea3adc822841d066a036c0628645039e40fc02c87a7088a0fa40ad4059866a03048ff836f114612347ed814905dd013e825807d208a0cd433382ea806301f402e9045066a013a005c037208201748248335208a03cc819800b2086020c018904b009f091c33582ea8063410c079903301e23adc02e90452092107419a80db009e40fc01883e90146111400487a5048a381c81e8c3b06b5013e20e803b07d64ae46e04031a086020c0c780f3206603c475b805d208a0cd4027902b0482055401882ea809f013c079903301e20cd482280bd045e07146d38ee5042a4b1c3368a9506760372018c5ad0cc21932005c0f32066411420e83350c0203c402e9045083a0cd406d87a70f4647fc018809d0e0e002c3d4901106d212345b3403181e640cc06282470482412c8158059070a00c4869405981e640cc120902b048e412c0528260806f412402c80372282410a030c0670182018201bd045083a03040cc87a70f4a2694703922b006e40cc07980f51eaa3adc1f78df91f4201860a787a9208e12bc0304037866a41146f38245048e090481e904b20560d4c7aa83ef038a0c3481f8055006e3adc08182e6861b0c343ad851d02da0d6e98e90108207031405e8315076e00cc1c091350b7e040a01bc203006d0d4e815822f2291066619a904501b611141f78f5501e618048194059a08a412420e80591eaa03c4079903303323adc02b9045083a036c3d18707029e1ea48088dc7208d066619a8601208901668229049083a0cd406d807d06a63f6c02c819906b50d4e03e9045209210741a9848d06ca027402b81b91d6d0d9619a904501b603143d1844507e60fbc81f90430fee0b0482383b7029e3ada1a9d049031e01f4822841d066a036c1a9835b8c0a1e8c1ad844486a70cd402b8eb706a60ee41b1d047029649a47d0435391fe240c257857e866b411419a83ad208d0c6e18d8fa0866b4114062833507620e8c75b903f01ea03c43fb8fe320663d5425790490cda15d40c78fdb00b20d4c822841d00fa036c224835b87d20fbc1ef904286a709148c3903c866b0e2c822807920820e3444f903e863705b40b88311943a404217ec0611fb50bce3d4814909561cdc7d042ef80c23e82173cdf91f410b7e75b87a9029206c47d042db8dde3662163c6f30562276445842bfa24e05ea15cd12f05cd0ade2a38123117d0ad67069342854f029c18c4283a126422c247909084cb1ae4365420f8d6a2ed20f9ccb719020cac623407580ea26b20c6c69d0d3e0442039c64907a901a63338446803b00740398069031a081401a418d803a00bc0189141102e18aa034c01d00e600c40348c670d2e1a3c0c688c9056e173c7a8418d879e07cc10f82650cd20ada034c01d00e602dc00e807300620ad4107806914e20a9c0c64069803a01cc01882b5041e1a5c34782b9235a4a24717806903d608448a0831107f20afc2e985b30506154c1038b1085730074039821f03fe2a6215ac6e10dc60f3c5d381f2854f1a5c34781e503fe233c2e9839d043d081600882e4831b2d7453881e9178d01ce6dc8073018a461c047402b805608140c6428f8b221ae48ef91d701ae0994189911a84f71ae4377827180a61b32133cee1040240f2009c4d3002503e607c80ee848705a483e418b80220aca077c0ef0406080481a40ef9db207fc75c40df84a60c1402dc6e707b1008602d82a100b600841598077060a) (q (ReplayFast.packedGroup 6 0x18e14d884e807b18bc03191c9051e0d0401e4067a5762e6a031c495051d015e8b7805680c30cec6d5405b8c4e0f9a025c3430efa13fc16b805b0852012a02ec96515dd016637e804680af1bbc020c345224e010202ac345051100ce90691fa80570474092824c802b1634114400f8a060acc16e400b802a003c37a803300b2002c29f85010b01002e317805700aa005400592d906b200740154059801618bc1708501007900ae00a801103ba00aa02bc0330176005437a805680ab00cc05d80150c5e1bd402b85aa8067029c019402b8c5e1bd4376802b0cfd00ce00a817b001e002c019853f0c8d00ce1348b3f002207740808b230afe13240198055196e07cc08a86b280ab01540d58c0680ab2c8c0808454806709a44f88a1f13fe4694508402b8f0e03aa00ac2ab00ee002c00786f51b5e15fc282802b0556077442180a7006600547384033803e002c00782ab00561bd46d7886703ba210c019834d0b82050c79b40338016003c37a8daf0afe14140ee80a7002900ae0ee800f0afe1414005886705561bd46d7884300564a6c03b80a7002a290408a8149031239b2015c0a70016003c15586f51b5e15fc28282a11086000c00aca4116b6025c653400f83ba003c00a834f0555005602c862f0dea19fc03b800f11d6002c905801f22f21d7c01a86f5034a00542bd8033060500563178806801f002c31786f52416007c007855d1bd9003e35e91c90b22157c005862f0dea1d4433f80f301ea003c1c3802b114a241400a402b80aa16441ac8c6d005501663178062801721cc02c80bb220a014c00540598dea01640bd8219057e15c4020405990e618bc37a83db1b8619fa02bc69104e101466128d27035e2902027c0d103aa038a024c749081d011e0f4800480830d8403b862f1bf6485c1908238801f472434780511636003a01fc6fd000900f66d588a100aa1d1a01dc3b51141002601f800880631ab410740098062011c88e80bd007600241de83730df500260248031008e447405e881d007616ac37580c3262a0dc4062865904a600b41dc84f900120614053803d035a0102004d31505420022024d31506e200b4021403b8062011c88e80bd06761bea018d31506e2011c0168031076e00fc01d8043223a0acc32680088087029c6a2403b808e00c41db83bb007e0d241a2931506e200b4129911d00ee00ec021918705fd010e6a291f10c9a0a84021817d0fd6041c1434043808608fc07d4043946633443f68d0a808328f42f289a88077011c88e864d018a01dc129802f262a0e1482d80a710d200ec024804311be0fbc2b68f7903223d6a004c0410011012601e803b008610fc1f78bb123122bb2021d05f0b66435a020c5b10add00fe98a8371008e447403b92e4807b0a34569403b954a17946514031a62a00c41b88047005a447403b80c10186077439086790076029c434827920e900ee17682fe8063011c88e931506e200b415988af008e447406180c50cb20acc03b825303ba0a848c3830501be03a40538d4510d235347b685e5055100b627e813b0d761b84016803108c24bc408486a30b4e0ef2018c02d017613f409d86e7006200ec2ea8287009216aa01dc031008e44740608132806300b427e83c2805b00b409d86e709fa072401891230b560edc019c2a102c500c601884fd02760dec8a083730dc21aec0e484b52332073414d813b0de613f48f586bb12f616dc05d815d05aa1ba437081c922de1a8c01980ff03ba214427185a70336010c42483088067340437486e10de620740c182a110c6075c026828b01f100c6018916f09fa04ec1bd802d0de602ec172930703ba00cc14583b70dfa03ba018c0bb007a04ec37984fd03920b940168033076e0a8401881408067072437486e70b560a844289122806304ec37086bb09fa072425a8e14805b078409d86e709fa072435d86e106e612cc70a85ab038e12e405d82a12426031c0d0818d0065003e15d8360801718bc8c186ef086e36646f64009808e003a002c00500123adc0058fdb027a1c0c7d0400f800a4472005c00b00123adc016800f208900b600483631d6d003e0768b67091a06746e38dbf0eae410481f904906a20e44394857523fe1e9c300868d088a40cc33383eb20960584821400b80123adc002800b1f42052c82387951b7e40fc8088fa102de4a64824800f07160ee4822835101da15d402082531ea9003e00281bc8017002475b80050c9500260338149029e1ea47d0904701fe08ec0058067029e411c016904902923e843d4904106a2003c01880090b8211fc81f8da10076068c81e901100fe063c07f80e500ae00fc6e1821725363d5410e824b02e2485201fc30b00fe063c07280572066091490291ff06d2123409b40098346034c824818f01fe03940b6813700ce40f4808835100ae379c24684a5096200240e8821a8063019c16f400f80ce46643d4400b829200c2004d04120561ed4436800f23fe01e41b44005800a002c808800902de00c2005c005001205b41be4009807e3d54822800920921074002833501b603042ba81051fb6010481f813d1f421ea40a2800b208d01061f992330eb500fe00280c1020a03c43d44009801245e201bc12f1371002e1dd8db08013002c0049041094e12e482381451fb50026004903f01e23d5401f904507e61234394878d2456) (ReplayFast.packedGroup 6 0x4a2a0c8c0a723e5063e0538990831b029c63b4189814e2e120c3c0a7191506160538b8a8307029c5694181814e2bc20bec0a7184905e60538d4c82eb029c6534171814e2fba0b7c0a719f505b60538d2682cf029c66f4161814e2db20adc0a714ed05660538a4082ab029c552414f814e294a0a5c0a71565051e0538d4a820314d42718100828b219c00841438bba00ea0a0c0a7176904fe0538b5a826f09b45b9413184023ba2096cd19035a28ba094d1a10a8e048c00d8280824f09cc55a411f8f4213fc057411b865600ea022c0770dca1b8418282530599008e01182530fd601148a1911d1436248c061c0c32249008e08d811f00461be42a18838823f248c0c3821f23b61d5450d411b863a046c50d920b05a5046e2a18237100d0436282846c80b301646a240af8246497c45d80ae8153309457881dd1a7606cc69380810be23532040c0810845012e93a8cf08037006c281846d009623344698123260d012e00d85030a8a1df486285608037029c025801b0c59012e02586e705ad012e2a283430826364c34c84ff025a006c0ac83170095006e18f81f90a8a0d0c0918489089e122c264877d00f2158400d810d066e061405480a71a4e14ac07c8cfb1a9a34ec0f88b5b17de1274353856500b50436172810c8037029c00d410d85660a9c84941099daa050c7f240fda4ea03f2083c5e30075041621e803a82070cbc01d404b809607ba080c33102cd03fe18c82e5033d0206370808080c700ec216806b06320b94770403b80c603fc07e803a81ff00444968bf8803b07dc00e927f1c4d018e62e803b00c600bc63385e51531018e54c85df18ad015e29780788077029c634402f807618bc03182b113160274163802f0442015a031c011007703fc0ee8c830dde18bc01d91c91bd900ee07f81dd23562e5c641933d00761e1c8c1403b8dde00ec17085911b32018c45040ff8c5e1bbc33f403b80760b8202bc00b057a015c2a5400d801a3b8207ec6f10176014c6cc40fb81720a1203dc07b05e9017602e92e1161209cc52a40a599be349c52080a517dd03b660c899f1811033e0da87e0817b43f4265407997322b2405e8c11014e345403c80ed1a1a177c683800b019d03d60ed86aa80f3304468980cf159201e46e485fd189101e656480790bca3432076cc1105b601e4067c1b31a0502f656480a71a2a0f4c05e81e91a1902f615883d3007d02e610182c281334c0c27e82b2810b1bcc18380770de622c435d8527060e35ec210808515ca10846bd88b10d761bcc1838527010a303c00282011d36195477680990cce3b9a04cccef025e2ea2042cc0f000a16c432a8864810706cc662402b83ba07e401582e31132215c4ab891f024e110a015c083023a084c0154083869207840ec883f01fa0dda015c11d0692364c01584f5020a1bea015c02b024a207437d808306920dd4067832681070d246c982a1013102063198de1021a0bc433a406d8d521da2020c6f700da010203dc0a700f6216c04281ab11e901fe03c82da80f7263c042807b12c606cc47a407d8aee42aa03dc6f10a8601ec03f874d0de201fc0df85430c6e020c4a683df12321bc403e8081241647647af8f650afa0e34282890711f1020e03f823112a501fe041807d0102175c03f8d87017a363a03fc5d724ca02a403f92cb043600d406b8e3c80ff175c8cc8083010236cc7018129085e382203dc6f10106020403d85d724b6380c2178dae80f70214938807b0de201fc27d80530b7501fe2a190c480f749c403d8123023e254c041807d010216a41ab835d0802102424d8f6280f7048c4a986190a861bc4938851901da01fc0bc80b9110203ec07a828b0b0e36bc27d807b04f62d8a07dc0fb00d601f409840fb810601f404083df1ec639e40e581fd1eb103d6041807d1ece3dac737839307be3da205cc07d01020ccc4738889153223f447c82cf04da02e40fd407f8a8606042a1927112a61bc42c384fb00a601fc04080f50466406a07ac07f0106407a076c54324e2146408c89530de201fc04192ed0c6249e427d805301ea03b4202901e81db01fc03e84731e9639a47a282c104fa03b207ac25f1b5d026e04d846c817b451c15c4085931e1bcc15883d301ea25e446080471101003e091800f015d009e042834b09ea116407d8027017a031c88e8133131603fc063802702660acc6f840fb89ea075422c833f01f60dec25e9137254503ee0ea8085067225ac1138459036e0d2407d82a50d760acc210808506720d2407d8459036e0a9435d932c81ff1aec05d9212810b13d44768fc502361bac3748101010a040c07f82b304b604161b983bf0e5649a414341039f8a1bac080808502361ba427a82a104b619dc274410189ea01dc1e240ff8542342207dc4f50efa1b947e291d9006a0b9423685ed0d1e116434d8697156e45ec0f687c921424cb207cc4d519f503de9b580d725d503d68bf8c0f060103c67f5813f1db901ce9378072806f274c0d6803681db2a64633826f241d016e16586db00b503ae22c84c281d3464427d805281cf029c57c40e589ae15e201ec7a1056d00ee8e4803b0079033e89380ce81c7151c14e40a38a5e028a06fc52d08e1036e36b8254819f450415640a58a5a0652051c61f243102760f0824c813714140084079a4ea01ce05d805280e3488c034c6e91185)))) (q (q (ReplayFast.packedGroup 6 0x13bc0008052801f000c004801b001d004e00981ab02b1004e001817c80230a9c001c0090022006c0018147002600ac09481b7035e1a9c0c8809f01160f8c3e1800102de01e4004800103ae064c0ba40138012004400d802b028e000c0d7800103aa06b42a387a101c60b74091803d082203d414d81110652054c03c81d70a4a05d2001c00900021be400884ff0a7e074c0c781a3009e00240de81590022006c0ba8023016204fc04b800305423cda004c035001200440188167030217942f88043035e004c011814108d203e40b781a31aca13443d687b70ed616d40a88201055e0a540b8401382e2060400485e5008600d400885f1035e449c0ba8661010e05b42c881670d52009c09f826f006201a436d82cb00b601b41f2855b0aca1c3c3fc866f0c7a31fc418814101f205bc0d18093002602fc22880e510f2127c2a8807a806300d40048661244a015c02a81af0be20602013c18103ba06bc2f88008804b028c03c4009830205e40128045006a1bdc3218005004e002428586770261009e13b8009806a108400482c5001206bc01a8421032248940088069164a012404586c30526009c17d880f00860104026803107d201e48ba8095014d012601a86f70cee02dc321801103ce0104013898d18e5010601a8421001206bc02086f70c860014034806700b20614073808102c1010601a8421029e056c165814a801300d421080110dee002402080b7044a35c41a6809d054604642a54045806a05e42108045002213e4024857e808b05e4012800b035e00d42108167126606dc361869b0526108c0ba8331028e03e40c8858d02de13441e8402582ce05e4012816d008a051c037800b035e00d40118079015606bc91680de80df00d400886f70c62108c2a08b4902aa0be40478583267a094c0d383c0808b002c038402582f2138c0128115008a01ba040c2cb02020622022c035084205dc0088159028e06549588089008a00c40f3804306f606ec16c8081035d022601a842102e204fc10392b1008a00d40f38175084205c40a0813f0d52004404081af08d201e4021845301a101160228210810302ac93d807880df05e4271853301f205040b7817100de1eec8fd807880df114435487af0f1637d42c483291bf606bc2c68146804b00d42718533084201a409f8079032205c4229802480ab00440378055224e094c0cc81de806b00d40ac81ab02f900d60b8817d0282020401a805780ae02cc0c6403585ca0a9c01a8069056638840cd934281030b94153803500d20204054819d05160ad2040c035244a020431c81dd0b420acc064820912d1020601a819d027e1c440a3403582e20224319808d014a1bd472d80811b5e482c09a8034814b023403c808903ba06bc0c8817d02ce02a400981750592082a046c0790112077423781af034a064403481b707ce156c0b3815908a6055c08a808d014a037c44283c7065202ac2648196811305f40cf80c3001611bc09f818104da059c0c8806901660222061c17d036605b2059c52d00f102260ca90f480d301a40d7861d028d01a60a386210185018e59d8cf0804f0dec0dd4001804e01a400081db035d01467708091029206c47d9400180d2009c0c5802700d2018c452893b00a20224000405180c62294013806902f600440284063804e01a4150801100c60602013c02b0166009c8d0835e816701a4038c1a9035d01a605986bb09ee11b422c8071024a03ac034801b004e07bc39f4069818e13dc35d807101d61164034831501b21cb2063c0c700d301a48f040c789ee1aec03880eb06fe116408e812508da0b9499e8291018e3404260914f0acd02ce0388251057a1aec27b846d08b2049408e80eb03de100c05940d981aa06c464e408d8d520232068c3cd0b1e036a061c1dd027d02362968804810f05e421f816c809308941b6887c80470124008810d02ce00440868023022a0562011c6f90a86160c37c81130fd6008c07980c30609008e089854302fe021c40180870bda044c2a1817f01a2220c3f5808701361d5c129867b05f2183c0118223116e1d7c0d080d904c60424335878f15dd021e39380d100461be418281130a8605fc0d091e7010e4adc30c87eb02fe0c141358153011a051c0a0813f02e20a641658773045504260ca810881a3044c06880230a8605fc0d0800b234503462a18646809305140898011009214fc089801102ee006c308840f01a21a6431d880683df0f7c0fb41ed8696078a0edc1cb030107660ec8a67175217c45cf41d983b217942ef8ba283b32bbc2ec8a64820f041c0e68aee83af05b42a7816e830f14ac297818680770e6401d41d1874a00ea0e7c3b1007501ae035803a839b17ac01d41cb8bee00ea0e4c3a30075071e1d5803a838b139c01d41c18bfa00ea0dfc5ef007503a636380e8837b182c13f402b857a00aa094c129002106de03c853102b1060e196803a82570ef4095803a82ab194433a414b830605540a586290201029e0ba854502cd01660538058835f029c69d40a9814e02a20d6c0a70c59018e053806281ff029c07f40a5814e0292015c0a7005503e605380f880cf029c0334051814e01420d4c0a7067902ae05380aa813f029c04f41a5814e0832044c0a70111068e05381f0833f029c0d4408b814e022a0cec0a704f1066e05388e88333029c4344195814e) (q (ReplayFast.packedGroup 6 0x14e04f8052803f022c081811b010900460088001016a1cd422d8482801f007c007400381fa000a03fc07f0005007600f801c805f00bc00140ed803e03b204cc01f013101ce0398002806f007c01b40e981d2000a016c02d0005006600c8002820b007c09040ff803e47aa02fc01f00bd03e600f82d081e7007c2d040eb803e0572073c01f0ad1039600f83a081c7007c18440df803e214a06ec01f10b9036e00f884a81b3007c47b40d7803e4c1a06ac01f13a5034e00f8c8281a3007c8d540cf92a6000a064d2750005031e9008002818745bc00140bfa442000a05dc615000502de09d800281670f2400140b18a0a000a055c4fd000502a63658002814f1bc400140a58d8e000a051c6c50005027e35d8002813b1ae4001409b8a06000a04bc6ef0005025600f8c008127007c4ef4091803e2a0a047c01f1189023600f8c0c8117007c6044089803e29f2043c01f17fd021600f8bfc8103007c4ed407d803e0b9203dc01f051501c600f8a8480df007c523406d803e2dd2034c01f1845019e00f8c1880cb007c60f4063803e306a02ec01f182d016e364800280b3140400140578006007c89580d7018a059421a87ee80ab000c09d822c80a3007c02e404f803e08f2025c0030176012a026c0010085012600180010a06010e0298004800f007c544800703662b52012c2a10009001e00f800715ba00940218aa7000a01240c18053040a00048f58ab506ae071485c40498006001c56e927515ca012455a88670bb22bba024c00314de49d457286b50086001c56e8025154e14e4198804715821144268812f10f21eb43dc92810939011e05d8002800f000c00f80250de200bc1328ae500920af40168ab51582195400381dd09a2011a024c0030de200941328ae5005e041a012c00309f614140128add028606fc572827b15dd00960018043154e2bac2808ab50a7213ec5608505023621e43d9851f005e2bbc0828024808f01741459086808700fc2a08003000a014c27d803080830014000801b00a500fe8828002807b000c01e802f1a32072c56a403d9a4a070456a403b838a3bda01ac01f0b6d005600f8014804f007c0d58c088047008474e401f80060ac4002400d84063a22002c003006a009c00280230dde45bc16d92ff007e17b43f0800d0cee007c03c40238006003437980850b79007e0118eea801b0b94002c03b003e00f400293031fdd0016002800d0c2600ee0028027001a00d468f800309fa007c40040058006009c00f921f007a000c013801f008e475c002804d243e0f4c01a93031fde0e0c0d98354804f007c102842d00823b82006c01f001a08142d6804726d6001402a801f085a3b842d680270e5e010a013c01f085a00ec770400d8006487c00185ad008e007c027800d08da1c14013865d036a10dc21a8282804f000c006846d008e16b49b58005003e00d401380cf00a9009e00185ad009e0034024931108da011c00f802716ce195c80e908d2126147403c4027809e003402385ad26d600142d880508047008c01340519ff642cc24890b08093000c23680470b5a4dac002801f006a4b7c32b80cf0091003602385ad26d600341bc80510b5d003602780470b5a4dac00f8057001a197406a8437086a04e49739092801b00142d6800c80af16b402d404f808e16b49b5804f00ae016402dc0470bda197a02cc0050b5a007c02c800d8cc24cd40269311076a0ee48469089001a423a02cc5ad003e197421a933480af000c023801f006a11b4382865d19d206d421b8056809f0de402385ad26d6007c01a804f00b2016c84a82570b5d016e2d8800480b3000c00f803508da033c4008ce8809f011c2d6936b006a013c0288ce900b201f485740598ae615d48544057a1260ea48484051800a0ee402840558b624252028c5b110c9013e02385ad26d616ba024c00500ca3774248892a808f000c02382590ca6012201dd08b0076423a01fc00305b600fa023c0d3008d01360f281ff04ce01dc8364023804607a4031404981a60b94023c01f0042014200fc003003e1bcc49a4027a3a22e7200fc003009a00bc8f5803502ba007c21681dd243e0a2c425802710ba1bf402380490e562b0c839402780061ae46cc86e70491007e001804d005e47ac05b802700d6077415e828b003e4b1c37e86b91b3209742c881e10dce070c1518c0300c20372013c04d03ba000c026802f23d60a2c42580271dad01360018853006a05748f5800f0be2217416d81b31845011667884d71a3d00d60018dc9006a01148f5804d0396214a026c003006a01148f5806b085a00bc0ee80fd0516212c37e885d1dae011c024c26f026d00d601a80458136000a01ac2e50069010e84481d1211d01060e7908e806b000c1f68035007b0a8c2e1824e806b000c1f69303006a14142168090806b008408b4031a18a000a013c26f12bd008e560854f15a900560418c088027004498187d50909004600185470a7e11b4983400f90a6177c8f5400b800611b402e400984ca000e00781dd001e000c00580090359000e001819d05160acc008879e80130024007802b0045003e00980090002005400784ee802b05c40048013032206bc001803d0652009c00d811f02fa0b2403c8147013e061c00a40278026002409187a103aa03d492f80010a1e004c00180ff12d1003e00780528047) (ReplayFast.packedGroup 6 0x1984001400b8016000c102842d003a003c0f5802f004202fc014801f1dde01ac048814300e10086013801d009e003e017800f01b90076017801d01fe072c06f401d803a00bc01380070042007c318803500750086003801d005e08142168021017e00a40264021800e00ec013400b840a10b4010800b000600bc03f802900560432005c021000601fc318801d006a002c0d580e28017001c01d800a804308142168023006e03740f58051004a02fc0104051840a10b4011803701ba07ac0018631006a013e003803b805e0814216803b01d2072c0964023804600de0e680068047001c06e8205085a00dc010802f00d6008c0148f3b1ddd00de06e8205085a000c0178029006e01360358eee806f046c01b400d801a015a000c00100a5007e000801e809700040854049801a0152023c00101d9002600680088087000466240418002489201fc00d242d00de000879a806b0034880402d801a02da014c00106ad009e000808a804b000404240238002331a010c00119a1006e0008cd2802f0004659401580020034061808d244a022c00484c91bea1eb43e1805d21be02541e680648027030c676400d812e000a002c02f000701f40068003000a045400380150026038c00b8021038202ac00d40218006044c0098005022a038c0108139125221440608549004a4aca010c0430006044c0068013000a04540718017003600942f885e500f6036c06f80dd04de183c98a83b9013d006e00d80a90be2179406f806101b9006e04e85e501b900560108007002a00340018005022a00a40118080802b001c0068003000a0454077801501250036003800d0046000c089802700fa006c139802d0c1e46640bf8543005500b612987eb005706cc0754027801a09cc0118003000a045403e80e30292008476c4023804e000c03d81dd01fa017c002811501c6008c09c8047009d009e03d8025005100360068013004e00a6001811300f601f45af82351252008e09e81490045009e009807d0037005401080ee802b00040018113262a0f2c00a919910a204e409992c30a9202dc8a5810c802b05cc101813d004500360018005022a28fa002c0050002022c0938cdc800b0004045808300020014001804700e602943478015004e044c067854301420414395800c800b0004001811300f60424002800b008e02c400a800d04a61fac0008026802b000405381d30a86009a006c11301e2053449f400b80020052002c0010116001403980828007002c00d8003000a01cc0ee81c1037e2b2c0d980908007002c00d800d000607740148007000217c42f2804109a2331a014c00d0036011c0ee80b1000601f400580291f7a4c0c0ec87fb008100a606e85d901bd0036005801b001a001c0ee803e804b17c40ee80de801b002c0d98be101d60b240068007173a33a413982f6801b00b40008cc50d5248940038b9d04ea4d1a005caef00fa004c006807700be002c034801300fa009402380b1027202b2012c1b31a49006e00d8029005601ec01b80470162032402881d9008204bc01284d11f624c0c7f54025800201ec0128f8325fe00d47d74041808e012c2ec85e5157500de0148037000e00fe2f88066806f00a401b803d8366346201bc5f1000d00ae00080050052070403980ff177a0e3c912802b01c206fc048402b80de06cc5274029803600a40e080068053000403d801b005a00ac045808d00a2040c036803701ca00a201bc0010116489429c803f0006021c2f280888057039400d802d00f601440158afb1672036c17b8b028057000403e8007005a189c01580251b3e3ebc2f2803501ba114426880c9244a2212015c07d01ce00947d74029825e114426888851c3236d404c8d9e803701f40098aef00f600360108025001a3eba005c205085a2bbc035800b00272ecc034400b804a3a22000c00b0026000495f4013809a026c005807d2186004c005800101ce153c03c4013809a026c005807d21860004026809b0026002c00d80e709ae40340d98037015e005e06c808e802306cc031400b8016005c075400b8002002c00b8ce88017005c00085610016000402180b30092004c0208be10db601f403a80790022115c06580af173a03e414a800b000200f45ce802b0166006c8e98d191a3e323405a87b0802f002c29f80590b0d002e02d8017025601341a580970146016c0008013002e006c01580a70ac2078c01480af00f6002c08780d48147013437480970dce016c07980a3069600940ea88e281471ba402d8116802f0134374805b002e004455080c5223a0f1408880250909005e026802b012e1b9c0518029002e03cc0f140a38dd21b84051805b01ea0ba406682970d46044408bc02509150446000805b002601341db847902c50336026802b0dd2016c0f680cc81eb01341ba86e900b6075407a89bc818f1bac0634057862a015a01dc06b0075014e01a84e301d50016029800481330264002407380e60012074c0e90009029605280048147028c002405b80b60012087c24302d605a44d740d381a62b6a086c10d0392071c77a410da16e073c77740b58a5614bc6464061800a1ba437086e7013a164403086fb054202d40bf41098116145c52541078162026c66240d5811a03541a341038c36019207ec05f0e6102d60879162813f02746e74027804e284a042c0271415))) (q (ReplayFast.packedGroup 4 0x32400b81b3173a33a469091d308a21b5c2c68014803702f400940178016003406481b30085004e006800f80160014064801c801b002c00280010072003c0038017174a07a400d8a2f0006030c009800d00461bf400f4023800a019c72d803c803f002c0028ba5025e019c003801f016200f200fc0b91fbe034409c401b800a06ac0334017801e177c003400d801613240618023001a007a007c0050016000401c8bab003634bc0318025001e350c0618017017e33c464d81f50f5a1dac45c8be8804b018c0d58a36802f002c26480c300460112006c56d0096138c00b4001804a15b4006807d000215dc77a4025804a00b40054025801a132400f802380160024024857e803f010c2688ce8802b03ac5f0829507ae223a006c00b000a00340588015003b00f40334015800a002c003800d000602c4055801d004e023402e806d01ae01e42a785230a92177c023801500c5007600e800b001a06cc083401d8016003405880ab003a06cc674401d80160034058801d004207d43d6876b0046002c00680b11172007a010c1b319190076005800d01621a9c00e8021004706cc5ce40218016003400180bb04d602c40209345003f06cc5f0401d80160034058861d24e5003600580090006030c003801d01ee03ec00683c4803b0f0c005c00b001f) (q (ReplayFast.packedGroup 3 0xb404e8d1919d2004c0dd8019173a323400b812f0662034c3328dbb2319001e002800d001e001c00885df1a310046001800b018e057c03b8000801f00340058d1f016200942a18030801b000c0058001002a030c0068063011a004c00481b900da094c04a83bb025e35b40198078801b00340028015001e34ba006c00100160034008800907760ee4009801b002e2c84080856d0041005e00b800a8037002c07280178c6600fa008c011002b001400381b30bbe019a009c00100ee02ea006c1b3004d0006005800d000600b406480010072004c013808d00ca017400d80950c6200d406b40138016004c353800d005a) (ReplayFast.packedGroup 0 0x2c0028001001a001c00482530006032408383b90776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38578 : (runProg 6 (evenMask 217) (s38578,get4 s38578 0) p38578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h52 h63 h64 h76 h80 h82 h84 h90 h91 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s38578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7261,(R u1 Z5 1)⟩,⟨(R u52 Z980 52),(R (R Z5011 u63 63) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1956,(R (R Z5607 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u52 Z2689 52),Z6468,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7717,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5120 u84 84),Z1222,Z1222⟩,⟨Z2180,(R Z5730 u109 109),Z2180,Z2180⟩,⟨(R u57 Z2939 57),Z6732,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4484 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1654 u94 94),(R Z5233 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2280,(R Z5820 u109 109),Z2280,Z2280⟩,⟨Z3320,Z6859,Z3320,Z3320⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1813,(R Z5457 u91 91),Z1813,Z1813⟩,⟨(R Z2503 u80 80),Z6036,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3614,Z7040,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R (R Z7357 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z1079,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),(R Z6533 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z287,(R (R Z4316 u91 91) u93 93),(R Z7751 u28 28),Z287⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5144 u84 84) u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2216,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2216,Z2216⟩,⟨(R u121 Z2963 121),Z6758,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,(R (R Z4550 u63 63) u127 127),Z484,Z484⟩,⟨(R u65 Z1701 65),Z5265,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2316,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2316,Z2316⟩,⟨Z3376,Z6890,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),(R Z4914 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R (R Z5495 u91 91) u117 117),Z1829,Z1829⟩,⟨(R u52 Z2572 52),Z6128,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3675,(R Z7097 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R Z7590 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5673,Z2047,Z2047⟩,⟨Z2828,(R Z6612 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4367 u63 63) u91 91) u127 127),Z7781,(R u71 Z320 71)⟩,⟨Z1464,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1464,Z1464⟩,⟨Z2238,Z5771,Z2238,Z2238⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z550 12),Z4604,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1746,Z5296,Z1746,Z1746⟩,⟨(R u126 Z2388 126),Z5866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6919,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2652,(R Z6216 u104 104),Z2652,Z2652⟩,⟨Z3724,Z7146,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4132 u84 84) u91 91),Z7627,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z5703 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,Z6700,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4416 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1579 u63 63),(R Z5184 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2254,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3195 126),(R Z6839 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z625,(R (R Z4670 u63 63) u127 127),Z625,Z625⟩,⟨Z1764,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1764,Z1764⟩,⟨(R (R Z2448 u109 109) u127 127),Z5960,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3531,Z6975,Z3531,Z3531⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4991,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1920 u117 117),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u52 Z2671 52),Z6292,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3778,Z7232,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7278 u104 104),(R u1 Z13 1)⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1969,(R (R Z5616 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2731,Z6484,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4207,(R Z7733 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u122 122),Z5735,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2943 57),Z6739,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4496,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,(R (R Z5246 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2290 u76 76),(R (R Z5828 u109 109) u117 117),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3326,Z6866,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4726 u63 63) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1817,(R Z5466 u91 91),Z1817,Z1817⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z3635,(R Z7048 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3966,(R Z7378 u104 104),(R u65 Z29 65)⟩,⟨Z1100,Z5040,Z1100,Z1100⟩,⟨(R u7 Z1996 7),Z5654,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z293,(R Z4332 u91 91),(R (R Z7759 u28 28) u104 104),Z293⟩,⟨Z1359,(R Z5148 u84 84),Z1359,Z1359⟩,⟨Z2221,(R Z5753 u109 109),Z2221,Z2221⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6767,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,Z4568,Z493,Z493⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨Z2348,(R Z5853 u117 117),Z2348,Z2348⟩,⟨Z3384,Z6894,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u80 80),(R Z4919 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1833,(R Z5500 u91 91),Z1833,Z1833⟩,⟨(R u82 Z2605 82),(R Z6152 u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3694,Z7104,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R Z7594 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5061 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2054,Z2054⟩,⟨Z2838,(R Z6636 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z325 71),(R Z4380 u93 93),Z7791,(R u71 Z325 71)⟩,⟨(R u62 Z1504 62),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2242,(R Z5775 u117 117),Z2242,Z2242⟩,⟨Z3116,(R Z6819 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z4620 u63 63) u127 127),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1752,(R (R Z5302 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u126 Z2394 126),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4971 u93 93) u109 109),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1876,(R (R Z5528 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2658,Z6244,Z2658,Z2658⟩,⟨Z3738,(R Z7163 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4148 u84 84),(R Z7648 u28 28),(R u12 Z158 12)⟩,⟨Z1177,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1177,Z1177⟩,⟨Z2151,(R (R Z5707 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u52 Z2885 52),Z6715,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4440 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5188 u84 84) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u12 Z2258 12),(R (R Z5801 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3202 126),(R Z6844 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4680 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1787,(R (R (R Z5427 u91 91) u93 93) u117 117),Z1787,Z1787⟩,⟨(R Z2452 u127 127),Z5984,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3551,Z6985,Z3551,Z3551⟩⟩,⟨⟨Z926,Z4995,Z926,Z926⟩,⟨Z1924,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1924,Z1924⟩,⟨(R u52 Z2675 52),Z6416,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3799,Z7241,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨Z1047,Z5019,Z1047,Z1047⟩,⟨(R Z1974 u104 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2740,Z6504,Z2740,Z2740⟩⟩,⟨⟨Z262,Z4228,(R Z7737 u28 28),Z262⟩,⟨(R Z1234 u84 84),(R Z5132 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2196,(R Z5739 u117 117),Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z6744,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R Z4510 u63 63) u127 127),Z436,Z436⟩,⟨(R u1 Z1674 1),Z5253,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2294 u76 76),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3341,(R Z6874 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4732 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1821 52),(R (R Z5477 u91 91) u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2535 121),(R Z6084 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7056,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4064 u91 91),Z7575,(R u65 Z33 65)⟩,⟨(R u82 Z1109 82),(R Z5047 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2019 71),(R (R Z5662 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2812 126),Z6576,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,(R Z4344 u91 91),(R Z7765 u28 28),Z297⟩,⟨(R u90 Z1433 90),(R Z5154 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2225,Z5759,Z2225,Z2225⟩,⟨(R u57 Z3022 57),(R Z6774 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4582,Z519,Z519⟩,⟨Z1729,Z5275,Z1729,Z1729⟩,⟨(R u62 Z2358 62),(R Z5857 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4925,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u52 Z1837 52),(R Z5506 u91 91),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2620 52),Z6184,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3710,Z7124,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4110,Z7599,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1148 7),(R Z5070 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5694 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,(R Z6656 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4390 u93 93) u109 109),(R Z7808 u104 104),(R u71 Z329 71)⟩,⟨(R u62 Z1516 62),(R Z5175 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2246 12),Z5780,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6825,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4636 u109 109) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1756,(R Z5307 u117 117),Z1756,Z1756⟩,⟨Z2408,Z5890,Z2408,Z2408⟩,⟨Z3500,Z6928,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z854 65),Z4979,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5549 u93 93),Z1888,Z1888⟩,⟨(R Z2662 u116 116),(R Z6256 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,Z7176,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4171 u84 84),(R Z7693 u28 28),(R Z189 u76 76)⟩,⟨Z1197,(R (R Z5103 u84 84) u93 93),Z1197,Z1197⟩,⟨Z2161,Z5712,Z2161,Z2161⟩,⟨Z2908,(R Z6721 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4465 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1608,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1608,Z1608⟩,⟨(R u12 Z2262 12),(R (R Z5810 u63 63) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3302 126),Z6849,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4696 u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1791,(R Z5431 u91 91),Z1791,Z1791⟩,⟨Z2459,Z6000,Z2459,Z2459⟩,⟨Z3589,(R Z6993 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z943,Z5000,Z943,Z943⟩,⟨Z1931,Z5588,Z1931,Z1931⟩,⟨(R u52 Z2679 52),(R Z6432 u104 104),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3818,(R Z7249 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7329,(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5028 u63 63) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,Z6519,Z2772,Z2772⟩⟩,⟨⟨Z268,Z4248,(R (R Z7743 u28 28) u104 104),Z268⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,Z5744,Z2207,Z2207⟩,⟨(R u121 Z2959 121),Z6753,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4532,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2306,(R (R Z5842 u63 63) u127 127),Z2306,Z2306⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4908 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z6108,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7062,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,Z7585,(R u1 Z37 1)⟩,⟨Z1118,(R Z5051 u117 117),Z1118,Z1118⟩,⟨(R Z2024 u104 104),Z5666,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2818 126),Z6592,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4360 u91 91),Z7772,(R u7 Z315 7)⟩,⟨Z1455,(R Z5158 u84 84),Z1455,Z1455⟩,⟨Z2233,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2233,Z2233⟩,⟨(R u121 Z3046 121),Z6809,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4592 u109 109),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1740,(R (R Z5284 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u62 Z2365 62),(R (R Z5861 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z6908,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),(R Z4953 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R (R Z5513 u93 93) u109 109),Z1853,Z1853⟩,⟨Z2630,Z6200,Z2630,Z2630⟩,⟨Z3716,Z7138,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4118 u63 63) u127 127),Z7604,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5089 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z5699,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2874 u117 117),(R Z6676 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4400 u93 93),(R Z7845 u104 104),(R u71 Z333 71)⟩,⟨Z1564,(R Z5180 u84 84),Z1564,Z1564⟩,⟨Z2250,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2250,Z2250⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6830,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R (R (R Z4646 u63 63) u109 109) u127 127),Z615,Z615⟩,⟨Z1760,(R (R Z5311 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2426 u63 63),Z5918,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3519,Z6965,Z3519,Z3519⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4987 u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1897,(R (R Z5561 u93 93) u109 109),Z1897,Z1897⟩,⟨(R u52 Z2667 52),Z6272,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3760,Z7216,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4179 u84 84),Z7702,(R (R Z193 u76 76) u84 84)⟩,⟨Z1206,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1206,Z1206⟩,⟨Z2171,(R (R Z5716 u63 63) u127 127),Z2171,Z2171⟩,⟨(R (R Z2927 u104 104) u116 116),Z6725,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z387,Z4471,Z387,Z387⟩,⟨Z1637,(R Z5220 u91 91),Z1637,Z1637⟩,⟨Z2273,(R (R Z5815 u63 63) u127 127),Z2273,Z2273⟩,⟨(R u126 Z3306 126),Z6853,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,(R (R Z4707 u63 63) u127 127),Z683,Z683⟩,⟨Z1797,(R (R Z5450 u91 91) u117 117),Z1797,Z1797⟩,⟨(R Z2475 u64 64),Z6016,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,Z7021,Z3609,Z3609⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5006,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1948,(R (R Z5597 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u52 Z2683 52),Z6452,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3827,(R Z7254 u28 28),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,Z7262,(R u1 Z6 1)⟩,⟨(R u52 Z989 52),Z5012,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1957,Z5608,Z1957,Z1957⟩,⟨(R u52 Z2691 52),Z6472,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7723 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5121 u84 84),Z1223,Z1223⟩,⟨(R Z2183 u122 122),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4485,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2282,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2282,Z2282⟩,⟨Z3321,Z6863,Z3321,Z3321⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1814,(R Z5459 u91 91),Z1814,Z1814⟩,⟨(R (R Z2504 u80 80) u104 104),Z6040,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7358 u28 28),(R u65 Z26 65)⟩,⟨Z1080,Z5036,Z1080,Z1080⟩,⟨(R u7 Z1992 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),(R Z6536 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z288,(R Z4319 u91 91),(R Z7753 u28 28),Z288⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5145 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6759 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),Z4554,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2318,Z5850,Z2318,Z2318⟩,⟨Z3378,(R Z6891 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R Z4916 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1830 52),(R Z5496 u91 91),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2585 u18 18),Z6136,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3689,Z7098,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R Z7591 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R (R Z5058 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2051,Z5678,Z2051,Z2051⟩,⟨Z2829,Z6620,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7787 u104 104),(R u71 Z321 71)⟩,⟨Z1469,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1469,Z1469⟩,⟨Z2239,Z5772,Z2239,Z2239⟩,⟨(R (R Z3094 u28 28) u64 64),Z6815,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4612,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1749,(R (R Z5297 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u126 Z2390 126),(R (R Z5867 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4966 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5522 u93 93),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2655,Z6220,Z2655,Z2655⟩,⟨Z3733,(R Z7147 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4136 u84 84) u93 93),(R Z7633 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5095 u84 84) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u109 109),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2881,Z6708,Z2881,Z2881⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5185 u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u12 Z2255 12),Z5796,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3197 126),(R Z6840 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z626,(R (R Z4671 u63 63) u127 127),Z626,Z626⟩,⟨Z1765,(R (R Z5424 u91 91) u93 93),Z1765,Z1765⟩,⟨(R Z2449 u109 109),Z5964,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3545,Z6976,Z3545,Z3545⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4992,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u52 Z2672 52),Z6404,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3780,Z7235,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R Z7283 u104 104),(R u1 Z14 1)⟩,⟨Z1041,Z5016,Z1041,Z1041⟩,⟨(R Z1971 u104 104),Z5618,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2732,Z6492,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,(R Z7734 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u84 84),(R Z5127 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2188 u122 122),Z5736,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),Z5247,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2291 u76 76),(R Z5829 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3328,Z6868,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4728 u63 63) u127 127),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1818,(R Z5471 u91 91),Z1818,Z1818⟩,⟨(R u57 Z2509 57),Z6068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7049,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u84 84),(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨(R Z1102 u18 18),(R (R Z5041 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1997 7),Z5658,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),(R Z6560 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,(R Z4334 u91 91),(R (R Z7760 u28 28) u104 104),Z294⟩,⟨(R Z1363 u28 28),(R Z5150 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2222,Z5754,Z2222,Z2222⟩,⟨Z3018,Z6770,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z496 12),(R Z4576 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1723,Z5271,Z1723,Z1723⟩,⟨(R u62 Z2351 62),Z5854,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u52 Z1834 52),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6160,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3696,(R Z7108 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R Z7596 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5063 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z5691,Z2055,Z2055⟩,⟨(R Z2849 u63 63),Z6640,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4382 u93 93),Z7793,(R u71 Z326 71)⟩,⟨(R u62 Z1509 62),(R Z5172 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2243,Z5776,Z2243,Z2243⟩,⟨(R (R Z3118 u116 116) u122 122),Z6820,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z4624 u109 109),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1753,(R Z5303 u117 117),Z1753,Z1753⟩,⟨(R Z2396 u109 109),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3471,Z6924,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4975 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1877,Z1877⟩,⟨Z2659,Z6245,Z2659,Z2659⟩,⟨Z3739,Z7167,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4154 u84 84),Z7654,(R u12 Z161 12)⟩,⟨Z1182,(R (R Z5099 u84 84) u91 91),Z1182,Z1182⟩,⟨Z2157,(R Z5709 u109 109),Z2157,Z2157⟩,⟨Z2888,Z6718,Z2888,Z2888⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4448,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2259,Z5804,Z2259,Z2259⟩,⟨(R u126 Z3207 126),(R Z6845 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4682,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1788,(R (R Z5428 u91 91) u93 93),Z1788,Z1788⟩,⟨(R (R Z2453 u109 109) u127 127),Z5988,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3572,Z6986,Z3572,Z3572⟩⟩,⟨⟨Z938,Z4996,Z938,Z938⟩,⟨Z1925,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1925,Z1925⟩,⟨(R u52 Z2676 52),Z6420,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3801,Z7244,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7323,(R u1 Z18 1)⟩,⟨Z1049,(R (R Z5020 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1975,Z5632,Z1975,Z1975⟩,⟨Z2741,Z6508,Z2741,Z2741⟩⟩,⟨⟨Z263,Z4232,(R Z7738 u28 28),Z263⟩,⟨Z1235,(R Z5133 u84 84),Z1235,Z1235⟩,⟨Z2198,Z5740,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4516,Z440,Z440⟩,⟨(R u1 Z1675 1),(R Z5254 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2297,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2297,Z2297⟩,⟨Z3351,(R Z6875 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4904 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7058 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4068 u93 93),(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨Z1112,Z5048,Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z5663,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2813 126),Z6580,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R Z4348 u91 91),(R Z7767 u28 28),Z298⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5155 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2226,(R (R Z5760 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z6776,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4586 u63 63) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1734,(R (R Z5276 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u62 Z2360 62),(R Z5858 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4929 u109 109),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u52 Z1838 52),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2623 52),Z6188,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3712,(R Z7128 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R Z7600 u104 104),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5695,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2858,Z6660,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4392 u93 93) u109 109),Z7822,(R u71 Z330 71)⟩,⟨(R u62 Z1520 62),(R Z5176 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2247,(R (R Z5782 u63 63) u127 127),Z2247,Z2247⟩,⟨(R (R Z3123 u116 116) u122 122),Z6826,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z599,(R Z4640 u109 109),Z599,Z599⟩,⟨Z1757,(R Z5308 u117 117),Z1757,Z1757⟩,⟨Z2412,Z5902,Z2412,Z2412⟩,⟨Z3501,Z6960,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z856 65),Z4982,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1893,Z1893⟩,⟨(R Z2663 u116 116),Z6260,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7178 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4172 u84 84),(R Z7694 u28 28),(R Z190 u84 84)⟩,⟨Z1200,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1200,Z1200⟩,⟨Z2162,(R Z5713 u117 117),Z2162,Z2162⟩,⟨Z2913,Z6722,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4466 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u16 Z1609 16),(R Z5210 u91 91),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2269,(R Z5811 u117 117),Z2269,Z2269⟩,⟨(R u126 Z3303 126),Z6850,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,Z4700,Z657,Z657⟩,⟨Z1793,(R Z5440 u91 91),Z1793,Z1793⟩,⟨(R u16 Z2461 16),Z6004,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3594,(R Z6995 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5001 u63 63) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,Z5589,Z1937,Z1937⟩,⟨(R u52 Z2680 52),Z6436,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3821,(R Z7250 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5029 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2774 62),Z6520,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z269,(R (R Z4250 u63 63) u127 127),(R Z7747 u28 28),Z269⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5138 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2210,(R (R Z5746 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z2960 121),(R Z6754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,(R Z4540 u117 117),Z473,Z473⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2308,Z5844,Z2308,Z2308⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z4909 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1826 52),(R Z5492 u91 91),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2556 u117 117),Z6120,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,(R Z7063 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4076,Z7587,(R u1 Z39 1)⟩,⟨(R u82 Z1121 82),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2041,(R Z5668 u117 117),Z2041,Z2041⟩,⟨(R Z2821 u117 117),Z6600,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4362 u91 91),Z7775,(R u7 Z317 7)⟩,⟨Z1458,(R Z5159 u84 84),Z1458,Z1458⟩,⟨Z2235,Z5768,Z2235,Z2235⟩,⟨(R u121 Z3047 121),Z6811,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4595,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1741,(R (R Z5288 u109 109) u117 117),Z1741,Z1741⟩,⟨(R u62 Z2367 62),(R (R Z5862 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,Z6909,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z825 1),(R Z4954 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1859,(R (R Z5517 u93 93) u117 117),Z1859,Z1859⟩,⟨Z2631,Z6204,Z2631,Z2631⟩,⟨Z3718,(R Z7140 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4119 u63 63) u127 127),Z7612,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5091 u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6680 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4402 u93 93),Z7850,Z334⟩,⟨Z1574,(R Z5181 u84 84),Z1574,Z1574⟩,⟨(R u12 Z2251 12),Z5786,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6834 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z620,(R (R (R Z4648 u63 63) u109 109) u127 127),Z620,Z620⟩,⟨Z1761,(R (R Z5312 u63 63) u127 127),Z1761,Z1761⟩,⟨(R Z2427 u63 63),Z5930,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3522,Z6970,Z3522,Z3522⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4988,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1898,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1898,Z1898⟩,⟨(R u52 Z2668 52),(R Z6276 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3762,(R Z7217 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,(R Z4180 u84 84),Z7704,Z194⟩,⟨Z1207,(R Z5115 u84 84),Z1207,Z1207⟩,⟨Z2173,Z5718,Z2173,Z2173⟩,⟨(R Z2928 u104 104),(R Z6726 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4472,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1639,(R (R (R Z5221 u63 63) u91 91) u127 127),Z1639,Z1639⟩,⟨Z2274,(R (R Z5816 u63 63) u127 127),Z2274,Z2274⟩,⟨Z3317,Z6856,Z3317,Z3317⟩⟩,⟨⟨Z685,(R (R Z4708 u63 63) u127 127),Z685,Z685⟩,⟨Z1799,(R Z5452 u91 91),Z1799,Z1799⟩,⟨Z2481,Z6020,Z2481,Z2481⟩,⟨Z3610,(R Z7030 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z969 u91 91),(R Z5008 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨(R u52 Z2684 52),(R Z6456 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3830,(R Z7256 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,Z7266,(R u1 Z7 1)⟩,⟨Z1023,(R Z5013 u109 109),Z1023,Z1023⟩,⟨Z1960,Z5610,Z1960,Z1960⟩,⟨Z2723,(R Z6476 u104 104),Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4200 u93 93),Z7727,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R Z5122 u84 84),Z1224,Z1224⟩,⟨(R Z2185 u122 122),Z5732,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2941 57),Z6737,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4488,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5235,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2285,(R Z5825 u109 109),Z2285,Z2285⟩,⟨Z3322,(R Z6864 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4722,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1815,(R Z5462 u91 91),Z1815,Z1815⟩,⟨(R (R Z2505 u80 80) u104 104),Z6052,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3620,(R Z7043 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7359 u28 28),(R u65 Z27 65)⟩,⟨Z1086,(R Z5038 u117 117),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),(R Z6544 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z289,(R Z4328 u91 91),(R (R Z7754 u28 28) u104 104),Z289⟩,⟨Z1352,(R Z5146 u84 84),Z1352,Z1352⟩,⟨Z2219,(R (R Z5751 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6760,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4560 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1704 65),(R (R Z5267 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2319,(R (R Z5851 u63 63) u127 127),Z2319,Z2319⟩,⟨Z3380,Z6892,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4917 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1831,Z1831⟩,⟨(R u82 Z2593 82),Z6144,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3690,(R Z7102 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4090 u109 109),(R (R Z7592 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5679 u63 63) u127 127),Z2052,Z2052⟩,⟨Z2832,Z6628,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z322 71),(R Z4372 u93 93),(R Z7788 u104 104),(R u71 Z322 71)⟩,⟨Z1470,(R (R Z5169 u84 84) u109 109),Z1470,Z1470⟩,⟨Z2240,(R (R Z5773 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3104,Z6817,Z3104,Z3104⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4614,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1750,(R Z5299 u117 117),Z1750,Z1750⟩,⟨(R u126 Z2391 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z6921,Z3447,Z3447⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4967 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5524 u93 93) u109 109),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2656,Z6224,Z2656,Z2656⟩,⟨Z3735,(R Z7153 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4140 u84 84),(R Z7646 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5096 u84 84) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5705,Z2136,Z2136⟩,⟨Z2882,Z6713,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2256,Z5799,Z2256,Z2256⟩,⟨(R u126 Z3198 126),(R Z6841 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4672 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1773,(R (R Z5425 u91 91) u93 93),Z1773,Z1773⟩,⟨(R (R Z2450 u109 109) u127 127),Z5968,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3547,(R Z6977 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z917,Z4993,Z917,Z917⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5577 u93 93) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u52 Z2673 52),Z6408,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3782,Z7237,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7287,(R u1 Z15 1)⟩,⟨Z1044,(R Z5017 u117 117),Z1044,Z1044⟩,⟨(R Z1972 u104 104),(R (R Z5624 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2735,Z6497,Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4221 u109 109),(R Z7735 u28 28),Z247⟩,⟨(R Z1231 u84 84),(R Z5128 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2189,(R (R Z5737 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z6742,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4502,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),Z5248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2292 u76 76),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3337,(R Z6869 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4730 u63 63) u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1819,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1819,Z1819⟩,⟨(R u57 Z2512 57),Z6076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7050,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,Z7569,(R u65 Z31 65)⟩,⟨Z1105,Z5044,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z5659 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),(R Z6568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z295,(R (R Z4338 u91 91) u109 109),(R (R Z7762 u28 28) u104 104),Z295⟩,⟨(R Z1364 u28 28),(R Z5151 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,Z5755,Z2223,Z2223⟩,⟨(R u57 Z3020 57),Z6772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4578,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1724,(R Z5273 u117 117),Z1724,Z1724⟩,⟨(R u62 Z2354 62),Z5855,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R Z6896 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4923 u93 93),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u52 Z1835 52),(R (R Z5503 u91 91) u117 117),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3707,Z7112,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4105 u117 117),Z7597,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1145 7),(R Z5064 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2056,(R (R Z5692 u63 63) u127 127),Z2056,Z2056⟩,⟨(R Z2850 u63 63),Z6644,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4384 u93 93),(R Z7798 u104 104),(R u71 Z327 71)⟩,⟨(R u62 Z1510 62),(R Z5173 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2244,Z5777,Z2244,Z2244⟩,⟨(R (R Z3119 u116 116) u122 122),Z6822,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4628 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1754,Z5304,Z1754,Z1754⟩,⟨Z2401,(R (R Z5872 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3472,Z6925,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R Z4977 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1879,Z1879⟩,⟨(R Z2660 u116 116),Z6248,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3750,Z7171,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4160 u84 84) u109 109),(R Z7688 u28 28),Z164⟩,⟨Z1193,(R (R Z5100 u84 84) u91 91),Z1193,Z1193⟩,⟨Z2159,Z5710,Z2159,Z2159⟩,⟨(R u52 Z2897 52),Z6719,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4460,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5190 u84 84),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u12 Z2260 12),(R (R Z5806 u63 63) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6847 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z652,Z4684,Z652,Z652⟩,⟨Z1789,(R (R Z5429 u91 91) u93 93),Z1789,Z1789⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3574,Z6991,Z3574,Z3574⟩⟩,⟨⟨Z940,Z4997,Z940,Z940⟩,⟨Z1926,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1926,Z1926⟩,⟨(R u52 Z2677 52),Z6424,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3805,Z7245,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7325,(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),Z5022,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u104 104),Z5635,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2743,Z6512,Z2743,Z2743⟩⟩,⟨⟨Z265,(R Z4240 u117 117),(R Z7740 u28 28),Z265⟩,⟨(R u57 Z1248 57),(R Z5135 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5741,Z2200,Z2200⟩,⟨(R u121 Z2957 121),Z6751,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4524 u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1689 65),Z5256,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2299,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2299,Z2299⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4906 u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R (R Z5483 u91 91) u109 109),Z1823,Z1823⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7059,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z4069,Z7579,Z35⟩,⟨(R u82 Z1114 82),Z5049,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2022 71),(R Z5664 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2815 126),(R Z6584 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4352 u91 91),Z7769,(R u7 Z304 7)⟩,⟨Z1449,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1449,Z1449⟩,⟨Z2230,(R Z5761 u109 109),Z2230,Z2230⟩,⟨(R u57 Z3033 57),Z6806,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4588 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1735,(R Z5277 u109 109),Z1735,Z1735⟩,⟨(R u62 Z2362 62),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,Z6901,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z782 16),Z4935,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1846,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1846,Z1846⟩,⟨Z2625,Z6191,Z2625,Z2625⟩,⟨Z3713,(R (R Z7132 u28 28) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4114,Z7601,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1158 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z5696,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6664,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4393 u93 93),(R Z7823 u104 104),(R u71 Z331 71)⟩,⟨Z1553,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨Z2248,(R Z5783 u117 117),Z2248,Z2248⟩,⟨Z3124,Z6828,Z3124,Z3124⟩⟩,⟨⟨Z606,(R Z4642 u109 109),Z606,Z606⟩,⟨Z1758,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1758,Z1758⟩,⟨Z2423,Z5906,Z2423,Z2423⟩,⟨Z3503,(R Z6961 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4983 u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1894,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1894,Z1894⟩,⟨(R Z2664 u116 116),Z6264,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3758,Z7179,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4176 u84 84) u117 117),(R Z7696 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1203,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1203,Z1203⟩,⟨Z2164,Z5714,Z2164,Z2164⟩,⟨(R (R Z2925 u104 104) u116 116),Z6723,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4467 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u16 Z1614 16),(R Z5216 u91 91),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2270,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2270,Z2270⟩,⟨(R u126 Z3304 126),(R Z6851 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u16 Z663 16),Z4704,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1794,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1794,Z1794⟩,⟨(R u16 Z2463 16),Z6008,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3595,(R (R Z6996 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z966 u84 84),Z5002,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1945,Z5592,Z1945,Z1945⟩,⟨(R u52 Z2681 52),Z6440,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3823,(R (R Z7252 u28 28) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7353 u28 28),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5032 u109 109) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5647 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),Z6524,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,(R (R Z4252 u63 63) u127 127),(R (R Z7749 u28 28) u104 104),Z270⟩,⟨(R u90 Z1317 90),(R Z5141 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2212,(R Z5747 u117 117),Z2212,Z2212⟩,⟨(R u121 Z2961 121),Z6755,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4544,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1698 65),Z5262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4910 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1827,Z1827⟩,⟨Z2560,Z6124,Z2560,Z2560⟩,⟨Z3672,Z7064,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R Z7588 u28 28),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),Z5054,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z5670,Z2042,Z2042⟩,⟨Z2825,Z6604,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4364 u91 91),Z7778,(R u71 Z318 71)⟩,⟨Z1459,(R (R Z5161 u84 84) u117 117),Z1459,Z1459⟩,⟨Z2236,Z5769,Z2236,Z2236⟩,⟨(R u121 Z3058 121),Z6812,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4596,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1743,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1743,Z1743⟩,⟨(R u62 Z2368 62),(R Z5863 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,Z6911,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z827 1),(R Z4955 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5518 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2632,Z6208,Z2632,Z2632⟩,⟨Z3719,Z7141,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4120 u63 63) u127 127),Z7622,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5092 u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2876 u127 127),(R Z6688 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1577 u63 63),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2252 12),(R (R Z5787 u63 63) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 Z3192 62),Z6835,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,(R Z4660 u117 117),Z621,Z621⟩,⟨Z1762,(R (R Z5419 u91 91) u93 93),Z1762,Z1762⟩,⟨Z2432,Z5942,Z2432,Z2432⟩,⟨Z3524,(R Z6972 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4989,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5563 u93 93) u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u52 Z2669 52),Z6280,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3763,Z7218,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4184 u84 84),Z7714,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,(R Z5116 u84 84),Z1212,Z1212⟩,⟨Z2175,(R (R Z5724 u63 63) u127 127),Z2175,Z2175⟩,⟨(R (R Z2929 u104 104) u116 116),Z6728,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4475,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1650,(R Z5222 u93 93),Z1650,Z1650⟩,⟨Z2276,(R Z5818 u109 109),Z2276,Z2276⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4712 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1805,Z1805⟩,⟨(R Z2501 u104 104),Z6028,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3611,Z7031,Z3611,Z3611⟩⟩,⟨⟨Z976,Z5009,Z976,Z976⟩,⟨Z1950,Z5602,Z1950,Z1950⟩,⟨(R u52 Z2685 52),Z6460,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨Z3833,Z7258,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7267 u104 104),(R u1 Z12 1)⟩,⟨Z1032,Z5014,Z1032,Z1032⟩,⟨Z1968,Z5615,Z1968,Z1968⟩,⟨Z2729,Z6480,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4206,Z7729,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,(R Z5125 u84 84),Z1228,Z1228⟩,⟨(R Z2186 u122 122),(R Z5734 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2942 57),(R Z6738 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4491,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5245,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2289,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2289,Z2289⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨Z1816,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1816,Z1816⟩,⟨(R (R Z2506 u80 80) u104 104),Z6056,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3633,Z7044,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7367,(R u65 Z28 65)⟩,⟨(R Z1098 u18 18),Z5039,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1995 7),Z5653,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),(R Z6548 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z291,(R Z4330 u91 91),(R Z7755 u28 28),Z291⟩,⟨Z1358,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1358,Z1358⟩,⟨Z2220,(R (R Z5752 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6761,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4564,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,Z5268,Z1706,Z1706⟩,⟨Z2320,(R (R Z5852 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4918 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1832 52),(R (R Z5499 u91 91) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u82 Z2596 82),Z6148,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3691,Z7103,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4092 u109 109),(R Z7593 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1139 7),(R Z5060 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,(R Z5685 u109 109),Z2053,Z2053⟩,⟨Z2837,Z6632,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),(R Z4376 u93 93),(R Z7790 u104 104),(R u71 Z324 71)⟩,⟨Z1472,(R (R Z5170 u84 84) u109 109),Z1472,Z1472⟩,⟨Z2241,Z5774,Z2241,Z2241⟩,⟨Z3107,Z6818,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4618 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1751,Z5300,Z1751,Z1751⟩,⟨(R u126 Z2393 126),(R Z5869 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4968 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1871,(R Z5527 u93 93),Z1871,Z1871⟩,⟨Z2657,Z6232,Z2657,Z2657⟩,⟨Z3737,(R Z7158 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4144 u84 84),(R (R Z7647 u28 28) u104 104),Z141⟩,⟨(R u71 Z1175 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R (R Z5706 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u52 Z2884 52),Z6714,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4423,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5187 u84 84) u117 117),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u12 Z2257 12),Z5800,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3201 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4676,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1779,(R (R Z5426 u91 91) u93 93),Z1779,Z1779⟩,⟨(R (R Z2451 u109 109) u127 127),Z5980,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3550,Z6984,Z3550,Z3550⟩⟩,⟨⟨Z922,(R Z4994 u109 109),Z922,Z922⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5578 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u52 Z2674 52),(R Z6412 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3795,Z7239,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,Z7320,(R u1 Z16 1)⟩,⟨Z1046,Z5018,Z1046,Z1046⟩,⟨(R Z1973 u104 104),(R Z5625 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2738,Z6500,Z2738,Z2738⟩⟩,⟨⟨Z259,(R Z4224 u109 109),(R (R Z7736 u28 28) u104 104),Z259⟩,⟨(R Z1233 u84 84),(R Z5131 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2194,Z5738,Z2194,Z2194⟩,⟨(R u121 Z2954 121),(R Z6743 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4504,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2293 u76 76),(R (R Z5832 u109 109) u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3339,Z6871,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4731 u63 63) u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1820,(R (R Z5473 u91 91) u109 109),Z1820,Z1820⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4062 u91 91),Z7572,(R u65 Z32 65)⟩,⟨(R u82 Z1108 82),(R (R Z5046 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2018 71),Z5661,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2809 126),Z6572,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z296,(R (R Z4340 u91 91) u109 109),(R Z7763 u28 28),Z296⟩,⟨(R Z1365 u28 28),(R Z5152 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,Z5758,Z2224,Z2224⟩,⟨(R u57 Z3021 57),Z6773,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4580,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1726,Z5274,Z1726,Z1726⟩,⟨(R u62 Z2356 62),(R (R Z5856 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z774 16),Z4924,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1836,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1836,Z1836⟩,⟨(R u52 Z2619 52),Z6172,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3708,Z7119,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u117 117),Z7598,(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5066 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R Z2851 u63 63),Z6652,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4388 u93 93),Z7799,(R u71 Z328 71)⟩,⟨(R u62 Z1515 62),(R (R Z5174 u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2245,(R (R Z5778 u63 63) u127 127),Z2245,Z2245⟩,⟨(R Z3120 u122 122),Z6823,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z4631 u109 109),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1755,(R (R Z5306 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2402,Z5886,Z2402,Z2402⟩,⟨Z3498,Z6926,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R Z5544 u93 93),Z1885,Z1885⟩,⟨(R Z2661 u116 116),Z6252,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3753,Z7175,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4168 u84 84),(R (R Z7692 u28 28) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1195,(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),Z1195,Z1195⟩,⟨Z2160,Z5711,Z2160,Z2160⟩,⟨(R Z2902 u64 64),Z6720,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4464,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1606,Z1606⟩,⟨(R u12 Z2261 12),Z5808,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3301 126),Z6848,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u16 Z653 16),Z4688,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1790,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1790,Z1790⟩,⟨Z2456,Z5996,Z2456,Z2456⟩,⟨Z3579,(R Z6992 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z942,Z4999,Z942,Z942⟩,⟨Z1928,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1928,Z1928⟩,⟨(R u52 Z2678 52),Z6428,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3806,(R Z7248 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7326,(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5027,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5637 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2744,(R Z6516 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z267,Z4244,(R Z7742 u28 28),Z267⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5136 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2206,(R (R Z5742 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u121 Z2958 121),Z6752,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z465 u26 26),Z4528,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1692 65),(R (R Z5257 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2304,Z5840,Z2304,Z2304⟩,⟨Z3353,Z6882,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4907 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1824 52),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2547 121),Z6104,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7061,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,Z7584,(R u1 Z36 1)⟩,⟨(R u82 Z1115 82),(R (R Z5050 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2816 126),Z6588,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4356 u91 91) u117 117),(R Z7771 u104 104),(R u7 Z314 7)⟩,⟨Z1450,(R (R Z5157 u84 84) u109 109),Z1450,Z1450⟩,⟨Z2232,(R Z5766 u109 109),Z2232,Z2232⟩,⟨(R u57 Z3034 57),(R Z6808 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4590 u109 109),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1739,Z5278,Z1739,Z1739⟩,⟨(R u62 Z2364 62),Z5860,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z6907 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R Z4936 u63 63) u127 127),Z811,Z811⟩,⟨Z1848,(R Z5509 u93 93),Z1848,Z1848⟩,⟨Z2626,Z6192,Z2626,Z2626⟩,⟨Z3715,Z7137,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,Z7602,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5088 u84 84) u91 91) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z5697 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6672,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4396 u93 93),(R Z7826 u104 104),(R u71 Z332 71)⟩,⟨Z1554,(R Z5178 u84 84),Z1554,Z1554⟩,⟨(R u12 Z2249 12),(R Z5784 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,(R Z4644 u109 109),Z609,Z609⟩,⟨Z1759,Z5310,Z1759,Z1759⟩,⟨(R Z2425 u63 63),Z5910,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,Z6962,Z3505,Z3505⟩⟩,⟨⟨(R u82 Z897 82),Z4985,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1895,(R (R Z5559 u93 93) u109 109),Z1895,Z1895⟩,⟨Z2665,Z6268,Z2665,Z2665⟩,⟨Z3759,Z7185,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4177 u84 84),(R Z7700 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1205,(R (R Z5113 u84 84) u93 93),Z1205,Z1205⟩,⟨Z2166,Z5715,Z2166,Z2166⟩,⟨(R Z2926 u116 116),Z6724,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4468 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5219 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2271,Z5814,Z2271,Z2271⟩,⟨(R u126 Z3305 126),Z6852,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z677,(R (R Z4706 u63 63) u127 127),Z677,Z677⟩,⟨Z1796,(R Z5443 u91 91),Z1796,Z1796⟩,⟨(R u16 Z2472 16),(R Z6012 u104 104),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3596,(R Z6997 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5005,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1946,Z5595,Z1946,Z1946⟩,⟨(R u52 Z2682 52),Z6448,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3824,(R Z7253 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7356 u28 28),(R u65 Z24 65)⟩,⟨Z1078,(R Z5034 u109 109),Z1078,Z1078⟩,⟨(R u7 Z1987 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),Z6532,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z271,(R (R Z4313 u91 91) u93 93),(R Z7750 u28 28),Z271⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5142 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2213,(R Z5748 u117 117),Z2213,Z2213⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4548,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1700 65),(R Z5264 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2313,(R (R Z5846 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),(R Z4911 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1828 52),(R Z5494 u91 91),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2563 52),Z6127,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3674,Z7096,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4082,(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z5055 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2044,(R (R Z5671 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2826,Z6608,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7779,(R u71 Z319 71)⟩,⟨Z1461,(R Z5162 u84 84),Z1461,Z1461⟩,⟨Z2237,(R Z5770 u117 117),Z2237,Z2237⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6813 u104 104),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u12 Z548 12),Z4602,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1744,(R Z5294 u117 117),Z1744,Z1744⟩,⟨(R u126 Z2386 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z6912 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z828 1),(R Z4964 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1866 u104 104),(R Z5519 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2651,Z6212,Z2651,Z2651⟩,⟨Z3722,Z7142,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4124 u84 84),(R Z7626 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5093 u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z5702 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6692,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4412 u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1578 u63 63),(R (R Z5183 u84 84) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2253,(R (R Z5788 u63 63) u127 127),Z2253,Z2253⟩,⟨(R (R u62 Z3194 62) u64 64),Z6836,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z623,Z4664,Z623,Z623⟩,⟨Z1763,(R (R Z5420 u91 91) u93 93),Z1763,Z1763⟩,⟨Z2434,Z5956,Z2434,Z2434⟩,⟨Z3528,Z6974,Z3528,Z3528⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z4990 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1919 u109 109),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u52 Z2670 52),Z6284,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3775,Z7223,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7715,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,(R Z5118 u84 84),Z1217,Z1217⟩,⟨Z2177,(R Z5725 u109 109),Z2177,Z2177⟩,⟨(R (R Z2930 u104 104) u116 116),Z6731,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4477,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5227 u93 93) u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2279,(R (R Z5819 u109 109) u117 117),Z2279,Z2279⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4716 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1808,(R Z5454 u91 91),Z1808,Z1808⟩,⟨(R (R Z2502 u80 80) u104 104),Z6032,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3613,Z7037,Z3613,Z3613⟩⟩,⟨⟨(R u52 Z977 52),Z5010,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1955,Z5603,Z1955,Z1955⟩,⟨(R u52 Z2686 52),Z6464,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3835,(R Z7260 u104 104),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38578 ok38578)
